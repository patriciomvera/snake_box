import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29987 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3342667) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 6346391613663047041048) (lf 1368103) (lf 1368103)) (node (lf 58829174300683) (lf 10805690382) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980517069) (lf 111060741341206) (lf 16980517069) (lf 16980517069))) (node (node (lf 7526974222789667537028) (lf 3391869) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071961176731410574) (lf 8043735265026314502172) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448785) (lf 17248632906) (lf 5436448785) (lf 5436448785)) (node (lf 1135041812513849524) (lf 135250937036836) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47830836387863) (lf 1116978477548199964) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292311) (lf 9372026945722454507560) (lf 12819292311) (lf 12819292311)) (node (lf 8120901719) (lf 8781388844198808289288) (lf 8120901719) (lf 8120901719)) (node (lf 69826975227967) (lf 909835984567877702) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 15944730714125) (lf 5756068777307456864272) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341855) (lf 1144052852273938504) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 9076473702282449567758) (lf 14967070935) (lf 14967070935)) (lf 3473689))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 6198817663272125448220) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1679437) (lf 111061479538708) (lf 1679437) (lf 1679437)) (node (lf 13503584176538449985582) (lf 1098960780638715926) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 96217938927759) (lf 981863889644314640) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 7600842271570151194654) (lf 11879702673) (lf 11879702673)) (node (lf 133605092925651) (lf 1319034) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775308983) (lf 1107975676474867748) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870386017198226) (lf 927837185984806947) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120639529) (lf 1080959575597318190) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195803) (lf 8781559980984648679432) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105593) (lf 1108016358405095534) (lf 2105593) (lf 2105593))) (node (node (lf 1302559) (lf 6862891436130552741904) (lf 1302559) (lf 1302559)) (node (lf 466993) (lf 9372026971011221946454) (lf 466993) (lf 466993)) (node (lf 1056849) (lf 9076689875064563744782) (lf 1056849) (lf 1056849)) (lf 3178789))) (node (node (node (lf 1812045835) (lf 3342697) (lf 1812045835) (lf 1812045835)) (node (lf 128104447385737) (lf 6862945485923151052828) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 88520753365014) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 115459056353306) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44531361882121) (lf 819738699561877528) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308986003) (lf 9297996769550045495326) (lf 16308986003) (lf 16308986003)) (node (lf 16443416787) (lf 141300801159242) (lf 16443416787) (lf 16443416787)) (node (lf 136905775456473) (lf 115462009143366) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320454280) (lf 1144014369366392867) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107355) (lf 9372026952319524274228) (lf 12685107355) (lf 12685107355)) (node (lf 999920078253801626) (lf 84671790792716) (lf 999920078253801626) (lf 999920078253801626)) (lf 3482023)) (node (node (lf 122606218076311) (lf 7527046280379342618640) (lf 122606218076311) (lf 122606218076311)) (node (lf 1450145) (lf 9127075848) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 1107970178647539732) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457325))) (node (node (node (lf 42334217707533) (lf 3228023) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992677) (lf 837755297430192156) (lf 12684992677) (lf 12684992677)) (node (lf 113813078204559) (lf 1098968479837356068) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 9002956948562189631514) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237139) (lf 1134990677302861848) (lf 1237139) (lf 1237139)) (node (lf 16443154597) (lf 6715398561528040243240) (lf 16443154597) (lf 16443154597)) (node (lf 122609976631495) (lf 78074452492296) (lf 122609976631495) (lf 122609976631495)) (node (lf 13946306041455445884986) (lf 14093860946) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 102814874558611) (lf 963886874261880867) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 9298140900131284402234) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 9396240396) (lf 14832804045) (lf 14832804045)) (lf 3490065)) (node (node (lf 319523) (lf 7896134284241535614992) (lf 319523) (lf 319523)) (node (lf 1468220762757849154) (lf 141296639574028) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16108036264) (lf 115456908869652) (lf 16108036264) (lf 16108036264)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 774702703623634968) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 945844441963970574) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554573144268) (lf 134150485868566) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 9298140883638609985564) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 15570108449) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 891802894360690724) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10256777044239291973655) (lf 756691601501478942) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16577388695) (lf 8043618180232095678508) (lf 16577388695) (lf 16577388695)) (node (lf 5973385241) (lf 7748380183268449107976) (lf 5973385241) (lf 5973385241)) (node (lf 1153061708850118878) (lf 9076743951245441122378) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 51129237069837) (lf 684626313029550096) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 9372062994310682837068) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 9076491716680959082510) (lf 14967038159) (lf 14967038159)) (lf 3195163))) (node (node (node (lf 1188989886728962057) (lf 3490145) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 101716168335525) (lf 6715326497336932417564) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027432139) (lf 10805526548) (lf 14027432139) (lf 14027432139)) (node (lf 140203907735727) (lf 7748371185964799000602) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113810124955787) (lf 702645107102547992) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686381) (lf 8043591150937750011934) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970954121427) (lf 909835985037639750) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1144050661371822262) (lf 127554489745446) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 13745439023113) (lf 1144009971319816227) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 7896134300734210031662) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 1098953084057321480) (lf 67626072629275) (lf 67626072629275)) (lf 3195139)) (node (node (lf 34636696870927) (lf 7895909104260166680592) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564861) (lf 9372063014101892137072) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 909805198242299918) (lf 1827025) (lf 1827025)) (lf 3326245))) (node (node (node (lf 5033385995) (lf 3408241) (lf 5033385995) (lf 5033385995)) (node (lf 8560081976655523119240) (lf 8043555121041219354652) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 43435743043599) (lf 891801247240732698) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194289) (lf 135250265948186) (lf 16175194289) (lf 16175194289))) (node (node (lf 82209907429036952849055752) (lf 83567716098072) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 133053390684306) (lf 8043699237328807100446) (lf 133053390684306) (lf 133053390684306)) (node (lf 1761367) (lf 1157560358258262098) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 135253218738246) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50029859676187) (lf 112155286896707) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 8043744286519220420662) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 8781388846397831544844) (lf 6241869901) (lf 6241869901)) (lf 3178761)) (node (node (lf 8191210140627843104910) (lf 9371720687753653223440) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 581699) (lf 891801246032773128) (lf 581699) (lf 581699)) (node (lf 1982698) (lf 11140382740) (lf 1982698) (lf 1982698)) (lf 3506479))) (node (node (node (lf 9887797121270329483274) (lf 3342711) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 26941189316623) (lf 8043618171436002656284) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606491847) (lf 11141128230) (lf 131406606491847) (lf 131406606491847)) (node (lf 1675407238955171892) (lf 9076843004048964386842) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1728659) (lf 711654505380560924) (lf 1728659) (lf 1728659)) (node (lf 1499191) (lf 9150368779262130241576) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 74774978134024) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084829) (lf 15570255976) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 120407194820755) (lf 981902372551442467) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091061) (lf 1117005965339246664) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 9076707888363561631756) (lf 14832738461) (lf 14832738461)) (lf 3227925)) (node (node (lf 1315075283132653602) (lf 9372062961325334003728) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14362984647) (lf 17248124940) (lf 14362984647) (lf 14362984647)) (node (lf 1925227) (lf 7305604289999667413014) (lf 1925227) (lf 1925227)) (lf 3260743)))) (node (node (node (node (lf 1122437) (lf 3227987) (lf 1122437) (lf 1122437)) (node (lf 12215238823) (lf 7600842268271616311320) (lf 12215238823) (lf 12215238823)) (node (lf 129207314784459) (lf 141296774627342) (lf 129207314784459) (lf 129207314784459)) (node (lf 138554572898476) (lf 7748542320551616135190) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 25840603750411) (lf 3473791) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288703017) (lf 9372080982320913285148) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 17248927854) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537923153974) (lf 909817292870205476) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 100615582834835) (lf 1116979577059827742) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 9371927868729675431980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384981) (lf 115457848393736) (lf 14564384981) (lf 14564384981)) (node (lf 9445881518900173848766) (lf 9076870052035007725642) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 85837127663781805736230924) (lf 7895891089861657165840) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819226783) (lf 8855419053356566134862) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 111060204470286) (lf 14966972575) (lf 14966972575)) (lf 3375389))) (node (node (node (lf 92919001391241) (lf 3195235) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289447) (lf 7600770212876601507868) (lf 128104984289447) (lf 128104984289447)) (node (lf 13758980237) (lf 17248206870) (lf 13758980237) (lf 13758980237)) (node (lf 140203773255855) (lf 738675009471676442) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 927828394321764490) (lf 756688302966595608) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12550856885) (lf 837756396941819934) (lf 12550856885) (lf 12550856885)) (node (lf 1744981) (lf 1107994370789785670) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 11141070886) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107210772) (lf 1116991671687872547) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622837) (lf 9371927869829187059758) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439131) (lf 78074720927756) (lf 121510733439131) (lf 121510733439131)) (lf 3260675)) (node (node (lf 52228882882575) (lf 6862900443329807499280) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105535) (lf 134151224172660) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 693636807732150292) (lf 1810641) (lf 1810641)) (lf 3260711))) (node (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 7527055294175667142684) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 1157552657918656538) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 9002902905366661087258) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 954846689523949592) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661720085) (lf 9371909846634584522782) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426781003799) (lf 141302814425192) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 130855440597066) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738740763) (lf 981896874993221699) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074925) (lf 8043699252721969889338) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 8781397853597086302220) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 270365) (lf 7527091316375616405520) (lf 270365) (lf 270365)) (node (lf 1736908) (lf 1157552656710696968) (lf 1736908) (lf 1736908)) (node (lf 62129453998121) (lf 15570108436) (lf 62129453998121) (lf 62129453998121)) (lf 3391803))) (node (node (node (lf 112709673787531) (lf 3473785) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524477583) (lf 9371783744745506291740) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 1157552658723962918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028053) (lf 1107970178916728858) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46732801187861) (lf 837755297094647836) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544570728486) (lf 981877083783888936) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804116066455) (lf 6051225685288554807304) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619388) (lf 135256305746036) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 120409073868939) (lf 1117012562409111587) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564735) (lf 1144031961552699464) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 1107962482335334412) (lf 6376087631) (lf 6376087631)) (lf 3211543)) (node (node (lf 95119098552453) (lf 6862891440528599253016) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101460473106039095304) (lf 1098966829160628236) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1958123) (lf 9076491721079005593622) (lf 1958123) (lf 1958123)) (lf 3408201)))) (node (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 8043708241229526974488) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982156300426) (lf 270356) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574767) (lf 909809596288811030) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593105863934074890) (lf 702640711203520528) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7583703081) (lf 7527046288075924013086) (lf 7583703081) (lf 7583703081)) (node (lf 1522263958689046594) (lf 16509747233) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905775538391) (lf 8781695104366632828964) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985488019) (lf 963862685005709347) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639543) (lf 9371756733043346669614) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 135249057988616) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 1071972168223277138) (lf 1056889) (lf 1056889))) (node (node (lf 990879889489084556) (lf 6346382602065745772560) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516153) (lf 9372062995410194464846) (lf 516153) (lf 516153)) (node (lf 778321) (lf 134149948997646) (lf 778321) (lf 778321)) (lf 3359007))) (node (node (node (lf 92369178402948) (lf 3342691) (lf 92369178402948) (lf 92369178402948)) (node (lf 97318121808009) (lf 8855148809891132719132) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432077) (lf 1157552657650221078) (lf 14027432077) (lf 14027432077)) (node (lf 1144046262788145326) (lf 8560036932408750424090) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1187857) (lf 783709901133471768) (lf 1187857) (lf 1187857)) (node (lf 16308936851) (lf 7896044219945569435678) (lf 16308936851) (lf 16308936851)) (node (lf 102762974726248130400632852) (lf 1071967772794011722) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445145505848) (lf 9002920926362240368678) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 828750302635278472) (lf 963870381587218467) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 9372080992216517935150) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 82472767504396) (lf 120410684874907) (lf 120410684874907)) (lf 3326211)) (node (node (lf 86441664369572614550798350) (lf 7527028265980833103888) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 88519813005320) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 891797393312530452) (lf 2105561) (lf 2105561)) (lf 3457321))) (node (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 11068316686594672459788) (lf 6862999529118679597084) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 131405666967751) (lf 11006148641) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023667) (lf 8781559990880253329434) (lf 2023667) (lf 2023667))) (node (node (lf 7674638256168252850316) (lf 1080947480969109528) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622757) (lf 9371927861033094037534) (lf 12416622757) (lf 12416622757)) (node (lf 135804250415315) (lf 141303753949302) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243630683) (lf 127557442535506) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 10404369013426366930954) (lf 1080977167783411747) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107757) (lf 8043735281518988918842) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 127552744914956) (lf 14832853205) (lf 14832853205)) (lf 3375377)) (node (node (lf 1319069) (lf 7600977371862391160848) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 1107974028146950152) (lf 1630279) (lf 1630279)) (node (lf 1621361843598065704) (lf 999444) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3440961))) (node (node (node (lf 112711552868493) (lf 3244411) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 8043699236229295472668) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 13288874054) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863572) (lf 115459727441956) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1243039680132481045) (lf 963856087935901724) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16577405111) (lf 9150512894450206359592) (lf 16577405111) (lf 16577405111)) (node (lf 9076770979996205891734) (lf 9002704737087451774984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609204125884) (lf 8560199086184591867974) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8043618172539944263818) (lf 1144046255204073507) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341883) (lf 1144034160575987784) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 82472901722126) (lf 6376054815) (lf 6376054815)) (lf 3326231)) (node (node (lf 98967590600869) (lf 7822122132363240767512) (lf 98967590600869) (lf 98967590600869)) (node (lf 58829979623499) (lf 141296773791758) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175161517) (lf 7453223278585886048278) (lf 16175161517) (lf 16175161517)) (lf 3195211))))) (node (node (node (node (node (lf 141841429446666) (lf 3375437) (lf 141841429446666) (lf 141841429446666)) (node (lf 1324083581899038754) (lf 6862900447727854010392) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829979607051) (lf 17248141326) (lf 58829979607051) (lf 58829979607051)) (node (lf 16980517037) (lf 115458787917846) (lf 16980517037) (lf 16980517037))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715618958) (lf 8043744272225569259548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965257) (lf 14093533217) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982617780) (lf 11006853156) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47832447000599) (lf 1134992876326379548) (lf 47832447000599) (lf 47832447000599)) (node (lf 16577454263) (lf 9372062974519473537064) (lf 16577454263) (lf 16577454263)) (node (lf 5973401625) (lf 738665113867026440) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634616894) (lf 945864781586907206) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537051025429) (lf 5829855753602429288464) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325111) (lf 9371873843126332932172) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 6051225688587089690638) (lf 14967070927) (lf 14967070927)) (lf 3490073))) (node (node (node (lf 1188972293469110281) (lf 3408225) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 89464347826477860678582280) (lf 6346391615862070296604) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1495245659191222346) (lf 141301337702420) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 140203907735787) (lf 90170288537626) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113810124972175) (lf 1116971880478433296) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686383) (lf 8043564129339985739806) (lf 16174686383) (lf 16174686383)) (node (lf 118211795902611) (lf 2105466) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204310421687) (lf 108862791794726) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386419859607) (lf 1080959575597105187) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639513) (lf 1116988373153153070) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 909801899707416584) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105585) (lf 1108019656939978868) (lf 2105585) (lf 2105585))) (node (node (lf 17044242358287) (lf 702640711539064848) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056825) (lf 9372062999808240975958) (lf 1056825) (lf 1056825)) (node (lf 106390194915959185433296928) (lf 7748542316153569624078) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195173))) (node (node (node (lf 5033271307) (lf 3244399) (lf 5033271307) (lf 5033271307)) (node (lf 128104984289417) (lf 8043537106642709839900) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535523139655) (lf 10335035418) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161131920359472) (lf 127553684439066) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907356971112272592904) (lf 837753097467224088) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 102266796671122) (lf 9371783745845017919518) (lf 102266796671122) (lf 102266796671122)) (node (lf 16443449557) (lf 1157552661676752978) (lf 16443449557) (lf 16443449557)) (node (lf 136905775456441) (lf 127556637229126) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 954865381221548067) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 9372062981116543303732) (lf 12819325083) (lf 12819325083)) (node (lf 990912328639266970) (lf 7305604284502109274124) (lf 990912328639266970) (lf 990912328639266970)) (lf 3514795)) (node (node (lf 122606218076303) (lf 7600833256674315042832) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105521) (lf 10805641224) (lf 2105521) (lf 2105521)) (node (lf 876579) (lf 84670582833172) (lf 876579) (lf 876579)) (lf 3506477))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185293) (lf 7527109337371195686940) (lf 11611185293) (lf 11611185293)) (node (lf 131406606491851) (lf 141298251022372) (lf 131406606491851) (lf 131406606491851)) (node (lf 66528305913909) (lf 9076743924857162055706) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 1134990677303123992) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 783718698971414568) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068499) (lf 9076437670186895654920) (lf 135804653068499) (lf 135804653068499)) (node (lf 13946297033705294348346) (lf 130857453863016) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 120407060603027) (lf 1117009263874179107) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091067) (lf 9371927876426256826426) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 7453376395475658784780) (lf 16980353237) (lf 16980353237)) (lf 3522833)) (node (node (lf 1351717) (lf 8043744265628499492880) (lf 1351717) (lf 1351717)) (node (lf 14362984647) (lf 1157509776025010188) (lf 14362984647) (lf 14362984647)) (node (lf 16644907176) (lf 135248118464532) (lf 16644907176) (lf 16644907176)) (lf 3162439)))) (node (node (node (node (lf 9799024772) (lf 3359055) (lf 9799024772) (lf 9799024772)) (node (lf 100067236446375) (lf 7527046284777389129752) (lf 100067236446375) (lf 100067236446375)) (node (lf 99740291233316286277107722) (lf 1071945231530573838) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554573144236) (lf 135249997512726) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 25840603766799) (lf 3539325) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719401) (lf 9371927859933582409756) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 17248878696) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 7748542328248197529636) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252047979033067543) (lf 783713199668355102) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 105015642742935) (lf 9371783753541599313964) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 9076545756577952743432) (lf 8120901705) (lf 8120901705)) (node (lf 1153061708850118846) (lf 945866980610162762) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 51129237020685) (lf 7526956208386795044880) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819292335) (lf 9372081008709192351820) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 90169483231246) (lf 17114587351) (lf 17114587351)) (lf 3244315))) (node (node (node (lf 84122371432581) (lf 3514795) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919941079177) (lf 6862900449926877265948) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432139) (lf 1157509776696098838) (lf 14027432139) (lf 14027432139)) (node (lf 132507191861423) (lf 8781388854094412939290) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113811198697611) (lf 702645109250031640) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879653521) (lf 9371756724247253647390) (lf 11879653521) (lf 11879653521)) (node (lf 1089988771796639890) (lf 945864784204152902) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1117028513516011702) (lf 130853024677926) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 31337759301653) (lf 954862082686615587) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622839) (lf 8855364992568851546158) (lf 16711622839) (lf 16711622839)) (node (lf 104575551798932480008470554) (lf 1107960283312078856) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3219847)) (node (node (lf 52228882915343) (lf 8043483056850111528976) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564857) (lf 9372081028500401651824) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 8781695092272004923406) (lf 2105567) (lf 2105567)) (lf 3162407))) (node (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 9297933718055750565916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 52232104534031) (lf 1157533966220705818) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507192074417) (lf 10335764506) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 79724190736521) (lf 918817891968114712) (lf 79724190736521) (lf 79724190736521)) (node (lf 133053390700690) (lf 8043708244528061857822) (lf 133053390700690) (lf 133053390700690)) (node (lf 65427317907539) (lf 141301338030162) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302812229816) (lf 13288554566) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738724379) (lf 117653516124195) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 9372026953419035902006) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 9076536751577721241612) (lf 8389369947) (lf 8389369947)) (lf 3211529)) (node (node (lf 8191210140627843072142) (lf 7527055287578597376016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 614467) (lf 909815644542287880) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 13288128532) (lf 1908841) (lf 1908841)) (lf 3391797))) (node (node (node (lf 9887797121271134789642) (lf 3408249) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 61026049777679) (lf 8855274910680699322396) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439662223) (lf 17248337958) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104664576213) (lf 1071941381897699354) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29139004497941) (lf 711654507528044572) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 9371729708147047514152) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 5682272789415183171592) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084797) (lf 134156391448686) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 102815008776331) (lf 1117010363385823267) (lf 102815008776331) (lf 102815008776331)) (node (lf 12684992669) (lf 1144027563506122824) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 909804098730672140) (lf 16980353181) (lf 16980353181)) (lf 3277077)) (node (node (lf 1315079681179164706) (lf 9372080975723843518480) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 48933166964745) (lf 891801246301208588) (lf 48933166964745) (lf 48933166964745)) (node (lf 8255299691) (lf 7748326147769501958166) (lf 8255299691) (lf 8255299691)) (lf 3293511)))) (node (node (node (node (lf 11074117765) (lf 3277139) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 8043618169236979400728) (lf 1384489) (lf 1384489)) (node (lf 120410282221707) (lf 84664610144276) (lf 120410282221707) (lf 120410282221707)) (node (lf 1957999) (lf 8560199059796312801302) (lf 1957999) (lf 1957999))) (node (node (lf 43433863536651) (lf 3506559) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288702993) (lf 6862945487022662680606) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 16375513121) (lf 16174948497) (lf 16174948497)) (node (lf 1684412239320891446) (lf 9002956954059747770404) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 100615985504407) (lf 1116979577060089886) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 9372026947921477763116) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 127552476479496) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 1098989367941038154) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186381) (lf 8043465042451602014224) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325167) (lf 9150666037728258162766) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 115458251046926) (lf 17114587295) (lf 17114587295)) (lf 3391773))) (node (node (node (lf 756688309946753156) (lf 3228003) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101716168335497) (lf 7822131141761518780444) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832738507) (lf 891801246972297238) (lf 14832738507) (lf 14832738507)) (node (lf 1144046262788374734) (lf 91269800181786) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 927837190414786698) (lf 756688304778575896) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12282405011) (lf 7527109338470707314718) (lf 12282405011) (lf 12282405011)) (node (lf 64327672045651) (lf 945866983227408458) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393817) (lf 7453376409769309945894) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 84628054252200188107210760) (lf 1144013269854748707) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416524441) (lf 9150666020136072118318) (lf 12416524441) (lf 12416524441)) (node (lf 121510733373595) (lf 9395404812) (lf 121510733373595) (lf 121510733373595)) (lf 3285391)) (node (node (lf 86440483642843358226989070) (lf 7526983229984559317008) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548473) (lf 10805583994) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 10066509844) (lf 2105565) (lf 2105565)) (lf 3309863))) (node (node (node (lf 13624270987) (lf 3539313) (lf 13624270987) (lf 13624270987)) (node (lf 11068316686594672459788) (lf 7600842270470639566876) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300615) (lf 1157559254988521498) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662547) (lf 9076689881661633511450) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697043081) (lf 963853888912646168) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 8855419026968287068190) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907479) (lf 130852689231982) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979451) (lf 134153975529546) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50031738707979) (lf 1117004865827602499) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094074909) (lf 9371864826031473524794) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 108861046964236) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 270361) (lf 8043618164838932889616) (lf 270361) (lf 270361)) (node (lf 1671300) (lf 1071945231127920648) (lf 1671300) (lf 1671300)) (node (lf 66527500509225) (lf 15972810772) (lf 66527500509225) (lf 66527500509225)) (lf 3350935))) (node (node (node (lf 112709673787525) (lf 3539321) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403519221927) (lf 981870486714122268) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191291231262545068174) (lf 1157560355305472038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028021) (lf 91270471270436) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1243022086335823893) (lf 85766739353628) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 11437512784544570728470) (lf 1144006672785145896) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9076798002144061571270) (lf 84671522357256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 16375562356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6862900449933387776138) (lf 1117012562409111619) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341815) (lf 1080983764853276744) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 675618010907705358) (lf 8523604059) (lf 8523604059)) (lf 3227927)) (node (node (lf 99517145063557) (lf 702645109585575960) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877768) (lf 1157560353560641548) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925323) (lf 693636814174634006) (lf 1925323) (lf 1925323)) (lf 3424585)))) (node (node (node (node (lf 22541666230281) (lf 3539285) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 8043744270026546003992) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053955576194228362) (lf 1318932) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129856700463) (lf 945838393307840534) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593105864873607183) (lf 774698305241579536) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 7583703057) (lf 8043555122140730982430) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157712302146) (lf 16510099574) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905775538359) (lf 1044925281691566116) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118209782210711) (lf 1116985074618007587) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 8043618181331607306286) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 9127804936) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 1098993765987549266) (lf 1056881) (lf 1056881))) (node (node (lf 990895282853224602) (lf 6420169578360718196752) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516145) (lf 9372081009808703979598) (lf 516145) (lf 516145)) (node (lf 761945) (lf 135249460641806) (lf 761945) (lf 761945)) (lf 3408159))) (node (node (node (lf 92369178460297) (lf 3178857) (lf 92369178460297) (lf 92369178460297)) (node (lf 128104984289445) (lf 9150296715071022415900) (lf 128104984289445) (lf 128104984289445)) (node (lf 1810637) (lf 1157559254720086038) (lf 1810637) (lf 1810637)) (node (lf 1144045712696787118) (lf 747682208726433818) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 9346855575561) (lf 810731499300347928) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550856851) (lf 8043618172535514284062) (lf 12550856851) (lf 12550856851)) (node (lf 14564368595) (lf 1157555959674814538) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955257345633878072) (lf 909818392381833254) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 972865490711134344) (lf 981884780365135907) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 67624059232283) (lf 8043618184630142189620) (lf 67624059232283) (lf 67624059232283)) (node (lf 999920078253867210) (lf 7453160222693544607756) (lf 999920078253867210) (lf 999920078253867210)) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 9371702673355143708688) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 141296371138568) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 945840589646282772) (lf 1777825) (lf 1777825)) (lf 3506473))) (node (node (node (lf 15944059559947) (lf 3342709) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318390243469) (lf 8043591149838238384156) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 11007172644) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990867) (lf 9076707896060143026202) (lf 1990867) (lf 1990867))) (node (node (lf 7674638256168252850312) (lf 1080947480969371672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16443187381) (lf 9372026940224896368670) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748119) (lf 6051162634893771505672) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827243630651) (lf 130855977467986) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10404369013426501148682) (lf 1117005965339246627) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107741) (lf 8043744288718243676218) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 130851279847436) (lf 14832853197) (lf 14832853197)) (lf 3408145)) (node (node (lf 1319065) (lf 7896125277042280857616) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 1157560353292206088) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803241) (lf 909835981346619412) (lf 136905372803241) (lf 136905372803241)) (lf 3473729))) (node (node (node (lf 95118293049477) (lf 3277179) (lf 95118293049477) (lf 95118293049477)) (node (lf 855780697969049742) (lf 9371864809538799108124) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465229) (lf 17248600134) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982863540) (lf 127554355527716) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1243039680132513813) (lf 963856087936163868) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 101717107859607) (lf 9150566937645734903848) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 9076491713382424199176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 8781560015069509140550) (lf 2089087) (lf 2089087))) (node (node (lf 8043618171440365453450) (lf 1135043453861691427) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228309039) (lf 1144046255204073544) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 8559964868217642598414) (lf 8523604047) (lf 8523604047)) (lf 3375385)) (node (node (lf 94569275629700) (lf 8043483061248158040088) (lf 94569275629700) (lf 94569275629700)) (node (lf 58829040082955) (lf 725162012908371982) (lf 58829040082955) (lf 58829040082955)) (node (lf 16980467917) (lf 738672810448420886) (lf 16980467917) (lf 16980467917)) (lf 3244363))))) (node (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 1324087979945549858) (lf 7895918115857467949080) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 99740291233317385855918146) (lf 891801246435426318) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16174915757) (lf 127553416003606) (lf 16174915757) (lf 16174915757))) (node (node (lf 7527046286980775231620) (lf 3441021) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664227982) (lf 8855419025868775440412) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436416017) (lf 14094180434) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 7453376408669798318116) (lf 2023543) (lf 2023543))) (node (node (lf 1252030385236410391) (lf 1144000075715076124) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12282290327) (lf 7527055302971760164908) (lf 12282290327) (lf 12282290327)) (node (lf 5973385289) (lf 91268592222216) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186097745982) (lf 8781695123058330501190) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 51129237069845) (lf 6346364587667236257808) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 9371927886321861476428) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 6125012664882062114830) (lf 17114587355) (lf 17114587355)) (lf 3522841))) (node (node (node (lf 1188989885655154697) (lf 3440993) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 89464347826477860678565896) (lf 6420178592157042720796) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12249052440094493458444) (lf 141302814277652) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507192090831) (lf 7305649328194964455450) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113811198713999) (lf 1134986279256612880) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686313) (lf 9371729702649489375262) (lf 11879686313) (lf 11879686313)) (node (lf 133605361377491) (lf 909835981346619425) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310192311) (lf 111061815083046) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419851410) (lf 1116988373152940067) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639157) (lf 1144009971320029230) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 945830696726446088) (lf 50033349713947) (lf 50033349713947)) (lf 3162371)) (node (node (lf 34636696870935) (lf 7526974222785304559632) (lf 34636696870935) (lf 34636696870935)) (node (lf 1056817) (lf 9372026973210245202010) (lf 1056817) (lf 1056817)) (node (lf 1827037) (lf 8560199055398266290190) (lf 1827037) (lf 1827037)) (lf 3260709))) (node (node (node (lf 1812062219) (lf 3285391) (lf 1812062219) (lf 1812062219)) (node (lf 6789194545579406164104) (lf 6862963500321660567580) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 52232104534087) (lf 10805788698) (lf 52232104534087) (lf 52232104534087)) (node (lf 16175194345) (lf 130852219371546) (lf 16175194345) (lf 16175194345))) (node (node (lf 82209907429036952849072140) (lf 837753098071392280) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133053390700724) (lf 981871586225750046) (lf 133053390700724) (lf 133053390700724)) (node (lf 16443482325) (lf 1157559258746617938) (lf 16443482325) (lf 16443482325)) (node (lf 136905641238745) (lf 130855172161606) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 17044376608779) (lf 981886979388497978) (lf 17044376608779) (lf 17044376608779)) (node (lf 104466222637210) (lf 8043618185729653817398) (lf 104466222637210) (lf 104466222637210)) (node (lf 999919527894007962) (lf 90169349013516) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567)) (node (node (lf 7010483411371519295630) (lf 7895981161854204739600) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105505) (lf 9127862280) (lf 2105505) (lf 2105505)) (node (lf 194620672196642) (lf 11006148628) (lf 194620672196642) (lf 194620672196642)) (lf 3522861))) (node (node (node (lf 9887652997286160605194) (lf 3277175) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 846773498580074636) (lf 7600896313666168111132) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439694991) (lf 11140382753) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727329169461) (lf 945840592331096090) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 1143997876691820568) (lf 1269907) (lf 1269907)) (node (lf 134702859460773) (lf 7600842277067709333544) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631447) (lf 693629111150739464) (lf 122609976631447) (lf 122609976631447)) (node (lf 13946306040904549089338) (lf 134155988795496) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 102814874558603) (lf 1144030862041055267) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685058221) (lf 9372026955618059157562) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 7748542315054057996300) (lf 14832803997) (lf 14832803997)) (lf 3178773)) (node (node (lf 29140078370853) (lf 9371909838938003128336) (lf 29140078370853) (lf 29140078370853)) (node (lf 1687751) (lf 9395511308) (lf 1687751) (lf 1687751)) (node (lf 136355549880488) (lf 6051225692985136201750) (lf 136355549880488) (lf 136355549880488)) (lf 3211591)))) (node (node (node (node (lf 9463472261) (lf 3162451) (lf 9463472261) (lf 9463472261)) (node (lf 11678318759) (lf 7822194189957278826520) (lf 11678318759) (lf 11678318759)) (node (lf 99740291233317385788735498) (lf 1098966829294845966) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957100478636) (lf 10067329046) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 43432789811215) (lf 3359103) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719377) (lf 9372026939125384740892) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 15972810785) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 9002920925262728740900) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047979033116695) (lf 819741997224189982) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 135802505322663) (lf 7600977387255553949740) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 108860778528776) (lf 5973286937) (lf 5973286937)) (node (lf 1153061708849987774) (lf 8781695125257353756746) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 85837127663781805736280084) (lf 7600743184681767469072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292319) (lf 8855401038958056620110) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 91268994875406) (lf 14967038111) (lf 14967038111)) (lf 3277083))) (node (node (node (lf 92918464454789) (lf 3539297) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402149) (lf 711654507863588892) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832738507) (lf 10066599958) (lf 14832738507) (lf 14832738507)) (node (lf 140203773485263) (lf 9002749782979330211866) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113811198828687) (lf 711652306357305368) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686377) (lf 6863008537417445982238) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970819895442) (lf 1157540566243360838) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1144050111280234678) (lf 134151559610406) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 48929945329673) (lf 963869282075574307) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622761) (lf 9150512897748741242926) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 6051171644292049518604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227907)) (node (node (lf 52231030431771) (lf 9371648630159615164432) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564849) (lf 9372081032898448162936) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 1098956382592204814) (lf 1826977) (lf 1826977)) (lf 3211559))) (node (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034123400) (lf 9371720694350722990108) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61028197556239) (lf 1157536165243994138) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175145169) (lf 7453376403172240179226) (lf 16175145169) (lf 16175145169))) (node (node (lf 97316511015053) (lf 927825091357073432) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 9371900839435329765406) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 1157559260223012968) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302006923448) (lf 115462277578826) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 32437673615371) (lf 136347495497763) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124061) (lf 9372062982216054931510) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 91268860657676) (lf 6241869853) (lf 6241869853)) (lf 3260681)) (node (node (lf 1318945) (lf 7600842263873569800208) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 945844441561317384) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 13556596756) (lf 66528037642313) (lf 66528037642313)) (lf 3359031))) (node (node (node (lf 9887797121271134814221) (lf 3424633) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11142112670088899641358) (lf 9150422815860589019164) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 131405532684431) (lf 1157536166049300518) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664576181) (lf 9076897047244492931098) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46731190542357) (lf 774704902311346204) (lf 46731190542357) (lf 46731190542357)) (node (lf 65425170161703) (lf 8043618178033072422952) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 6051207670890045292552) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329235005) (lf 135255903092846) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 120407194820747) (lf 1135024762163740707) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091053) (lf 981902372551442504) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 945832895749701644) (lf 1826911) (lf 1826911)) (lf 3293461)) (node (node (lf 1315079681447600162) (lf 5829873772398985314328) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 57729259986953) (lf 1157540562351046668) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 8559982887014198624278) (lf 7449960523) (lf 7449960523)) (lf 3342663)))) (node (node (node (node (lf 1155205) (lf 3293523) (lf 1155205) (lf 1155205)) (node (lf 22542605918217) (lf 9371864807339775852568) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 84671052595220) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574827) (lf 8781559988681230073878) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 43433863667727) (lf 684626310546522128) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703085) (lf 8043537107742221467678) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 16375881844) (lf 1728595) (lf 1728595)) (node (lf 1684415537855774774) (lf 9076743930354720194596) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 118208171548823) (lf 1144001175226703902) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655849) (lf 9372062976718496792620) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 130851011411976) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 1107996567195795530) (lf 1056895) (lf 1056895))) (node (node (lf 121506572230797) (lf 9371630615761105649680) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 9298239990318203011150) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 127552879132686) (lf 778333) (lf 778333)) (lf 3473693))) (node (node (node (lf 83572548509828) (lf 3260771) (lf 83572548509828) (lf 83572548509828)) (node (lf 128105521160359) (lf 7895918118056491204636) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980237) (lf 909815645481811990) (lf 13758980237) (lf 13758980237)) (node (lf 1144046262788374702) (lf 7453232287984164061210) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 927837191354318991) (lf 774702701744513048) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16308953269) (lf 7600896314765679738910) (lf 16308953269) (lf 16308953269)) (node (lf 64327135158293) (lf 1157540566511796298) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393785) (lf 7748542329347709157414) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84628054252200188107194376) (lf 1144013269854871604) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622825) (lf 9372026949020989390894) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066955) (lf 909804095509004300) (lf 122610245066955) (lf 122610245066955)) (lf 3293443)) (node (node (lf 86441664234464075638292494) (lf 8043492064049366286352) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548465) (lf 1157502079175065608) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 738675003700232212) (lf 1810593) (lf 1810593)) (lf 3326247))) (node (node (node (lf 13624369291) (lf 3178869) (lf 13624369291) (lf 13624369291)) (node (lf 1351112876781576228) (lf 8043564128240474112028) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 131405666967755) (lf 1157560354500165658) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007283) (lf 891797396802551834) (lf 2007283) (lf 2007283))) (node (node (lf 114910844559497) (lf 981868287690563608) (lf 114910844559497) (lf 114910844559497)) (node (lf 11363716799950966136868) (lf 9150566932148176764958) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426780905495) (lf 141303619731572) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732002907) (lf 135253487173706) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 10404224882845128286218) (lf 1135019264605519939) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8389107765) (lf 8043708259921224646714) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 111060070252556) (lf 6241755165) (lf 6241755165)) (lf 3211535)) (node (node (lf 270353) (lf 981863889644355600) (lf 270353) (lf 270353)) (node (lf 1736836) (lf 1098966828892192776) (lf 1736836) (lf 1736836)) (node (lf 1621361844068098088) (lf 16375513108) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3375425))) (node (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015105872015) (lf 1144000075715379228) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 141298385240102) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641074869) (lf 108862657576996) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1243039678521868309) (lf 918820090991370268) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416639143) (lf 9371864816135868874792) (lf 12416639143) (lf 12416639143)) (node (lf 8191327264458147414166) (lf 7305604282303086018568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025499227422780) (lf 16509780086) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8043492070650799079562) (lf 1144034160575987747) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341807) (lf 1117012562409111624) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 9529622542) (lf 6376087583) (lf 6376087583)) (lf 3277079)) (node (node (lf 99517413499013) (lf 7526974227183351070744) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098593320968) (lf 141296640409612) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040943819) (lf 90170020102166) (lf 16040943819) (lf 16040943819)) (lf 3457353)))) (node (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 89464347826477860678582308) (lf 9371909843336049639448) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1053962173263995018) (lf 2105364) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69826438094895) (lf 1071939182874443798) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96216999387275) (lf 837748700024881168) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702701) (lf 9371720695450234617886) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846519874) (lf 17248993398) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204444672215) (lf 1071946879455838244) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 819742003801809042) (lf 1144006672784883747) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8120639541) (lf 9371783754641110941742) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 7453376393276635529224) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 1108000965242306642) (lf 2105599) (lf 2105599))) (node (node (lf 8117414157133615939724) (lf 6641530507245635469328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499769) (lf 9372026969911710318676) (lf 499769) (lf 499769)) (node (lf 761937) (lf 9530458126) (lf 761937) (lf 761937)) (lf 3490079))) (node (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 101716168319113) (lf 9297870667660967264284) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 1107974029086474262) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 108861986488346) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854093) (lf 810731500307120152) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308986039) (lf 8855274911780210950174) (lf 16308986039) (lf 16308986039)) (node (lf 14832804051) (lf 1157559258209747018) (lf 14832804051) (lf 14832804051)) (node (lf 136905775554793) (lf 945847189400862758) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972878685320454294) (lf 1116992771199516707) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 67624193450011) (lf 9371864822732938641460) (lf 67624193450011) (lf 67624193450011)) (node (lf 8191345281055680184474) (lf 6051225687487578062860) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3416479)) (node (node (lf 87421577519247) (lf 6420241635954756255760) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515681) (lf 725162012505718792) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 1044919782924828692) (lf 2105553) (lf 2105553)) (lf 3522857))) (node (node (node (lf 24740957921293) (lf 3162487) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686309) (lf 6863008536317934354460) (lf 11879686309) (lf 11879686309)) (node (lf 122609439695047) (lf 11006910500) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 909811795312066586) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252833928) (lf 1116976278524944408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058213) (lf 9372062969021915398174) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415303) (lf 76974940848136) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243499579) (lf 134154512400466) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 87421711769747) (lf 1117005965339246659) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107381) (lf 8855419042361449857082) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 134149814779916) (lf 16980353243) (lf 16980353243)) (lf 3440913)) (node (node (lf 1319057) (lf 9150503874056812068880) (lf 1319057) (lf 1319057)) (node (lf 1468216364308684866) (lf 88519813840904) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16644964585) (lf 108859839004692) (lf 16644964585) (lf 16644964585)) (lf 3506497))) (node (node (node (lf 112711552966797) (lf 3309947) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071961176731410598) (lf 7896134290838605381660) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465225) (lf 13556596769) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618382004) (lf 130852890460196) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1237015) (lf 981870486713819164) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 9371927866530652176424) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 693629117593239560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827243729007) (lf 9002920943954426413126) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8043618172539877081226) (lf 1144050653250650147) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228309023) (lf 1135043453861691464) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 8781325797102559870990) (lf 6375989279) (lf 6375989279)) (lf 3408153)) (node (node (lf 98967322140804) (lf 9297861658262689251352) (lf 98967322140804) (lf 98967322140804)) (node (lf 58829979639883) (lf 1157509776159227918) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980467885) (lf 91269531746326) (lf 16980467885) (lf 16980467885)) (lf 3260747))))) (node (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 1324087980348203042) (lf 8043492068447412797464) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 99739700883462732043010058) (lf 909815644944941070) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980222125) (lf 130851950936086) (lf 16980222125) (lf 16980222125))) (node (node (lf 7527046286980976582788) (lf 3473789) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1450033) (lf 9150566931048665137180) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 17248698450) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511255) (lf 9076689887159191650340) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1252047977422454807) (lf 1144000075715338268) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16577388711) (lf 9371729710346070769708) (lf 16577388711) (lf 16577388711)) (node (lf 8120901717) (lf 7305658325498614562824) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711701987074490430) (lf 8781596046065551425610) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 33537051025421) (lf 6641512492847125954576) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325087) (lf 9372026965513663807564) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 84671925010446) (lf 14967070879) (lf 14967070879)) (lf 3162395))) (node (node (node (lf 1188989886728896521) (lf 3473761) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 97318121824421) (lf 6641539521041959993372) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495245659191222284) (lf 141303619682324) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 140203907735759) (lf 7453223280784909303834) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 96217938911371) (lf 1143993478645571600) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686289) (lf 6862999530218191224862) (lf 11879686289) (lf 11879686289)) (node (lf 120410953375891) (lf 909835987185123398) (lf 120410953375891) (lf 120410953375891)) (node (lf 1144050661371822294) (lf 115459861659686) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1253401) (lf 1116988373153112110) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 9371864819434403758126) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 1044909888528777224) (lf 67626072694811) (lf 67626072694811)) (lf 3187075)) (node (node (lf 52228882915351) (lf 7600761199080276983824) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 9372063002007264231514) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 9076707889463073259534) (lf 1827033) (lf 1827033)) (lf 3309861))) (node (node (node (lf 5033287691) (lf 3375473) (lf 5033287691) (lf 5033287691)) (node (lf 8560118009301034123428) (lf 7600833263271384809500) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197556295) (lf 17248239642) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194321) (lf 134150754304026) (lf 16175194321) (lf 16175194321))) (node (node (lf 82209907429036952849072136) (lf 83567715835928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133053122248850) (lf 7600977379558972555294) (lf 133053122248850) (lf 133053122248850)) (node (lf 1098999269854716114) (lf 1108000967859552338) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302812360920) (lf 134153707094086) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 32437673631771) (lf 1116994970222805027) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 1144014369366540342) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 7453223273088327909388) (lf 6241869909) (lf 6241869909)) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 9150359758868735950864) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445588753034933305504) (lf 17248092168) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990891) (lf 909817289648668692) (lf 1990891) (lf 1990891)) (lf 3359023))) (node (node (node (lf 9887797112474236461066) (lf 3309943) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1433647) (lf 7822257242551085383708) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 11141390374) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675405039931916340) (lf 9003056027753991962650) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14161240211) (lf 1143997876692082712) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925860) (lf 8855220874082240544808) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116164807) (lf 9126969352) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 135255500439656) (lf 2072701) (lf 2072701))) (node (node (lf 120409073885339) (lf 1144030862041055299) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 1080977167783411784) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 9002920912068589207564) (lf 16980353229) (lf 16980353229)) (lf 3195157)) (node (node (lf 10773132750418941878306) (lf 9372026932528314974224) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1753287) (lf 10805673996) (lf 1753287) (lf 1753287)) (node (lf 136355549880488) (lf 84672461881366) (lf 136355549880488) (lf 136355549880488)) (lf 3227975)))) (node (node (node (node (lf 11074084997) (lf 3195219) (lf 11074084997) (lf 11074084997)) (node (lf 12215189671) (lf 9371720692151699734552) (lf 12215189671) (lf 12215189671)) (node (lf 120410416455883) (lf 88520216494094) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554170245292) (lf 7453376400973216923670) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 43433863553039) (lf 3383707) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703087) (lf 9372062967922403770396) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 15973228654) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537923154006) (lf 9076707901557701165092) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 87421443301523) (lf 963857187447529502) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 8043744281021662281772) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901657) (lf 111059801817096) (lf 8120901657) (lf 8120901657)) (node (lf 1153061708313116862) (lf 9076843030437243453514) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85837127663781805736280076) (lf 7822104113566684741648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 9371909873022863589454) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 108861181181966) (lf 17114587343) (lf 17114587343)) (lf 3293467))) (node (node (node (lf 92919001325701) (lf 3162467) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824393) (lf 7526983236581629083676) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679563) (lf 10805755926) (lf 1679563) (lf 1679563)) (node (lf 131407411798191) (lf 9076536759274302636058) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 783713206245908618) (lf 711652308504789016) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16174686353) (lf 8043600158137004769310) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970954113170) (lf 1071965573770756166) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2039929) (lf 135251071254566) (lf 2039929) (lf 2039929))) (node (node (lf 84626873552489231146975240) (lf 981883680853491747) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416622745) (lf 8855419035764380090414) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 6124958620587021942796) (lf 121510733439179) (lf 121510733439179)) (lf 3252619)) (node (node (lf 34636696838159) (lf 6346391609265000529936) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564833) (lf 88520082333708) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 1107963581846962190) (lf 1810649) (lf 1810649)) (lf 3227943))) (node (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 8560118009301034107016) (lf 6862972507520915324956) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61028197523471) (lf 1157540563290570778) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445818464106941382832) (lf 7748524308352129875994) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 97316511015049) (lf 954846689523687448) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638464533) (lf 8043744273325080887326) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 1157560359734657128) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854496202495295672) (lf 127556905664586) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50029859659787) (lf 139646433034275) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107771) (lf 981886979388538938) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 8560036924712169029644) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 270367) (lf 9371756716550672252944) (lf 270367) (lf 270367)) (node (lf 14295867525) (lf 1157540562082611208) (lf 14295867525) (lf 14295867525)) (node (lf 66528037642281) (lf 14093533204) (lf 66528037642281) (lf 66528037642281)) (lf 3408183))) (node (node (node (lf 95117487743115) (lf 3449251) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567594819598) (lf 9297996768450533867548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131406606491791) (lf 1157540564095877158) (lf 131406606491791) (lf 131406606491791)) (node (lf 134706483601589) (lf 1098962979661971482) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801155093) (lf 819740897712562204) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 927833887450136616) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 82472499068936) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020102025499227619420) (lf 15972909166) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 120409073901723) (lf 1144031961552699427) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 1135024762163740744) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 1098955283080577036) (lf 6376087639) (lf 6376087639)) (lf 3162391)) (node (node (lf 99517413531813) (lf 6346382606463792283672) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532535098593321030) (lf 1157552656979132428) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 8255266891) (lf 9002704744784033169430) (lf 8255266891) (lf 8255266891)) (lf 3375433)))) (node (node (node (node (lf 1351813) (lf 3342675) (lf 1351813) (lf 1351813)) (node (lf 57727112241189) (lf 7896134288639582126104) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398221003) (lf 141297579147284) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826572574799) (lf 9076707893861119770646) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593097067841052682) (lf 684626312694005776) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3288670225) (lf 6862963501421172195358) (lf 3288670225) (lf 3288670225)) (node (lf 12470404365078758056002) (lf 17248977012) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 140204444672243) (lf 945846089889234980) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782161559) (lf 1144001175226966046) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 9372080991117006307372) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 134149546344456) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 1044950570459005010) (lf 1056893) (lf 1056893))) (node (node (lf 846764701413228684) (lf 5829873768000938803216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516157) (lf 9372026966613175435342) (lf 516157) (lf 516157)) (node (lf 778329) (lf 130851414065166) (lf 778329) (lf 778329)) (lf 3490077))) (node (node (node (lf 92368641532036) (lf 3309923) (lf 92368641532036) (lf 92368641532036)) (node (lf 128104447402121) (lf 8043492070646436053020) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712333) (lf 945844442500841494) (lf 1712333) (lf 1712333)) (node (lf 1080995317913600174) (lf 7748380193164053757978) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 927837191354310794) (lf 774702703288090648) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16308986037) (lf 7822257243650597011486) (lf 16308986037) (lf 16308986037)) (node (lf 12544308438262711230546) (lf 1157552661139882058) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 113643749955258445950812216) (lf 8560199068592405823526) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119307280507017) (lf 837769590141796387) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622809) (lf 9372062977818008420398) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 6051207673089068548108) (lf 122610245066907) (lf 122610245066907)) (lf 3318163)) (node (node (lf 86441664369572614550798358) (lf 9371657637358869921808) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 725157614459142152) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 10334978068) (lf 1777873) (lf 1777873)) (lf 3375401))) (node (node (node (lf 909811796654784651) (lf 3277173) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1351112876781576204) (lf 9371729701549977747484) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 114912858300559) (lf 141297579933722) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880275) (lf 7748542322750639390746) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674566190327676371080) (lf 981868287690825752) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11363716799950966136852) (lf 9298140884738121613342) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311441748167) (lf 135250735743094) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 13556990026) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10404368998033204142090) (lf 1144026463994478659) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094009373) (lf 8855364999165921312826) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 115458116829196) (lf 8389369885) (lf 8389369885)) (lf 3244303)) (node (node (lf 1319071) (lf 1143993478645612560) (lf 1319071) (lf 1319071)) (node (lf 14228750468) (lf 1157559253780561928) (lf 14228750468) (lf 14228750468)) (node (lf 1621357445551554600) (lf 16509747220) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3408193))) (node (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (node (lf 131404458746023) (lf 7600977378459460927516) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125265038) (lf 13288128545) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664330421) (lf 111061680865316) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182981059645553180693) (lf 954848888546943004) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12416639127) (lf 8855364989270316662824) (lf 12416639127) (lf 12416639127)) (node (lf 9076798002144061571222) (lf 8559982879317617229832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025498824769596) (lf 7748542346939895201862) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8043618172539944263826) (lf 1117024657037197379) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4228341791) (lf 1135026961187029064) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 1107963581577723918) (lf 8523604055) (lf 8523604055)) (lf 3293463)) (node (node (lf 810742502202318980) (lf 7600761203478323494936) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663051) (lf 88520215658510) (lf 1663051) (lf 1663051)) (node (lf 16175161549) (lf 7305649325995941199894) (lf 16175161549) (lf 16175161549)) (lf 3490121)))) (node (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 89464347790445215167578120) (lf 9372026936926361485336) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1053962173398212746) (lf 108862456250388) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13503584177088541573166) (lf 9076897045045469675542) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 113809185431691) (lf 918813493921603600) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879702697) (lf 6862972508620426952734) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 999457) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672183) (lf 1098968477220110372) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 963857191877664914) (lf 918828887084392492) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3825541145) (lf 927837185985019950) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978075) (lf 7748542312855034740744) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105597) (lf 1099009159150338158) (lf 2105597) (lf 2105597))) (node (node (lf 990895282853224588) (lf 6715317483540607893520) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 499761) (lf 9372062998708729348180) (lf 499761) (lf 499761)) (node (lf 729169) (lf 8560181040999756775438) (lf 729169) (lf 729169)) (lf 3522847))) (node (node (node (lf 1006739467) (lf 3309929) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160357) (lf 9371657643955939688476) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679501) (lf 1157560354231730198) (lf 1679501) (lf 1679501)) (node (lf 13577380161132323012656) (lf 111061009776666) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 44531361898509) (lf 819738698689306648) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308953235) (lf 9150422816960100646942) (lf 16308953235) (lf 16308953235)) (node (lf 134705007206611) (lf 1157560357721391178) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554745) (lf 111063962566726) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7969822190145161576584) (lf 1116992771199623222) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1414164371881811994) (lf 8043744285419708792884) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 999920078253867162) (lf 6125012663782550487052) (lf 999920078253867162) (lf 999920078253867162)) (lf 3449251)) (node (node (lf 105014032031895) (lf 6715389541134645952528) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105529) (lf 1157516372826439688) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 1098962979258581012) (lf 1712289) (lf 1712289)) (lf 3391789))) (node (node (node (lf 42333143965709) (lf 3211639) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 8043600157037493141532) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717255) (lf 17248321572) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 8560235090792355086362) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403111059) (lf 1116976278525206552) (lf 10403111059) (lf 10403111059)) (node (lf 16443220149) (lf 9372080983420424912926) (lf 16443220149) (lf 16443220149)) (node (lf 119311441649815) (lf 7453115184498247565320) (lf 119311441649815) (lf 119311441649815)) (node (lf 13946306041455445885018) (lf 135254024044626) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 102815008792731) (lf 1144027563506122787) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 9150566947541339553850) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 135249326424076) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 303139) (lf 9371864802941729341456) (lf 303139) (lf 303139)) (node (lf 1468220762355195970) (lf 88520081440780) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 136355549880488) (lf 945866977925742612) (lf 136355549880488) (lf 136355549880488)) (lf 3522881))) (node (node (node (lf 6346382602072256233604) (lf 3375485) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071953480082833550) (lf 8043708243428550230044) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465169) (lf 13557309514) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004367540) (lf 134151425392676) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 30238650343447) (lf 981870486714081308) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292327) (lf 9150666016837537234984) (lf 12819292327) (lf 12819292327)) (node (lf 1777753) (lf 90169080578056) (lf 1777753) (lf 1777753)) (node (lf 69826975227999) (lf 9076707920249398837318) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1286173) (lf 1144050653250650179) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 1144050653250650184) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 9002686725987477143566) (lf 8523603999) (lf 8523603999)) (lf 3424537)) (node (node (lf 98967590576260) (lf 9371648634557661675544) (lf 98967590576260) (lf 98967590576260)) (node (lf 50033081278475) (lf 9529729038) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772262573) (lf 108861718052886) (lf 15772262573) (lf 15772262573)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p29987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5c09387230e4216e42d583c507860efc1d881c7196e05743378f4701ca0b2c0b787f50fde12bc27d89cf17b60bbc5df85dd049e083a4e7c5ab01fa0ec41e281cb0e461c841e183bf0bba0f9405680a30422091c01d47f58e421c7435447ef8e461c8438e87130b7216ac27b8ba11746173435d83f510e2179e42787f482bb1c8438f86550cf5028607e8b4701fe14b408185ab078a0ec405085e702ba072a2f3c7230e421c7c38e83bf07722b7c56d8add159a173432f80ef17ae333455585e704820b9a0aec0fd0b560f141d881c701ca0ec42d580fd078a071c02883bf0772273c0ae46ed8cb21aa20aecb4701fa03fc081852d01420ec42d583c5038e0574390871d0dda2e7c0778b428ddb1c4c2e68aa50fde1bb2568c84b0e7e1fcc1fa4aa58e461c842ee8ccc82bb0144391871d0b660f141df83b9173a03bc0768b41151a0b9c0cf815d0026002a296c7230e3a16ac1e283b10906121423e8adb13ce2e5c05181ca814316e42d984c7062e1c8c38e85bd0b560f141e183b10a5a02840e58ad115b6128c14a829b153a26dc06d80d900de003400540a18b7216cc26387230e3a16f41e283c301422b4456d84a3051e0a6c55289b7013a002c7a2801101b902862dc85b3098e1c8c390871d0b560f141d881c700a2039c58183f50fea1d044388aeb17520a3c14d8b37014227a2575c5b90b66131c1d885ab078a071c07380510e461c7438983bf07721aec3f78f5b1682273e17389bb802e002a3f7c71f0e3a0a3c14a829905361fbc33089eb01422ce23f7c71d077e0ee43f780a1139e272466189ba8fdf1c741df83b916322c1c6618aea8a5b16ac1e283b10fde14b40e547ef8e461c8438e871315b62b742e686ed87ea190c375c7f310de212a296c089092a0c5c0e987230e421c7c38e87130b560f141d881c7028601440738b0307ea1fbc3f987f50e8e1cfc3a0881d0eba212c43880c70c86279c5d58ba917423f1c05186bb093e1bac3768b97174a15c42964b038e461c741e183bf0b962c0c2e685d31f962c02581c5cb0e461c8438e83c3077e2ea42e88b031f97002c00b8011049d3f261e183bf048e0934007800a9f8f022418b81d30e461c74389875d0fb2031c1d389e706f6028459a47bd8e8a1ef27e2c24103f53f0e0708834996f1c8438f8cb69f83037c0054fbf80aa002a65ac52919693ef614d84870c853eee1aa86f69f730d6c2ab86bb0dee21ac7dbc88311013ed632d85c89f67194c2e44cc383de0b9a3c2c7450f0932de32a8678969b334465b852319852d2e3308c96968f1c743908b4d0e462d2c5a385dd1f6317346454faf82963eb636b8c569f5703940054f478caa3d1a7d4c05102f9204e391871f0be21822398c0031026211439847e5837a05d23a4c8750e911ed63da87e507bd3e9e0738fa580a2002a0f6c2d303d93e8e1c3816b0391292e2ed86ce86b30d641a7834b14950d66522835914dd3e8638c85010ade168a0b2c3b10b5607220b0c16502c2002a7cfc1d903353e3e7c7857a82f307641b08383078d05de0bc800902ed3e762ac855b07ad3e6e3eb83a69f330b2432d8655098d3e3e7c783a680ff013403f4f978e8a20b27cac73f10d93e4e44187be9f2307642b4807d03392066441881890531d0c41485a2901320ac4044f8f8faa2236447888c9f1b103c29e477190ee1dc2748ce970a4a3a420adc15b10221e2e431878a9f170a941b281ef04c93e260ed813f0b720f1a09cc1db027107160eb81c49f0f1d0c3ee4c6b98ce31ac1e347338e661dc260ecc1b183a0f1a09fc1db027d3e161c2834490fb075c1c381c48f5f1c9c408478f8f1e207c43e47578f5e1c1e43187568af71c542bd87069f070e9c426884f0fb521e643188789f0319642e44f7f8cb21aaa405c88f10153df63d68202906320c42e24f7b8f621dd6422877497371c8c38f871d173618645ca4f7984d6300a7bbc5b30b5603a4072853e8fd7207c3f54f759e9e1eaa39dc73b0f693dce3da83e10fcb1cec3f6472b8e560f243f283e09ee30f343d4475590ee1d527b7c7230e4217727b6c7eb103e1eca7b5c01107a53da63988002906b004400547fb879a13343d4c3e1093a1e863f2873390ee203a393c8630ff51c9639280028cfb1cec3d4449b879a1c8438f85c5105e20d439387330f42204c0f5849b059a12c433e4f598e461c7c7ac4f67802a10c41eb4159879a126a07dc0410302056407d8f658f0e1d9643a87649ec701040c08158840f07841034815903e20527afcf5f0b8919961e686651ec3171424d8f5f906a3d7642288129eb71c8c390871f0e3a2ea43308baa8f5b17143d6887710613d662178608840f09ac1034f57842e08127aac01500153d4e0c080fa9ea320d42e24f4f90ea1e827a6cf2b0ff53d2e065804b01653d262f68c809e8f1c8438f82e10cf53cbe797840c8fff207c3ff4f45802a3ce257fc7230e421c745818aff0c322ba2397c40b0ff61cbc396c72d00053cbe79787fa9e873cc43fc4f418e421c7427386a69e7f0f2c2e24f339e661eb239bc5c5106e1cd639b873500052cbe1e587230e3a2cbc598861708193cf6070800a9e77003479cc04b00153cde1f08f358fca3cce39587298e52000a798c8770fc93cbe3978f2d90661712795c86310653ca643b87ac9e4f07846354f2583c2081a24bc3cd092d) (ReplayFast.packedGroup 6 0x2ea402c8791143e074c2878323139e2d040378bd700de005438e872310962b6c3c88a1f03a616cc1e283b90336050c026816115e6002c5b2887f02c60ddc3a38ba50f3215d40db4af38e3e1c743918bab0e422ea44e78b410cc20d5400a8713009a05840058b6502c62e942a586d70de52a960e9855701d60642037c7230e3a1e4450f884b15b604045d080fd139e2d0400a806f0b7216cc2d583c507721bb427b80e90016012c0268c4b01d6305c0d18bf8939f005438e872310962b6c037872117521e4450f83230a1e016438f8bab0b7216cc2d583c507723dbc37689cf1e8e2a94005804b009a30fc0cd8a8d0aae0d6c57980ed173a2e1407e810101fe2e845a384f7093e0ac45d28b65170f05247d64b858e3a1c8c1dc85b3078a00543c88a1f00de1bb4552800b009a066c546804f10962b6c02c8b87168e0c141588c2b028e2d92552c0e101d20acc6088aa5168d273e00a871d0e46212c56d8791143e273c5c2800b01c20acc5fe8c3a970b1c7439185b3078a0ee4025804d009e066c5c58a8c939f01bc3768f6f002a1c74391884b15b61e4450f871f17561c845d485b90b660f141dc865f173a131c074800b1e8a0134027819b151a2e1462a814702922d945d282b1093e2d1c4e78ba098ab31443588c548ddb1c8438e83070dd930fe391871d0b7a0f141e183bf0032093c06d8b010036279a3dcc84f0f712bce0e98af2954b1c743908723175216e42d58c3f09ee2a9265bc7210e3e1304329867898a7037c026800a8fb30e9c09987d90eff21bc3bf484b90963d545edc5ab078a0ec407080e5038d2f5e546855701d606443378130977f1f641d34adf97ae04a4613484b878a012c56f406f802a212c79e87230e3e1c741e283c30762012c0268bdb04f6059459a8adb0116279c038806f0c21212e38e87230f22287c6188bbf17b60054005871f17561c845d485b3078a0ee46088b410cc2212c61380eb01ca312e0cd8a8c90971e44618871d0e46287c5df8bdb002a002c60887210e3e19ec391871d0b7216ac1df83b10ca2194c18884f710953046391871d0b560f141d882b301ca2d1c0e380ff15b52ff607f8b4697b71c7c38e8723175616cc2d583b90762012c026804f068a15046088bd196ca1b5c5d24bbf98621c743918791143e16ac1e283b10112072c56d80ff03462d1c5df8f55009a311a5dfc7230e3a16cc1e283b9056603945a0819b182e03ac5464ba383a604d40648b9f8efe21bc3ae4b8387860efc1268a1490972e840818b468f232d4c0708b8316a603f402c87230e3a16cc2d583c50016012c026804f109605945468adb170e2d1c08b8ba10af22e2438f871d0e462eac1ad855703a20ee41d8818f0f221d1c3cc81b706ee0d145b24b878e3e1c743918bab06b6155c0e885b30b560df45cf818f0f221d1c3cc81b70aea2e1a5cfc71d0e4616cc2d58b888f9b223c3e64b8b8e3a1c8c1e2816515b616cc2d58c53171305245c3c54117492e1638e87230e3e2eac3908ba90b7216cc2d5865d0cbe2e74263865b170a15042574b858e3a1c8c1e2816515b616f42d5849f09d22e942398149172e2ff4626844918952e0e2dc83c5077e00340a0484b8b660f141dc884a96a70f141df85b902791e0e41587829697014c0054b438e461c7413c8634967b045c09f419186b60642593c6611f752b3639187210e3e19e42e3860a95571c8c38e8aab0b9a2b32555c7230e3a2aac5bd4b078b461d7e3bf886f10491d063a0875e95eb223c3cc4af3826a19bc0c8485f90ee217a575c22b03f92b7e026816495bb03744f34acd8ba62c02555c5cf15e52a963458ba094f70c8c7dc4a158e461c842f2871d1752287c5808b7b0ba600845e849cf81fe1a2c61f49b7997a148c66a47638e8a1d8a436c04d109b03a4005484b809a066a417c73d0f960b523fac82f0b891cfe021859f8b8a3d3420440758e421c745c48723170e1c7c30880750b3e3e2c2ef8af50b9e322a2cfc71f0e3a1c845c48b8b167a167c5a5415d8e3e1c8c0ae86108b3f1c8c390871f0cf6171c304407580b21c7c391861104c6167c00c87f50e3a2e1c38985bd0b6616ac1e283c307720ec430488130be61cfc53d807513be066c0ea829b090e03940648f3b0ec20a0423a8743164e2e0c428861b0c7d1fd6390871d17121c7c5c583bf0772197433082e7167919be3c988830ef9167e390871d17121c7c5c5859f0cc219bc59e459f8e3e1c8c30882630e3a0f0c1df87f5049e167c57a47f58e3e1c8c30880590e3a2e1c38985bd0b560f0c1d885cb0c12204c2f9873f14f601d44ef81d50536121c32188510e861d840628089050211d4593808f17051cfe38e871f17161c4c2d985ab07720ec40e8855706b61bdc44487430f2e063c0a183450a822d4c0a58b848b3f1c7c39186110e421c745c48b8b170e1c4c19082990b9e1cfc03a8a7b0aae0d6c7dc86f70b3e221c32187ef8e82213239fc7210e3a2e243918b870b9e0a6419087130b720f141df89df090e190c425873f10da1aec2878141142919be38f83bf0e46184413183b9052b1974173415d87860ee413240a181fa2d1c07f852d062e1c8c390871f0e3a1c4c2d983c50772028432e815d15be2b6c56e85cd1f721aec51f886d033e1cfc4258643052a0a6c54e8075136d0576050865d01fa2d1c07f852d0206)) (q (ReplayFast.packedGroup 6 0x155c1ad801901862e74089819b143e1c845d4850f064602fc2dc85b3098e03ac5a083bf077203a400882e703a201d40c7806f0b7a0f141e1816313ce03640058051188d01d638e87230032030c5ce819b143e1c7c5d5855706b6044c3908ba90a1e0c8c05f80eb168201d405e80fd0e2616e42d985ab0f261e5c39e87430fe222240c6865d098e03a45bd80a10dea0ac45b286d7174a150424f8ba102022b6c296816d16060fd216ac011036b10841e9418d8f2e1d0c444871d0e461c7c5d5855706b61c4c37b40bf83a202fa089c075017a03f4391871d0b6616ac1e283b10225030e03a80bd01fa1c7439185b30b560f141d880c30227050c0e38b8915b5030e38e87210e462ea438f8bab017a03f41ad85570b720f141df81130a0e074419180ed017f04d4337818c80eb01d406187230e3a06d45d280551eee20d203ac7230e3a06d45d28f7701860154005871d0e460f0c1d883b9077e02f407e8f89143e16f41e2806f01ba279c5bd801d176a017c05f8074836b030c02a80bd01fa1c7c38e872317560d6c0bf872117521c4c2dc85ab078a0f0c1df83b9076214740da85970ae215d42b78b9715b62e840e5846109ea13ec07386570d0a05ec00586ed00223e2450f8b830646172c35c86a910d60ac439e8b410f96198407582d6836b1474061805502fe06d4072817a836b14740618055028602f407e817f0e461c742dc85ab078a0efc1d880e502ea072c09e81b5143e03ac5a082b1056e2d1c0818ba10e421c742dc85ab0d5213ec14ac46107c906de18c837b074d06d605e80fd00de1c8c38e85b9078a0efc09e8be1036a287a061c0bd01fa01bc391871d0b560f141d881c715b6030c5d281490aea2f8c0cd8a1f01fe2d1c0da80eb1682315c38f871d0e462eac36b82b116c906d638e87210e462ea4191850f0e3e2eac1ad855703a201bc38985bd078a0f0c0c687930e7a1df441181350b4600640608adc818702f407e871d0e4616e41e283bf0226030c38e8723076216ac05e80fd078a071c56d85b302022e840da8b9d093e14fa0dac0ed182d066e05e80fd16a5030e38e8723076216ac05e80fd078a071c56d814701862d92089c13d143d02fe391871d00220f3c5bd8b9d017e044a0b2c7230e3e1842061c3b907620d1205ec71f0e3a1c8c5d5835b0aae1c845d48713077e0ee405e873d1102030c59386f7052a2d02061c0c3001e0f540f180bd0e7a1f2c38f871d0e462eac1ad8721175205940da819b1682198418e82d4836b030c007806f0e461c743908ba90b7a0f141e18aab0bca30e45f78181006e314406c81b380a23f020cdc0c303c602f439e88810f7e1c7439181ef0456090458981b31e8e16e42d984c701d2066c7e441b38e3e1c743918bab06b601bc2de83c5078603644f3805d0526094a0cdc71f0e3a1c8c5d5835b0aae1c4c2d985ab07720ec402880530dea15041a28bd082cb0f0c1df83b9076230720b1c7230e3a02e402e8b13001e07bc01b40c382c61c7439183c5077e16e40a08a1f01d62d042de83c300de03744f38b7b142a030c0f7805d1625058e38e872316f6044e38e87230b7a0f0c1e2806f01ba279c2dc83bf02822eec00e8a1e817f1c8c38e85b9078a0efc07680be81871c7439185bd07860f1403780dd13ce16e41df8bb5003a02fe0a08a1e817b1c7439181d100de1c845d485bd078a0f0c3be80bd143e143c1918133003203744f3801d16f502f62dc83c5077e04f4435806f0e3a1c843918ba90e2616f41e283c302c62e8428080bd13ce03740898031160217941908bef184a1ae40c080be817b1c7439087231752058c5d080bd1682030c0cd832102ca2c020cdc71d0e4602f45a0816317421c74391871310d61c845d48501018616e41e283bf077205040b2819b001e06dc173865d0d75066e1e283bf0b72050405c803682cb0f141df85b90282006438e87210e462ea428088230eb61c7c5d5855703a21c4c0178b7b090a168c7d080c70af22e940448adb021e05940b6800a82c71c7439187d70e3e2eac1ad81d10e422ea43898115022e2b6c5a3831906fa0e9c38e8723017a2d043cd81d100de1c845d485bd0b720f141e183bf0282030c4f3803101b2044c2f28089184a2fbc0c081b2818701bc391871d052e0a4c5808f8b162502f638e87230e422ea405e850b16f502f638e87230e422ea43be8163143e0c7438f8bab0cc20b34435875b03a21c4c2dc83c5077e1aec0a08019036e02f408989e70336030c064419b8e461c742428b7a8187006403787230e3a0f0c1dc83b105260a345898b3516f609942428aeb0186022413d411380622aaa05ec3c5077e1c74391872117521df40b18a1f0b72066c09e831d0e3e2eac330871310d61adc3eb879b06b6074403785bd0786060405f8ba1022a045c56d8b4706fa06cc1d38089017a0fc205fc8230f361c7c38e87231756155c0e8806f0e422ea438985bd078a0f0c3458b4702262b6c2bc85a3036a022405f83f181b2279a0cdc71d0e421c8c5d4831d0e3e2eac330871310d61adc35d877d02c6287c166819b184d06de0178aaa83371c7c3908683078a0efc2dc814100321a1441187f10e3a1c8c5d5855703a22ea438985ab0982308c5bd8aab0062279c24285a307e2132c1ec84f31741058e18e81d10a1e03ac098406f8e3e1c743918bab0e42) (ReplayFast.packedGroup 6 0x1f4c00147798fa61de23a8c7d30ea11dde40f87768edb207c3b6474f903e1d3a403c84f100d1f0642787c08fe721bc3f94805910620123e8c8830fa12076447881c905b211442b478d908a1e323b5c8450ed51d4e4318752904f21dc41e474b90ee1d2a412c87510a9208e43a883a8b8b20dc2e245a3905a168a410c8270b451f7641285a28fb7208c2d147399042168a1d3c7dd074d19de3ed83a680071ce40014499879a126224ec3cd093906e60e781b8818f0754063420583c20812101c1e104050f861e483e08377073c0dd429989060a6203dc07b0ced190638e86408a0f1c7c283466f83ba19ba16bc01505ad0c860ed8320959b005c1ea40cf801e033a0cec1d503392aae38d8fbc953b003c57541ed83be07b2548c1d71f452a3e3a28b9a81bb077406e40d783ba035a06dc1dd01b503660ee80d8833307640cc419783b2065a0e5c1d70395071e0eb81c68c9f1c8c327414183b6050209dc1db027504f60ed813c8d9f1c8436747118e3a1c42366c7210d991b2e39086ca8d931c8436446c78e421b1a0e4c1d703911c3e38e870e8e1b1c74386470b8e3a1c2a384c71d0e111be638f86f88af307742bc43f183b60fc2546c36b1f211f7e1d385a31f2e1f7a3eac7d5074d29ee1d387e10fbd29d60de80b094e3037c0de8fa8908707847ab476180a21d823d4c3c9099a1ea2142c5c51e56210a13fc27f075a0a123cbc5eb0f2d1f1e44787c694af3cc43d147a98a461ea2526c7210e3a01bc5cc85cd16d528fe2f585ef1975287e03787230e3e2d5c3698b94942b003462943dd9e6a0f724f5c4d507c127a6390871f16fa1b445ba49e78d621a4a3ccc7230f32279c2e985cf16cd279e3918721172617445b449cf8a72107a432c84510c921ee422887a8faf1c843eb47998e461c843cc47f1939e32723ebc7d70fe22ba42e68ae293af2bec2e68af0939f321c2668c7a93970f241ee49c9939232d462749c98a4e148c62649ad8e421c740378ba70b9e2bf2440c5b30b561504073853a8fcf20e43f3486b87923dcc792484b8e3e1c745b88b6d0da22dba310c6210fcd20e643188428dcb1bf437247d78e461c843eb462190c6210c31047c98f3a20ac3e447918e461c743c88b2890670c1409247f18b9e174459147d796662b9c2e98b208f97037c0de81248f7f0f2479b47b59ebe12723cfc7ad04091e6657b8af90b9a2bba3cbc6fd0c411e4e3918721165a2cac2e68b1e8f232e3c30c8b8c8ec306f405b475f907217123a3c71d02ca2cc436b8b1c8e8b187430d806e8e8720cc79f473d9396276404a89b28e2707847be46b983a203b418f81348cd719ac2e4467786d6067a14cc71b05321744321466f854e0362320c5850e21165e18082cb070e04722bcc493055e036a296c71b0c810a3e147863e8a0f19dc2b186f88a031c7c19886730d95067e0ec819e89a703a425744cb86b61bd21f8c11706520c821e2c3230a1e168c3af81308643145409e40cf819e08e401b431d8f6a08120b2cf6f02c90c6632b8f4085af10c40278080836f20ac3b0419d8536121c0624191809a00547d541658e3a1c7c3908bad00de3ec45c041638aae06440ce86f6817b13a408f40a1817a058c05081650e421c7c32a80e5036e19e205ec3b9078602f20cec88910561e5a0cdc6510b91058e1dc83b1068a058a0c6c18d151629c40a88a3e831b0634561814916c5058e2d985ab02c632dc29f41638b660ee41e2819d01421c741e18f4704ca311c0b18b6314e205240ae819b158506de1e7800a82c70ee41e18f4704ca16cc1e2819d01421c740b18a8b031a05740cdcbdb00160f3c56641638e3e1c740a58a910dae328a050c3c3077202f405040c38e8a1e7a050c16300a602242d983b9078a02840ce80050cba16ac1d88541068a0f941f3809f015202ac061819b05ae2fa403787210e3e1c7438985b9078a0efc0db814100ba27a44f589d7132a17342858a7a85af1c7c38e8b17153a2c445c38b0a836f0744037828f0e421c7c38e87130b720f141df8019006a04f408b8b4705ae121c02e80c7162e2c543b0835b1f0e06da16bc06f0e421c7c38e871313d227ac4eb83190b9a142c7dc419b80de1c8438f871d0e262a3c4d68359090e0a6c0cd88810e7a212432185cd14e9066e38f871d15221c4c2d985ab0dee152c2a08a8a831f3e0c321418d8296051c56c41638142015c089c5f31eb1030e38e8a570e3e1c7459c8b311f5e2c7205fc0bf135a018c4e440bf80be018452640a1877201541e180510e461c7c050860b017b3d1c13240a18b7a16ac2f8807588ea0f92037c7230e3a16cc1e283b900de01d40cf8a8c80eb1c74390872317520f0c1d883b9077e02f407e80751f12287c2de83c500de03744f3871f1756028405f866116822dec50a801d176a01746618b12817f028438e872307860ec41dc83bf017a03f403a8f8915be287a050c5bd00de1c74390872317520f0c1d883b9077e02f407e80751f12287c191850f078a03744f3871f17560d6c2ab81d10e2616e42d5865d196e1bdc440873d104621ac35b868509ee2e8426884d317da2f3c06085a280eb02f407e871f0e3a1c8c5d5835b0aae1c845d487130b7216ac00c80c3173a066c50f850f064601d432e84c10dee220439e886b0d6e1a1427b8ba109a213541f38cac80eb1c7c38e87231756))) (q (q (ReplayFast.packedGroup 6 0x3dbc64583190e421c740b286a9193a315c18c82111ede0f0c1df849b0e8e01bc37e8cd518ea3d1c6318247042e2bfc3448ae08e8f0c6462b849b0e421c740b286a90f2208441e183bf07720ec45c88a8f168e31ac1778c31192e03847a280a089371c8438e81650d521e441088f270b9217a4358849b10622a3c4bf449b90be2a3c5d4868e86331e440b285c90bd21c8438e849b06321a9c18384c91902328c1e58f271ea23d7464386918a46127224dcc5119223dbc6458ca305d21a446408c9d02ca17242f485b30b561bf464b8cb71e8e14ec6438c5f0a4626b4109849a8d2305942e485e91ede1c8438e8c8b0e8e32fc66086b10dfa25fc348474782ca17242f48ca307963274348c7210e3a1ac437e869112fa1d164328f5082cb1c8c38f83c30772171c304860b0842315c0b287450e8e20ec10882e9085e3dbc21f82651e92005c32c82bf001600f464084090ff2217c64e8a8f19161ac4348483b8e8e315c38f87230b8e182462887210e3a16cc2d5842f1ede196432d853b136e20ec6398c7118da31d463786b10dfa148c5d349b78bda28fc660483b8e3e1c8c2e38609085e32041e5871f0e46171c304843f18ae05943a2842103c217143ff840900862fa239fc3cb0e7d1d1e64b87910ca2315c391871f0b8e182421f8a8f0141059632c879102ca08442dc85ab0cb60c142cfc4f707cd059638f87230b8e18243c8859f02ca0c6438e85b30b5610bc7b7853b16622d34037c7210e3a2cdc3a3806e82cb1c8438e859f166e01bc0b28f6f0e8e333a0b2c59f0e3e1c8c2e38609085e3dbc0b247478b9a2c920b2c71d0b6616ac32a865b0a762cc40b289b719890596390871d166e059433086b11632334415b87468b3f315c38f87230b8e182421086590caa196c5c983cd107631d466c8cd5085e3dbc21f81e1198233445fa85ed0d62010c599859e9077315c32c865b17260f3438f87230b8e18242d985ab0bd61bf4639842f087e078465f853b17e6148c02185c50ffe20ea034c03f00d12e4e66486fd19952e461e183bf07720ec47bc8c6a951f328c37e8c9c949b07a450fc7a311233ca41024881904e17623c8cf6f0f211d463a887ec8f23044c6408c510f2232423ebc7ef11211e4e115820c8f23044c2de8c510b5611c463d84470f221e4c6454791991616f462885ab022611c45478c7b088e1c8c39083b907621f5c526861917261e4465186d1143e2e441a2888102e21bb47e44791888e29342dc85ab193a1a1c35886fd0f22335465b84f296671d1439187210e3a2ccc30b8b3698af31446484c558be6314e027843508351f5e3eb87450f313146391871d0be218d2627c5f10c6531362f9841a989718c43884c4786561b3261fc5590a8130ee00b83d284ff09fc140829f041d30e61c881c8985700541ea4c27816e02c4612c2a101b907de15981f695e3099c5784c23888e102260bc4cd07c130462c7847097fb04745fcc51502812fbe177820497c313545f04bed86ca0a741e34be38a3204f23d8c8650f612d8e2688b6297c30bbc34a4bdb899a0f7a5ebc48b07c92f46116820c979f0b841634bbb95de21525dac2a903f52eb62688b649757004c79c4ba989920f9a5d2c4c907c12e8607482ca973b13a41f3408789120f42041c087000a020a5cdc32b0d952e6622c83e4972f03a416448638892218a5cac4c107a92e3e1fa85e710412e1e5c384ac971b00541e94b8b9e9e2d4a5c4c4c109562e1e00383d6970b11245c1c7eb07c12e0611a8b7b85f6083a3a1c4090e4e1d0a5b8c40d16df1ebc0ac4b6d8fd60f7a5a0cb4108112dae1398b69846208325b3c17503b206542e04b65896a1262573c52515cd2d8e177810c96af0c8c3ef4b53842a07a25a0c7fd1eba126259cc01107a92cd622383e0965f0bbc792479d8f3a0e9a596c4411657068405b4b299e86103243ac87510cd2c9e21084b107ad2c8e00a83d507a614442b085c0964317842ee8335163f144c3654b1d8a3a127258bc4b107a92c561f683de96271ac43334b1190ea1712585c7a109312c0e094810b0eea3da2580c1bd015d15ae258849885c70b8c11481fc86df15ac1b7819e95fb09cc57dc227041910f621e83d695f311243df4af7825203ca579c4cd09a237da578c2e904212bbe2648aeb88820fa2574c52507ca0f9c22084c915cf10343d7885495c720543d34adf84f2083256ec21300712b6e22083e49497099c31e863680d302ec396875300d1273e1828210912701347aa488f9052224a441c01707ad21de1e6800290eb205424c486f802e07fa431c1b50811215e0098c528df71bec34748558a4a1272427c44907c1211631f883d8fde208224dc1df093520ee2f68b2e878b074c1e2416383a2058a41bc7171f7120ae02a89ce8d73142435c428f8e360a3a2cbc0e10b2d207e008803889971c5c26547f78e322c9a3f0c72114951aee38c86ba8e071c5438147058e2a1c1235bc7190d6d1bc638b86f083d3077c0f443df87920f7a0f5c1df03d5079e0ef81e68193075406440c583aa0312321c71b0c8504d60e981348263074c098412f83a604ba099c1d302651bce38b86f28def1c5c37b46ef8e2e1bba37ac7170de910261e5840888170f2c20544078796101a202c3cb080910361e5840c8c7f1c6c31f47c58fc21f123e9c82b0fed1e76415879c8007) (ReplayFast.packedGroup 6 0x96c12f83c69e570da42834f2781d6240265fccbf187615845664cd98bea119c20d4cd58e92009a668c4cf0931333e192820e999b160c23b430b86160842665c22b001e2f440fe81131993083c1c5832500dd2566194820e92531f343db4923891a03720f9c1f3041924861f68129118d187615080a501b1185e4948617124618744ac46178c32185c490495f8b0a1c32494c95f12f2186c4944cc58a2e2b32625c393189533062c7838f871e1c3265fc589159a14442e04cbd8b1a30e265dc35d078d15a62b4819e996f15940cf4cb583fe0cb40fd4a7594ea2c4a11ec00f047a07f2656c51109f5325e007822b192d328e13c8210993b15842e04c9783f60d940fe4c91845a083a645c48908e9321e35486ad0a261b3a625c58f18951a3649e896b0d1a25f2640c333023931ee094802897d31ac45f485d88f5f148c3d74c7586da0f1a5d3cba7021531ce11b820c8f5f10343d7849c98e3311c34d85c898df0c9c6314c6d871a046c2c681ca8c7716442c9863a98c70a941af83c698a308b42f14c4d877a07740eb81d9076e0f041d781db03be31340048c510e42307462d8c2f18622f0c0948895115222b46318c4500a2013460080bb17cd318e0c081a317ce012c6004c5f834606044744c5183c2319a626c1e1189a001c07280e901c231446334c57834622b2628c5ad077a07740eb81d9076e16d41e083af03b6077c60e8c5b188a30bc6188bc3025222a44568181034605245f38c0111aa02047c680b0989b077c4dd8c5a986307740ed800f18611c860eb81db0e4130c611580329717205c24c4a17842600ea502c4cf1ee11eae10a820317161eaa4c8c1dd03ae076c50b8991011a2812601c65b09550c761e4831c97eb182c3068bf386d2159c37c4bed891618ac151864e97d31fac41f4bc7891e193a5d3c7790fd92e4e2c485c09723001c798874b1e520f7c01482050992049c1748120971b0e1c2c3816f038d2dfe2f7852908192df61e58f2e96f33ca479883df0d1608125bbc2e105892dd63508b9a96e7144c3664b678a22127c27b4b478b162d1a5a6c0b50166163408d838d00a2071a5a3c38f0d4a1c325a1c42f1899146e28d833702812d0615780dc947f08642ec8a3f04092cde32a82df05892cce28d813c966310fc5c646338c8a2c941c98632964b191431b4b238ab615842564b198c8a1832585c23505fa083a037c06f17d92b0e0378b22957301bc5b3417980de05e22e0c06f0b810f1e03783c68e471c8c56b4a6f829229ba54dc03f0e692a5e334815914eb205442c49e995c605624dbc22b041d26b62188f6a90770e04382483394f22b240a38b509027288c54d814b152d1ed606580348f3f07843cf47ad8432080a3ccc01703f51d1640a8158863b078426a82ef06391cfe0288a748e472d840a38a888e430c1408e471f9e9e07aa38ec52502b11bb6024840c850b0a143cb40a18e8a0282347c053016d16f607088328b7307843d682068b6713443da45ab80aa14e420e43c395722ab40818a02877f1b4456143b98d0a1c0a1d8c0e90959059601e800a82bb003c11580388227003c3cc40c38186168a055c00d10d9028637e868e80df044c64081130e4216cc2d5815d07ca1104037846d02ca300c0238ca30bde028440987f10842325c3a186590cb6327429d8c870d62148c4b840a1939201be03789ad087e10841d8815d07ca110462f83bf17d101be4d6806f02ba0ee42e485ff087e26dc1f383e50b7a044c2d5847501561c8438e85b90b66005c56681fb0016128c10486a9098e20ec05043b9935a10fc210806f02ba0ec41f384c907ca16f408985ab08ea02ac22087230e3e0f0c1dc85c70c16099400b8acd17d2002c25884a300862d0464343bf83be1cfa1d8c5ed1921057663d83b1077e27a4376815c8f3308ac0fd415d87620efc4f48f6f02ba322c4d6843f07da10845f48bc700861e64648822b0bda317c0ef8742877f044c2de85ab08e211cc2f88b4287630f2c7b7815d00de099c391871f07860efc1dc83b104fa09ec79385f113d2204c30580a5191631ec635843f07da09945f48bc7002e010c01b82131e66080a57fc2d303d51bb62238c9082bb1c8439185dd191605743768f8095c3110443546ed82ba01bc1e183b10be21bb413e4a8f9eea080a51fc73b108105760ae8ca293d31c8c38e8c4e8e5f0f2c39749d785d20b3416349c98be217224dbc06f0e461c741e183b104fa09ec2f8846d0c651fc62f884058caa17220aec11302ba1fc41f383e5088210124d6c7230e3e0f0c1dc861118760f4c00a8264880b1c8438f871d0b6616ac6408c9d079617bc358894d1e5a2df45bf872713d21b44202853b093e212e21083d082bb325c65b815c90772a3c648415d8fe201bc1f385cb02261c8c39085b90b6616ac1e183bf07720ec429d84f702ba2dd45b9883b0b9e0d144eb86551e8e093c2e480110be206cc140415d822601bc390871f07860ec44e480df0caa3d1c33c85c90be2224c140815d079e06ca41dc71f0e3a2d3c5bc86d316ed1fc608987210e3a16cc2d587f1193a1ac45bf86fd13d2324429d87f98be23ed23f8c1130b7216cc2d58c97196e14ec27987f110951f5e3eb863e8f232c2c1f047478fd6272a037c11300dd126e13582028633011439a41198232071a123cfb70fb505967b78c8a80df)) (q (ReplayFast.packedGroup 6 0x2aec0a283b70b6a0e741cf8357030e0d4c0c1835b16122cec5b0860316ba19b40f3865d0df119b60ee89d3090e076c50985bb01922e8c0db85090a1e21445ac8aad0c86172c7e841e7961217f459d81dd13a6076c5098945189a006c576873503de1e9c0f385c90cda3182533c6f70902091a0c7c29b090e063a41ec1d903ba26ac5348ffd05260a6c52486031509206e3008ac08ddf121c41e8aaa8183075c0ec8ffd15a612e40a48b5f031a15cc38a81dd136215344f8865d039a19c43398ab7154e1424076831b018112e67fe8ad313e219740ee81d7039a07644d08a2b16be15d40c687150dde19c43398a6714b2151c284831b01de030661485290a4e308425c85f31ffe206c40c8bdf0f0a1f6c06081348ddf075c0ec8a2b070215d40ee89a113e216ec1de81db14de2b042a586ef10fe221c44687ef0e061c1434286130d9a172c5558a6b0bb62f745204ad38cba3ff42dd83bd03ba075c0ec81db029605444cb89ed16be063436e857306f22b4c51e834f0de221fc443888d0fde1c0c38286850c261b342e58aab1472176c5ee8a2095a7075c0ed81d913da19c43398a33144e03bc6144a8583ae0764542814715a527560eb81d91ffa16b41d7870d031a16ec1de86cd1fce07740ed86450bb600ec8078bd9003600844ea500f83ae076452181471529403680585bb077a1b340ee89d303b6284c32285db15da2f7601d801b17b32f745ec86fd17a5402e2df83c10ca21af44e4864e96bf16b41d7870f0e1a2d162f8819a955b3ff45568b5e8e473ff40eb81d90e452b561bc8702955b075c0ec8ad494bb3ff40eb81d9168a2ab40a48a5ca013013c20e50078be2191431a4fa988ce3ea2802c29b0c7d211614d848710892d5e2878b56a0071bf434a50018be63ffe02784350839141e0748b970a0e12b256cc6bd0bb90efe1df86d70da62b621dfc3bf15753ff60eb81d902ee3112281c1d903ae076c4f685030a1e28d45cf8a3a9ff717345164ff38f0a1d8c7f94ff99fee2ac27fac48515612a1e7fa8ab09077007453041ad8b9a29820c4c57f107504c60d6848705361f7c1d38185031206dc3c1819d034604c20d6c29b03590f1614d850f06460d6c1e281ad835a06ac0d383a7036e1e0c54343c586b6155c243829b0a1e0c8c3ef85a3035206943b1819d03020f121bec1d7157607641c0837d031a1a7c5a24ff78f0606dc2868ff499af14345624b9f8b5a0ebc34e870c9737075c0ec837306f22abc37fc69f03191bce0eb81d9028e1a7c0c681dd136a121c1a685bb077a073428086cd17363fa456b85cb0cba335c379888711121fbc41486ff173d1a7e2d683af0d3e1c327fac01d090a3fce09a818101913fc633a8a8094e700745394fef83ae07640a8814b0dae28f27f6c1dd03ae26c414d8abc9fd7075c0ec8abf029229b2537c1d703b229ba544c1dd03ae26c4243847f157a189c55a49f183ae07640ed89f10292280a543c19d030204c219dc1dd039a07640ed8a6915122a1c4d589fb150a0cec19e871706460a6c2438a7b10a618fa56aca87028e2b527f4c1470aae2b5a7f3c1d703b2076c503814713f51e7607f83170f3a06ea7f2c1d703b21b7436987229583075c0ec86d114df29bc5604fe3864a0c427f0c4cd16c93f7e7e387ed13953f762af8f9e8e631cc40ac4fdb81ca0d041644fd98f16055a7ebc32f0a3205027eac11b0b1a071a7e9c07d0ad13f4619886750d9d3f3e15380dc9f9b01140014fcb898613142e04fc9885e10727e3c1e100052b9e0248ae69e5f17b40238f2e9f8304ec28a851909513ef61b6829d04c9056e7aa852702b53eee20e8489083d3ee61da83ad02de0d127d8c48b0c9d3cbe1e5844d1e5d3ebe400840c8fcb001c00287e49f5b164c386482b81ce20ac29c85c7095d10f600a843c98df0e0c0ff8c6f03f93eae25d83d49f5317d420f4fa38ed61e927cacb430b0610727b0c3cd1ec13dde7bb8f75007a07640ee8015087e02027c8c4b115993dde7ca840f07a614747bb8f95082a3e447d485b50b7612542588441000e3e8c2638fab033630f2395c72b101d3ea67ca8f9108823ddc28e8fad000e3ea47d1c1d703b63e8c08f4fad9f2a103c1eb4fab87c21e8424b4fa99ee2133c6174fa389923dc27c8cf911f1a00f47c18c789f430b840fe4f97816a30027cacf91007a07740eb80b11f1b3e345f34c3d899a133c61e4f9183ba076416b4f8d807e30027c5c2130bc53e260ee81d701613e1e7b689ca9f0707740eb846101613dde7bb81dd03b2321429c8c451efb010416b8be69eef3ddc7bccc7f008e30027bbcf771eea32140738f4499a717bc2f68cd2817b075c0ed80e301793dde63f804918893dd65f3804318fd06e62bf838103713dce1de83b707820ebc60e4f6f856204727afcf950eb93d6e32a82c68c3b123430e4ccf865a333a7acc5c706ca0da43074f578026098c0ff4f558a4e12727a6c341078d3d262af819e984717b46114b9f8536121c29644fd8646143c0998b9f018d13e627e85a709f13d1e193829f0412093235bc3230d6d21f6074865b1e920b2c0e4c87d070e07242728f469e93196c074838d18da07247a3c587095d3d0629381589e7f171c108820f058e0b2c1c2829f065a0b7c1e34f378a220f9a15cc2b903fd3cd62d285b108e9097e2af853e84bb098412e83c684b7) (ReplayFast.packedGroup 6 0x73438c832309fa0e9c07f834b0692297c5248a5b0bfa0c6e15a85c8831307640ee80c51356058c0638759111a06dc53481d7146e0ddc0ed89fb1ffa1a140c48aad09fa03fc08081a714be2a0c38186a5031906260c381d9018a29a40eb8a3706ee073412c8bb3074e0d240c4425983b6076406289fb063606260c18a5a830f058c0ec80c514d23ff40eb8a3706ee07744d581870b2a096419d818d03120d340638759067a22341dc434d83b607644fd81dd14e626aa19ec18704b207640628a690e460d3c38b81d7146e0ddc0ed89fb0b760ef40e6875b036e3edc1d386f1064619743658aac8313075c0ec8ffd030e03143918553106628dc0ee89ab0b5a16fc044808d14fe06242178474831303140ec81d7146e07744d5808d14fe022c52a8ffd067606340c3825902c629a4309862b03121f5c542433b83b2075c0628a3703ba26ac2d683af067a29fc19d808b14aa18c4387433b818a0764391818703ae1654534834f0e2e058c51b837703b627ec0ee89ab039a0cea19ec1d9018a1c8c0c381d70b2a29a41a7871702c628dc1bb81db13f607744d581cd011a0cee3ce8a5f0d3e2ab419186770e8229cc06342598e46075c0ec80c514d23ff42d683af0da61ba40c6870f0e1a17c40cd8c94830f07640628a690e460d3c38b816303ae28dc1bb81db13f607744d58ffd039a061c369818d028a29fc046857d0f3a2d5c52f869f155905162d683af03ae07647fe8723018a29a4369818d0e1a1c3c30981450c5a0cec34b85c8830f07640628a69069e1c5c0b181d7146e0ddc0ed89fb1ffa16ec1de81cd0dea21fc444888b111a29ec18b83230636297c5568a5b0d3e06342bf870310521a142848ff10d95058e0ec80c514d2075c51b837703b627ec0ee89ab1ffa16ec0e685a10b3a1204243847f10662a1453f86050bee18043918359028a1bd44458a7b063e0c5c1918a4314be2ab42ed8c70828b3ff42d681d703b20ebc3698131831a189c38740c59ffa04c40a381d703ba26d47f3818704b2058c1cc833d018a3fa439184cb028a2222062cffd02623f9c0a3818704b2058c5cd8aad0a1e075c0ec8379031a0dd45518373155e07744da834d0b5a07342df8353150a121c1be88130c0e2b2402f8555078a21440db880910520314212844b01120fdc565863108e90f160ee81d7136a121c1e083af0c8640142e78613152a0e8e104827c86fb121c02e82570f863e4c0db88490192190c00c801b0b963d1c54a435383ae07744da81d90c02180c564808300be2f9a12cc1dd03ae3ff40988147136a076438d8717150a2b5c30086031592020c02f8bae830f07740eb8ffd0262051c4da85ad075e0a3414d8aa3150a079c0ee81d71ffa04c40a389b505362a140ec82931026180c39183bf1941058e0eb8ffd0262051c7f38cd703ae3ff409881471fce07640b1831706460c6c5578aad15521a7c0c681830e463fa47f284cb111221fc44681870aee2b3c35089d50de62a120c3c1dd03ae3ff40988147136a073441484870e062a1434289d483070edc2da86730df1058e0ee81d71ffa04c40a389b5069a3f9c0e683a7028b3fdc56241319ffa07740eb81cd03b216fc1e081db1576284c4e9814504b2058c0c38aad0e32143c0c18b5f031a0e040988b5d06fa172c3f8864e8307076c5098187155a1c640ee89d303ae2aec7fe81cd076e16d40c18b5d078a0d4a0c1c1d715763ff42d681d9075e060c1c0837f031a2c6c0f3c6290e1d060e0ed8a13030e2ab4287871902c609640a281dd13a607340ec85bf07820df42e5864f030629ec0f3888b161201745f880830c021c8c123c5570ded060e0ed8a13030e2ab4287871904b205140ee89d303ae2aec7fe81cd03b20a4c1468b091636060c30286290e462d440c685570dee12042bf824686fb1c6441b86bb16c221cc3018a7b05262c220c3c16304b205140ee89d303b6284c7fe85bb077a07341be818717621b3c2e5818f16ba1f84576803b00362f520c3cffd06fa058c12c814503ba274c0ed8a1303ae2aec0e681d916be063438a818716ba0a6c0988a7b0b3614244458b590dee19c45b0418783ae07647fe8b5f201a06320b1c259028a07744e981db1426075c55d8ffd039a07641d1831706460c6c52e8aad16761a7c0c6857f030e19cc33a872316b2155c28480ed0dee058c444805d00be20a45848833090e18145ae418783b6284c1918aad063e2bb41d085bb077a0edc2da87e116ba1be40c3872284b30edc2da865d04b20d4e37c8b6084b319b455686611676076c509832303ba274c1a98b0900ba0a4c32e81451ffa0ef41db82e703c609645a78ff70f8519b632e81dd13a60d4c5848293030e2d7438b814503b6284c7fe85bb077a07341be87e115da2d3c18f8ff7074d0d4e32e81dd13a616ec1de83b703061c8c0f3829705362bb45ae87e1155a19846618b3a83cf060c391855703ba274c0eb8abb0b5a16fc0c38b5d0c0a2d44240805f03ce1d0440380c5084a0224045808d07ee2c6c5aa862b08e9079e0ee89d303061c8c0c38b5d0c0a2d4402f81db14260ef41db8795154a2cec173826317cd061e2ab8717028a07744e981db1426075c55d8ffd0b760ef40e681d9078a121c55686cf06fa172c55588530fde29ec18b8a5d0d3e2d3c0c6850d0afe20820c1c3b70b6a1be20a2cffd03ae)))) (q (q (q (ReplayFast.packedGroup 6 0x60c2d18763018d04be0ee81d9134207342ce848114c61814300835914de29ec44586f48193173c55540c183ae07744d88ffd03b216fc1e080c91fda0a4c1468813153e18145598481018204bc314864e819303140eb81d9145615340ee89b100d63ff44f883230a1e1c640e680c9031a15cc0b18ab081833ff406281d703b206340c385731456153403589f10a1e1c640e683b70b6a20a444480c0830f0edc2da86f91581058e00e848502a73fcc2d140c9818a075c0ec8a2b0a9a07744d8806b1ffa27c4191850f0e32073406481530b9604bc3778abc825f16b41d7812e82a7075c0ec8a2b03ba26c40e685bf0782054c55e864f1512168c3b18785150d054e2d681cd075e051642281358c261c3a064c1d71ffa03144f8806b0b5a0ebc2cc8571156a032409a8abd0e1e075c0ec8a2b03ba26c41918613200a3fe442841358b7e0f04313864e8193075c2cc85ad075e172c0648643157a04be322870e8193075c29081d9145615341db85b510923edc060c4cb0df229ba035c0c51ffa16ec1de81dd03ae07340ec81db00d605242a6814b1362280c55f80c901821b3c3f08ab10b963fd455e8fed0a1a1c6c55588511fee20a418b85730dfe2972060c0c9018a3ff4035814903ae052c55f854d03b216fc1e0865d16be03040c68a6f0ae62b041ad86f710fe2234097839b1fda1c142ed86130c9d04be32e806b1ffa03140a5814903ae2afc0608a6f06b6153437b88870fde21fc44681d916be06345608573019207744d885bb077a04bc1cc87030d0a1b342e585db1fea190c55e412f8cba01ac7fe80c5029605240eb8abf018229bc1ad854d0dee22240eb81db140607747fc89b0819303147fe806b0292075c0a58abf03b6280c0ee89b10a9a0764549801b019219745af80c1031a29bc560835b0dee22143bf86b9156e19d455380eb185103267fe80c500d6052c0ed81d70292280c0ee89b100360a5c55f85bb077a07643658ff5025e032402e805f10262acc30385ff0b9229bc34b869b0d320efc1e18123188104be0eb81dd13620ef42dd86cf1fea172c0ed8a0300361d743f98135156101ae0628ffd03ba07640c384b902c6051403589f1134204bc0a981a7890a29820a9c1dd03b22684520801b052e054c063412f83ba07644d08a4100360a5c18f81d714560ef42dd86cf0b9607341db8089034602340d48a65034e29ac38d8aab031e214442987830f7a04bc11281e305a20b9c52c41a78b5a07742df81db0c8a00ec23b8bbd031313c41f3415383ba07644d08a4100360ef42dd86cf0b961d743f98a61026b14341fa406b877a16ec06284b90d9e172c0b186851ffa07740eb81d9076e076c0a8899713da0624510831f052e006c0358a390c8a00ec5168bd317aa143424281530f76089411181e3034e031c3ae877f026a0b4c1738a26834f08040eb81d907820ebc044826b050628920a9c1d903ba075c4cb848503b627b428685ad0b7e06dc3e980c707e602241ec844f08ee28c2035c1d703b607647fe80c502a227b40ee899700360a5c18f88eb02a631340e6871b090e2aac423885110a622340db87bd019208947b4872d0ed61d4c0358503031a1b7456a406b8f060c7c41481350a92151c7a981e500d505167fe80c5030e0ef42dd84b90d9e172c0a281ab03ba07644f889a114d6069c53041ab877a16ec06284b90d9e172c7fe81dd03ae07640ed8151132e27b451c8a2d034f121c555850d003a2b420c4c0c51ffa075c0ec85730ade06345cf8a34830f075c0ec8feb02a228ea0b1c0c50b760ef425c86ca828b03142dd83bd03b2051453684b90fc105160628ffd0b760ef40eb81d902a228ec56987e0818b3ff42dd83bd03ba07640628a691356058c14b829b14862a140a28aad0fc2176c80586cc828b03140b18ffd03b229a40ee89ab05362a141a6883d0e460a4c524860514f2154c24085f907420e940eb8a3703b627ec0e6850f028a04cc07f81a714be20a444487f70636296a0a2c0c502c620f439181d903ba26ac1498a491ffa29a414d8a850c0a29e42a98481073e0e940eb8a37039a1df43bf8fb70fba1bd42be814514fd060e0d181ab160e04ca0b1c1d703b2031451b81db13f607744d58a691ffa0ef41db81870312068c12c839d06960d245248a5b0bfa060c556850f02c604cc00d8a4303de1014173416383b203140c381890112075c51b81dd1356022c52a808d14fe0df453482590692296c0c18aad1ffa0d2c5248603150a063419d81ab02c60ddc3bd8781111a1fbc19e86430b9e403a12cc1d703b23ff406281870312022451b81dd1356022c52a808d14fe0df40c68715067606ac0d18a6906ee076c4fd85bb077a07341a983b9155a09643ea8bbf111a1dfc38181330d0a1424365867115010ee628783230fb10df61e083af0c620a021a9c1d9018a07744d581db14e627ea19ec1d907820ebc38187050d12184c52f820905050cee0ec80c503ae28dc7fe818714d2053447f8c4d076e16d419d4189830e07640628a691ffa075c51b814d11fe31341db85b503120cee37c8b5f031a1b6c39b418983b6076406289fb03ba26ac539818702c607640628a6903ae28dc1bb81dd135616ec0e680c7036e062419d8aad04b2140452d8bb306920e9a19dc1d903ba03144d58163018e06dc0c38a6903ae28dc1bb81db13f6) (ReplayFast.packedGroup 6 0x142623985830b12092a280c0e90a01141e41686668a0714942054501860e0b1a27ec237007113c6182818289a70c1c07282c6899703a416344b989ae0f9a249c4df07cd121e3d381ea890315642b0841c88ff117c40b885488bf0124001444b85d2060a213c45f07c9109628e8f7087f70f842208b1d083d0f161e2866887f30dfc3af43f58bde36721f9c3f907f61cc21e2c82d0f490f0e0f083bf8a4617bc7b043b98b4e14fa1d2c04710c50e8e1e68b10814317ac05043a180922ba21cfc3831e990e760238af88737013455c439983be1cd21cbc48907a50dfe1e48fc686fb10bc7ca4379801a1ed21bbc3c913d50dce2f98fc88497196c269424984960eec12442b9800e0ae21acc50f0d6d0d4e2f88b24869f16045b3434d8be218ca1a5c0e10e410d260248b7e867b19545bb433b8aae132a09ac0e1026903061c480c0866f0e347ea432386d63f4a18dc5171fa10c5e0298f8285370e547d642979862332a149c51316e90a362498b40850703a46014259866e2cca112c38912bd088e32d8ba083cf196c5cb407b8aca01ea0dbcb790bb106b628e84c9095d06ae199813c8353123406c41a7885e3daa0d2c2cb031f0d74173418d800e0f520c3c44f04d621aa0c1c0e1058d058e2a285a50a85054e25a8f60829f09cc108414589aa0f7a09ac65906120b1a099c6550cfd04c62ae86f8825f0a7413d40c986c61be2063cd9f1b56111c6d240c5853e0e2c104827a81831614387406b8b5a075c0ec83af1ffa0314060814b02a2031c0c6812f00d616542cc85711462032451e834f0dea221c3f7870f03b207740eb89970c26189c8028a388193075c0ec8ffd018e06341db85b5019104be1db85b51fde03265af86f880d7075c0ec8ffd018e063403580c50182052c0ed815113da143c0ee89970e3216b40e683af02620e5c1ba8a25029e032451e86f5111220a424381e71471032603587191ffa0314060814b02a2075c0ed81d913da143c098839706e628a41ba8a25029e05143e2839b03ba265c0e683c1075e04bc41087ef026a28bc0a988130c0628e442280c90265054e0308256826b04bc0eb81d90c0204d451c414f83ae07641db85b50a9615242a38a3d145e28cc2fd866b0df104d60ec81dd03ae265c1e083af019218fc099ca210c260e8a098c1d703b23ff4063818d00d60314060814b03b605444f6850f03ba265c38c85ad075e04c4429813310260d2c14981450b3a152c2a48a3d145e180451c81350c7d051644581d7039a07642d186f5025e28f2099c1d903ba075c4cb81cd0266168c2408487145e181451c413383ae07640a2413180d63ff406280c10296075c0ed81d902a227b419181dd132e1c640e68133102604c40a2c54b0a9228f43038a2e82633ff40ec81d7018a03040a881cd00d61c640a581dd132e076c4f683230266204c063818d0a1e16b41d78131147a180c0a28a3882670d2c1498a7a826301ac7fe80c50182052c0eb81db03b205444f683230a1e07744cb8719039a0d3c37a8a7b11120a6c14988291472204c2408605145d031e0358ffd018a03040a581d703b607640a889ed0646143c0ee89970e32073436e857306f2031c51e854b069e1bd4444888b105229ec2408487052628bc51c86051025031e0608379018a01ac7fe814b03ae076c0ec815113da0c8c0ee89970e3207340638549145e18043038a3910260d2c7fd818e818f3ff406280c1029605440eb81d9018e28b2097c1d903ba075c4cb8481090e28bc3008a38818f03041bc80c50ae61b740358ffd0296075c0ed81d902a227b4191850f03ba265c38c85bb0b5a07341db801d090a1ce42d1888d0f0a1c0c09986850d0e03f451a84f70cb6141a060c06b0e3203147fe81dd03ae07340ec89f10a1e0c8c060865d018e05242a689b116be06342b9812f003a12140b1813110520e7c14988890dee204c3018a6e825f03147fe80c7029204ba098c1d703ba26c40e68abd1fda121c0a9412f83ae2ac2063cffd018a27c40ee81d9134220ec0eb81d91ffa03045af818d018a28ac2ba81dd1342197403589f10646143c38c81cd018e04c4535812f073e0a4c52286050c06298c5338a6e825f07640e689f103ba26840eb8a2b0aea04c4535838103061204097881b14c504c614d84870305031e7fe80c50a3e3282060c0c51ffa03040a489f1030e3ff406280c1029207640ee89a1026229ac243829b11e2053c03589f10646143c62681d7018e02240d1808b011a04cc5278a650f020df43f7818d0c7e185439b40c783ba07644d084870536031c0db8851035a2aaa0c3c1dd03b220ec4d0413183ba07640628ffd018205244d0857500d627c4191850f0e3216b40eb81cd075e06a40988a41030e20844148807111206ac5228293034e298c30081a514de0d6436887df031a0dfc3878629149d06ae0d481d9077a0edc3018a6f0fee330c52c41a783ba07644d08061084d06960d481d90c0a18041ac86f514dd061e0628ffd018205240ec81dd034e2682098cffd018a05240d481dd03b226842ba806b13e20c8c28787190b5a075c0e683af030e120423f8a6314ca180453781a50da204c20d2c14903b207744d081cd13e215d40d481870902298c3008a6f0c0a0d6400d8297025e1bd40d288850efe04ca0d4c1d90a961524537860114c5061e00d82970307)) (q (ReplayFast.packedGroup 6 0x2d9e25f8abe96c706f408d8b4104952d860e981d103aa073c4f6802b132d2d7e0e981d1039e3cf40b0816b02e227b41f8824a951f0ca454749fb83a607444fd89fd0da227fa59ec32916790c7610c83ed06392d761e6873495f709c457d4b5984ee0c2a5abc3071e7d2d5632a82c896a30c141074b4f8996079c0fe81ff05ee0c046314a8f8a2a2cf2431c0e90cb62c0c7b482e90ed6218c16345598ab216142e04243842a2a3c0f540d581aa090c01d4b4182de21f259dcb3b1c6238a42918e2696773a4429485271d152cce57984cf1d0d2cbe0d18915921a244434489149653005c0fe4b25800e07fa58ec2ff041526c64d88ebd1c6e14a475a49b19362149c2918e34936326c471d4b1b8cb60ec2558c48115612c462ad840f0a812c2616c82f909952c1e17081f88d1b03a4346494186121ab2346c4eb061204922abc0e10aad1a1e34686870d16250257cc659060e1ab253dc2231fc6079a4b2ca7b02190ee62ac83b9098d250e4a186d312c92bb61f284f895d3039407081c695af03940b98ad5871a0b2a265c65b099520be32c82ca86ab077c1aa8661105e3e6a569c6590e152b462b28f9e95970c141054ac991a624e407f890e958b0b1c560cc6f05912afe32984ac957b0e2c15183c69577137c55cc14102392ade3228ab58c1a18241b685630df12ace32984c10955104e61d841304952ac6288841e87bb0fb41ee4aaf8ab214442c085c08dbf148c2f786de955b162423a4aab8242049428c85910b812aa61ea83d30a223272553c4471d492a965eb85dc954710c41e94a2b83c200fc5154a9f807e351254ac0551c45206e1e5881a88bb015422e47a1808e1e823f9c3cb0fe52a4e1e4873488bf0f2c22f49d587923f7a43bc3f713a9195e0f088768a03195c280463f808e18fa1bec5f306f92a260088034950f194c5c44a85807e3662540c0451b1929fe1f283e7046e16242f1851309ed29ee3b8880f093929e6120800f03f929ce3228353069a04bc13d8bf5053e07e2537c5810a7d29b632285dc94d703846ff4a339e5228cc1014a698dce094430745a1859a1682533c6af0bc529960e881d301e9298e2f98e7694c3010c6a9488b839e074c08247178e2a1c5c370450d84221aa4355858b0a191de63bc873b1115297e266849894bb17d40cd4a5b9d9617bc75f4a599d9617ac7624a55899e148c2238f70949f111c3d44a498a4e3c024eac9d50bde39aa520c4d114811bb629286ec948b010c6a04a438b161c2222ec5f308b929061778a28947b1ccc24c4a3b8a4a205c4008bbb0dd928e60f08dfc946f17bc7064a358c8a1782519c2130bc128b61ca87108dcb17ac37248658bd62192515cf33040d28a629190030fae1272513c1290215289640a8690944308b40fd4a1f9d6217ac7554a138bd6346a501cee10bd63b6a4f8cecd0bde3b824f5ced70bd63b42281c52516de140a4eac5ed0bd6397222ec45308ba170421989d38a6610724dac385197526c62928eba935717ac70649a1934217bc2f58e14934338642f68e1c92bf148c2208b70928b162c38748f1808a068c43f8f68911b03940708df091172d8c5978091000522160728dc090ff1dd408648659ea22194801479398621e4a439c65110e521d663a867a90e71af433f486b81ca3922431c129059a03e2429c0e51cb521260728e58908b001c116820f056607f241ecea7190a20ea3c9cc970f2608ac089820f03fa0a741c58ccf078d20ee5e8822d03fa33240fd4837999e01ba419c3890e210cc6340867906622dca395c1e10e5520b607080e51bd1206e2f6875e902704a407c480781ce39323fbc46b08b617023f9c5ed0b890a162f582848fdf039471e47ed8f6608123f0c0e51b6d1f7e0ef8dc48fbb11b41f247d990ea279a3ebc81510cd1f4e26883a28f8b13741f347c387da04a410c80288a07012428147bd896a05623ddc04908921c8c7d7477f81d21dfa3dac0e11c011e862248b29109d1c6e0ef83ff899e0f242e287eb102a1adc24e83ff0e6d175638d87190ba91e760e881d301e51e564008c228f0b133c7004783808235123c0c0e11c051dfe07080e51bd51df62208ba48ef700fc6c1476381c203946f343df87be1e84668475d896a33423adc755012d1d660728e408e830854398ca1f03d51cae022873686330f2418c442588821092391c3c91f991c8616681ea8e0b1fb440b83fa8de3133c37883de8e07049c07c46ff841a0844193824e8deb085c57f46f3861e083a378c7a109391ba616984b50dd1121e1cc84868ddf2b8c57f46e981f23e8c57f447f8cfa2bfa1bcc4cf079211fa0d5c0cb000e0de40d580368d73190c01945cf84361ae42e78afe8dbb0a841e346db860e1aaa35cc3ed043631ea35bc4cf07c11a7e0708db2884b133c212469b899e1cac668469981963d2c0588391038d19ce629843108821094804467181c237d21efc4cf07bd19b617a82108c8700dc09c463f8092361a319c2171b2918b61a282ca8c530cc436743f587ea364230ac35d0445173e3a787a68b47106c2c1853e8b43084c0f5459d8716088a2cdc7ed07bd166611b820e8b2b0e0c2a9457d86c23e7a2bbcd910adf17b46cb441f883e3eec5c9455785f632041074553870a08422a5c233041d151637c86108a8736843588d9e8a430ca409e451f8542036a286c3930e1d) (ReplayFast.packedGroup 6 0x22e40c081850512094c3e0888706ea197437b437583be39fc365866111b909560ef86151d020d1c62e8c59175e0c2c1ae836505be1c4446188b51cfe1b2c10488dd11721ad414483750cee1f0412a461d975e0c2c62681df17762f4c5de83c712f237d430a8e810c3e08345eb8d8b04f239f4320861d0fbe04a45d888e48c3b03a40ef8cff07ca3cec30e803a97af08345dd8bbd0cb6022444ac9c90501007e44a801f118d187e5e981df1cea1fe430f820c8c2b0c1c30a850092f3196c4bc84f090c317d42e4461f84ce2f4c0ef8e7d041e0ba418283071bea3a0426a8e830b861bf480188611072187c31e85e0977b2ef41064bbb85fe2eec1114bd3975e3134106820f07162ef41e382dd04ba07e25dec2a30bc1174e32185d3177a089c5e9829d04192f561258b1b0a22162427d4bd3977a089c3cc496f92d624e4344896e97a32374451801b12352efe1048b28977b005c5de84cb03ce31345d78383078e0d7c0ff4bbd989a2ebc16e83c705fe1c422e9c643175e196c07485d317660c1c28089b50e212eee1c2820a97671b345b98517095526d6183891c8ba7190c5d7865b189a174c18385010d52088c1ae8389129d174e2e9864292f30c1438845d38cb627242e94711975e313411189b50421174e38885d30446154c111835d175e31344a7c3c7123b083c14f82108ba7077c73e87111d0239ec5d78c4d05fe19045d983c7176225f44a785cd0ba625e4156891c9767077c73e8e8105be39fc358897d17631bf47414933845e09c410649058d622442388c1df1cf63ed42f881df1d06196c2788df50996079c1c18e81061639f432086fd12fa24cc47286b11cfe04cc33d84bf06c61f7c1a2812901d633fc48280ab033d190638886410b16092a5d7c2f509960cb4107430b86160bd45d1c32f099520f61c283c68617196c0748ba1028203a432d8ba1027a0c1411184f106ba20f4626822f06160f1a5d0c5150a3212aa5cdc5190a4125b60ef8e751d0237d473f8e7b09aa24c6358896a90eb25b44b58661125920f6107830517c60fc4141464383be07847538e7910ea0b6416e883d0456003c36e89b7189a0bfc18283c70c860a8410646dd801e08ac16e82d9189a00cc4db86dd041920f60ef8e7910ea373c16e82e105b207847538c4d1a2224c47018139025220f4113822d078e2ebc17f8af9172f0e4c1084af98cb21aa457c8afb8a2618a241ecd1103be39e443a8dcf1262380c09482d902720b7417081e11d4e31345cb82ff060e0f1c5d7820d15f620f436e8d930026225405d8d56972f07841078ea6926307847538305041e03840f08ea7060a077c73c887505ba0b646268227078e24c42cb82cb02820e1c28a8124926307847538c4d03be39e443a82dd05b2089c1e38ee1045a3b6418282e11dba19641088b591dbe1b241c98edb0d621bf44be487583be39e40f08ea7173608a41158b9709e219540f08ea703be39e45cd822904562e5c09a8edf045a3b6443a86c912623b725cbce031b9e21d46888139025222ea498c6b112610c2e1c2830a922b03fc48a487590ea0b340ef8e7903c23a9c6e78ba3045a08a41158d11172e380c09c8129002e07fc5d78659060e2e825d7ced91dba3b7c36486b111b92e5e0ef8e7903c23a9c5d18229059a313407e8305172e08441c28ba598c621ba5d1c2cd1737077c5948e7890eb077c73c801703be39e40f08ea7059a2a74688865509e2380c6e78129189a2e6c0fe82e3107607fc1138139119e130c5d082ff060e311c43a4ba1989a0b145cfc55318c52b1632a8c4d15892e6e25881df159a39e25cbc1e103ce3a9c7018781060a0b0a5c9c2ab01b92e2628885630b812dfe026804f0a812de61c5838507560ea4173865505952dde61d82e6838f2ba409081c696eb3efc0058053038929265ba8e4d14923bda5bacb6f1e0614a47274b6f8a4a148c72a4b63854218e25b0c04f00151b761c586dc958316942be416782ce1d9a16acf6502ad034616a80d08fdb2a6c3f647878caa0b8456040d18f0e30b41828c6501c200440688c83183207841e68a650ed6002c01e8f6896bf0c246164ad1854e07ea4fdcfd91021222e15380328f0f0ba460c888b0ede1d9453282d589622ce20b3c771020904261b3819e81a303441668c190cb603a40e981d1039e0ba43ce87670ee2059c16a84ab163613241f8853102122b44616811b13d90b5660c82e901a20b343ce87670ee2059c4fd8be50ed21d4c0e881d50f0e14e463e804305aa019a4fdc1d3039e27ea568c1d3039e0d9c0cf89fb942a0414616478782ce306406882cd0f3a1d9c3b882b103a6073c174824b099204246168a15023605dc2afc367196d059e60c80d1059a1e743b4878b01d2074c0e881cf188627ec0ab851d04962c6c19b83f113da0d9c56840d181d207440e781e70672034462189fb02aa1e1c3b281670afa157c5b749fb808201145f28f3b17fd059e60c80d10cb603a44fd833702cd27ee60c865b01d2074c0e881cf13da0fc40b3c4ab09622992068c1e701d2327c0b380d102e205bc5b0800a81a3074c0e881cd03aa073c1258b1b168e0fc4288898113da27ec636858d0ac603442e041679832079c32d8fdb16be30b40e981cf05d2059c1258b1b099212c4084876f0eca29925afca1516be2d8c5b08b71833e3d245b7c5651635))) (q (q (ReplayFast.packedGroup 6 0x7840bc80a71d52077c73986430cb603a46c680cf04b60d0c16482cb05c20e2c181838d1d5a3abc5d982530d6224940458095114606a44ad425b83c205e46a68d8d0c8638cc43e819718bd033e0bc81e11b1a077c739801f1a0a003c32180e9189a033c436800b1c6621f402781a31d4a096c181878704a63ab212dc1a303c2077c0bc8e730c86170c265890d05c2040c7568eb1121e094c29484e70f423a8a129c1e102f2029c75486430cb603a47578bb31209033e321886d02f207846c686431c6621f462b401f875a05e405380190252093445880cf003d08761d481790c8607846a6816d16e222a20b6c1790c86196c0f0817f030238cc1a1805115ad033e0f08179014e3aa400c81df1ce6190c074816d17560a34067416d8af2033e46c85d1118d02a63b28812814f07840ef81791ce6190c32d80e9014e0b2416c80cf015205b41208039038f2e8409e418582f2190c32d80e9189a078412584ab0ab223947588f2b0da623820b6c1e102f2077c7398643014e37240678a391a0a04a432d80e905920b6409c816d1d4602a400582cb05d20b3400085c3118e0f5461d84b10842204c3b387690ee21c9c08584c907b6104c2048ea482db05e40f081df01ab39cc62683e707ca32fc2448c3a815307840ef80a8819f05e40f081df1ce6005c06781e103be05e473986430cb603a405382c905b20b74165830118d608ec18482e103f60a9c15480d5163e177a06ac4ab023e00dc7eb40cf83c2077c0bc8e730c86196c07480a705920b6416e82cb060231ac11d8dc9059a313400081a10236092c255851d0962033c00581fb02da096c7198d4d1ea6060416a40cf83c2077c0bc80a9802e39ca053c1e103be05e47398643019e28e406a8185043a13940e384cb05b20b74129838718d608ec00b81e103be05e4739864301d2002c0fd8a91014e02a415486390c2e3aaa129c1e102f2077c7398643038e132c16c818501aa0b8458f82530482178a12acaa71d55094e0f0817903be39cc32181c709960b640678a39030a136c0748ab8838f05e40f080cf1472077c7398c4d05ee0c04129418583c205e40ef8e73189a033c51c864301f6005c5a740fb8c86196c07484ab0962092c28e833903c205e416682b11b9204942c38b4102de38cc07d8d4d1e760e1c7eb81c681ab05e40678a3903c2077c7398643161204d434684eb05ba0e1c1258fb918d5033e32181e103be05e473980d51612196c07480cf099212ac12580fd04aa132c35682dd17c60e240608c6b030a192c2f0425581aa190c0f081df02f239cc5848c4d0606094e1588225802e2ca463181fe81ab190c32d80e9019e1324255824b03c2077c0bc8e731d5e089406a82d905c20ac412a8686819f07840ef81791ce6190c32d80e9019e1a1406a82d905c20ac4129824b095608944b782558a2e1b2a129c1e102f2077c73980d51b920ac416e82e105b21a1407e85cb189a2c7c190821d043e04a4682825504820f1c1b88343070e0e147198b2f04a509560f081df1ce6003c7e2823b1115087e45f88dd0d12239210ec38903f3162c38640d58d0a03f40f081df02f239cc6328c690c86196c2658a790706341418883bb06260cac194832703f2372409489c91176237445886411d5609f4472870111720a2c30c835511b2180c47040cf83c2077c0bc8e730c863abc58480cf06060ac406a86a103c2077c7398c4d174a178a09fc129119d03560bc81e103be39cc06782b114f2341475786430cb62c2407e80d50d4e1b0409f88d30252372206ac6430496196c06a40cf83c205e4321865b1d5e033c12586ad01ab272406040cf83c2077c0bc8e730c86132c16e865b1d5e2c2407e85cb0642138c0c2821f18d6033c35485df0c961c3a067c17903c2190c0ef8e731d5e2c2426582dd0b9603f41908185043e31ac27184d91b920b8475682cd0d5e1a7406a81cb171a2c6c258866710b21db440980cf1a0903560bc81e10c86077c7398eaf1612132c16e8c6b050e37242e580d51a0a04a445888e5115a22fc18a821d0702095206ac17903c2077c739864309960b74635865b01d2313406a85c116463daa10fc1e102f2077c6e4837106860e1c1c28e3304a6068c456890d12162424094812b0516087c12ac92905e1094e0f081791c66077c73986430996372416e80e91b1a094c0948d051e7635340cb818111de03fc474425383be078445888b9117e0a2c18a821d04da1f1c3db418583c205e40ef8e730c86132c6e482dd1612172c32d8c4d047609040f783c71a0a0dc41c48343070e0e1409486a91c6622d445c88e5115a176c14481a3118e236413684830c321f1c423852c82f3190c6268baf0ba618741188179078e0bfc38884ca82f3077c30e822d030a39d411889791bea08dc67f8baf0616185474084d504a609540f384cb02f21f7c1a3c12911a622a445d851101e2233a12ac1df06d20b7c3ef8e7f0252234c47085130a22237432f88ce84a7077c30e822d030a39d411889791bea185474084d5046e33fc18587df0252234c27d85810b162354472825503be079c1b18e830da223820c2c61d046208b45d78c4d04a60f1c0c287de84a70bfc2ca8222830b077c30e822d046225e46fa823719fe04a425c8baf0616196c1a3861504aa079c2658fdb117605e41b1835f0412388c45488e1116a) (ReplayFast.packedGroup 6 0x51c00f81df1d0237d4268810d1cf604ac73f84b50932203c3b8810b025233fc11b85e28257077c0868e7b060e3a0400f83051bea134413682ff05ea313432e812b101e1264258813305be0f1c11885e282ff04a4469412b83be043473d83071d02007c1828df509a20ba40a3849503c21dc442f810b0d2604ac28781290d7633fc4388a7f046e1ee427c8221123104360ef82e9060e3a0400f83051bea13441178e7f04da0bd40a3810d000a001c16a84b102660b34158801119fe04e409488c302161dbc3b88765101e03cc24e817f029614740bd8e2285ab051c00f81df0932203c3b8810b0252004467f422f828e007c25a87d8821b0f540ef8147060a37d41838e81003e134417484b10932203c3b8810b025233fc093810d0342217c32a826d05fe0bd4626803907a600d4117820909220f1c7e582df0cf63f6c1b18e2316aa3a0c0d180092006362c73e846f016d0a4e1f383e50517162427b426d860e0c141748147003e077c357826d1d0237d4268869310ce1ddc40a810b093204a42588b3919fd09b618382ff05ea3134136865505c20a2c11682270d9a0f1c28b868106c60db45928b548517313417f826d05ea0974583426d860e0bd466286ca83e70bfc17a8c4d05ba07ca0a3c01f189a07843ef8dc9028e0b6417082dd04da0a2c17f8305060e0a4c1e38db304b2375c11384d10dba24644a588d30042339a145c28b03c2372416a865904da1f7c0a382e1060233143144301845a082c422838505950b5613687df028e0b8416c81e11b923244364426d83c237241368595028e09b4158828b8fbe07846e48c4d028e0b7416c894e84db1f7c0a382dd05b207846e48c4d0516374416a894f189a1f7c0a382d904da0a2c6e882d5059607846e482dd01f608443f0869f05c20e4c13a8af91aea2cbc6eb42f1899a24c216ac7df028e0b846ea82dd05b207846e4801f189a0bfc1828307078e36cc6eb822709a21ac44b583f1041a1b741508bd119cd0a2e13687df028e0b7416c81e11b92313411685df108a0b2c17f81f3957a0f1c0f98bb484db07846e487df189a005c136883b1ba109b60a3826d1e5612c432c8dd71bb21f7c1708dd5059a007c3588b13128e25ec42c86d70e8909b656687de828f051c0f08dc904da0bfc2ca82c284db1f7c136826f802e07fc626825c828f0a2c1378dd704da07846e487df003e3134003869f01ca1f8441d84d11ba22ca40ff822705aa0aec17f82bf183a0dac1b6867b1baa1ac44b5894712020cdc0a3891085ab001c0f08dc90fbe313441d8dd10516375c00f869f09a21f84070826f05aa0cf46ea86b11bb225ac2938971069e2b3216ac7df04da07846e48c4d0b2a0892145c26d03c237243ef8c4d0cb20c1c1628211070a0892137c26d03c237243ef8c4d04de001c41d8287998a1b32137c26f002e1f7a137c26d03c237243ef8ac50d9208b40fe426d83c237243ef825b85ea0876114820e82f31a1c4b7416d9cf61ac474040fb923a08441c883c6819f31341618361107a084200fc1e102f2077c739801f05b2190c26580a7864e2ca200fc1e102f2190c10e801f09823ab200fc21d0962033c00f81e102f2029c75481df1ce605b416682dd063631ac6e480fb1d5e1ac458988590eda03e44a6812703c2077c739803b1a0a007401088a30556246a07dc643061213ac07d822284a70f9c751421d83c205e40c2c1df159a39ca067c01f03c2077c0bc8e730c86196c07480cf09960b7463581c703c205e40ef8e730c86132c6e482dd059a088c51c865b01d200042e18017030a092c255851d1f3a12c425d821d187600ec21084291a0a3a94409840b0e4e1da210ecc4d0b8214dc1a2418583c2077c0bc8e73002e37241708ead014e0f5418d81e102f2029c75481df1ce6190c01d8d050252237446386b107da3abc2738ea2819f05e451c801f03c2029c75481df1ce6190c18880cf1b92061412584e71d4605b416e8c6b00762484682418583c205e40ef8e730c86061424f8acc83770b84099418583c205e400f80cf1b9228e405381df1ce6190c32d80e909562acc25d86cf02da0b741588c6b0c86196c07484ab097607840bc80a71d52077c7398c3b0076341409488dd118e230c2e68185091e23620b6c1e103be05e4739801f0c86313411281e68077005c11c8ad10075033e321865b01d2071a00fc6430cb603a400f80cf0602071a067c64301d2196c00f8ba104da0eb41b881e102f2029c75481df1ce6132c11182e10c520e241c28ead038e050475880fd0d1a04940078f3d1d5e094c27484e50d6224944be857f0dfa033c04481bb0f9209ba067c1e11b1a022c04a88a312b612340d4804f08e5007e32181790cb6007c2cb8a38803f0ea40f081df02f239cc32180e9050e096c11183431b92007c0678d051e76003c6a6816d0439096e14383a903c205e40538ea903be39cc321865b01d20e0c18182c91d5e2ecc1708dc91d5a007c06786b11a0a3cec46e800f1a9a3e9c0b6c16d032e096a143c64304da07840ef81791ce6196c074828707060c0c164825305c23ab2143c64304da0ea40f0817901d2088c1a18dc9003e033c6828f3b1a9a065c0b688e884db196c074838715a9096e0f08179014e3aa40ef8e730c8603a462680ff020223bc47c83030f0e2dcc7578ead0d622402067c3ad0752)) (q (ReplayFast.packedGroup 6 0x2b3416a8c3a819f033c0f081df010a0352067c1e103be02147398eaf003e12546268ea302be03ec067415f803e13340f081df010a39cc00b81ff092a19547568acd1876158430384c70a2221d207dc183058a089453c8a3909f20e1c09c822e819f02140f08eaf028e007c75480cf1d5a12d4358896301f60b3458988590eda205407c8499024e1324095c4d1021b07cc51c40fb927a07840ef80851ce631340c182c5044a28e45f183870712245446e40cf83c2077c0428e73002e0b847d0867b03fe0a9412686071ed50216626810d010a1954067821d05c20cf410782c7000e2e7c0ff40cf821a033c07d80fd041e04ac099c333064104ae08680cf003e125407d80fd026608441f2815f0b12083c48e8085028e31340ef812b1d0213dc2d785110a26087c0948cff046605b473e8277078e2cdc16f83630d0505b608680cf003e1254108815f0b12021432a8c4d03be17247418f3f14c617cc37e80e50a4614f44ba412b821a033c099821107ca057c042865502561aa20afc3930c622512095c0cf02660f942c4810d041e247404286bf0d7a093c0af8007006a1234095415f989a021432a8b570b9104ce07d80fd019e021432a810d003e125427c81330b161aa412c81df01f603f4067801f092a13e40428655021a04cc2c586a90d7a39ec6268e750b92170c0af8cff00223cfc1ea83d301ca12c42108e230a06298a0afc921028d04ce07d80fd019e007c24a84f909ea16dc095c0cf189a021432a8aa90b92001c5ab40fb810a19540ef8df509e20b6c16f8671021a313448e821116f20f1a067c0850caa043462681df019e37d427885bd05be0b6c07d40cf83be033c1f38e74819f03f40428655028e007c0ef84cf019e0b6c0958cff0252234c12c813b098619fa095c10d0a96033e00f84cf01fa021406780110256234c09e84c307a904ae0678011021a24e407e80850caa051c07f890f0256039409982c5125a0e1c0758ae9158223e2099c085021a313416f80fa825704340428655003e077c00582cb171a0e1c0b5896916ea388c2928e76819f03f40a381df19fe04e40bf4085819e02140ef812b02be37d473f810d028e152c1078cff066a08d4199812911ba3dfc0b640cf810a077c095815f1bea39fc08681470a9633fc09480cf1d02083c19a8235066623743588e7a819f13240ef812b02be37d400f81471cfe12d424c810d010a152c67f880d0eca204c16683b3075619642698345058902160ef812b02be37d400f81471cfe12d408685c3019e0b34173835d06ce0d9409984c9093220343b28825102633fc2cc8e7b16263a0432c82cb0012001c0728e231ea6351404284210862140c73b4133819e0b340ef812b02be37d400f81471cfe12d408681331d02196435586af0cce0f9c42c8e75102a3342099c0cf059a0c040ef812b02be37d400f81471cfe12d408684d10932234c4068129104a33fc58985991cf5033e18081df0256057c6fa810d019e0bc4099430182be04ac0868139064209642cc8f7f07ce25b2178c10d189a0394161891d06860f1a099c1df1d06007c0a38e7f096a12547118f410a4e20443c5822107723f7409940cf83be04ac0af8df5003e051c73f84b5021a1254067800701ca388c7418f410a4e20443c5822102c63e741dc8f67033204ca110c147000224ec46a892f01fe03ac0ab40cf876a007c0a381df025639fc25a810d092a0b0c06783411d0604cc71183b90a4e23f446a80eb125d057e095810d003e31340ef800101c2088408e8121034213240af82f105860ce474180fb02b60d0471142f1803e051c0ef8e7f096a132424c880d104a038424a82cd05ce19a41ae836906ca0b2c74185c70cb20a6c4a1860f05ab1444136c561098d057e66781df02562e0473d83b30756007c0a38e7f096a043407082210242132424c880d104a047409a8b5105863a0419a834505361ac4589815f1e4e087a110c22106662d42110c12701c2007c0a381df025639fc25a810d189a0884161891d06723a0c1088385078e0d047118f410a4e20443c58f6316623512110c0e1003e051c0ef8e7f096a0b3417380f906ba1db43b282cb10b2203474186590cd2199c24c81590dae3a04345893682bb2e5c3544133828e233c49580eb11ed04ae566810d04b604ac28b8c910d9d04ae258810d025604cc288851918a20f9c7bf815d03e6007c1108179072a08bc7048dff05e23812117c01f09a22b22110c01f1c163b2468c8ee707da0f7a099c12b02660ea400f8495098e15845bb41338266158461d4133803e1254594822b002e07fc08684c70a22146461d83e706463dfc09981f381c20482099c10d02662e5c0bc4133828e007c7058ec91a32133c1a3412b802e3134095825d03fd04ae00b810d189a0b741e3822703f601bc105410d803e0ba418283070266382c086812b1c12381411784c9099a0f9c6ff410d821a09b417f82f5189a07ca099c10d04da0bfc17a8c4d026607ce32a82e10cf6005c59481ff044e31d2099c307003e04cc26484d1099e0f9c764413382660434174801f03e6126440787710216049c0ae41f39f220432099c12b021a0c1c1748147003e04cc68b812902161dc44078f91093104ce0a3801f096a12644078771021604a468c822f1a2504ae086826d045a177c0f98b28821b09b4183830505d2) (ReplayFast.packedGroup 6 0x9f45a685ff18f2319c131821303fa0ac4035849f07ad098e10287b30fd60f84600844918fd04be097826303ba075c0ec80af016218bc160837902ea01d21bccfb507210b062d685b501d20de409781dd03ae02bc13180b10c5e0b042e443bf84ce2b821dcc1d703b2294c0458a30873b1c9c0bf412f802616b42df8473075e04bc1318081187617c4302863684c7004c04085ad077a07741db85bf07820ebc0ed847104fa3e241318c7f191e31ac6008be7070209ac4e680bb1786003c01a4013802601d62d683b70b6a0ebc1dc401380ea075c0ed80e507e20efc0098f750be227247c0865b0caa0af41ce811d00a20e546038bf7181e0fd460483f31819004e04080131e7230021f9c4b512bd0af62d685b5139214ec15e806a87e30ebc044812f00ea323c1ef85ad075e1c3404085bb0b6a005c2f889c90c6a196c32a8605098e0f5a1efc65913910f760ee81d708da02c21dfc1dd03ae0f041d7827d18160144057439d8b5a075c0ec85b50a7605d201dc5ad0b6a14ec01d40758b5a0edc2da83af073a01d402883b9868a150403543a3868a01aa03ac07518010e7603a83c1075e184c13e81dd03ae02bc60040758b5a16fc309808900e90e562dd85ad0cb613dc1f443918b5a16d429d43798a7601aa0fac08103ba076c0fa81ef0066006a1b8c3bd076e0f041d78390803716b42df8613011211d41e083af04fa0ef41db8c7f178631ac226826b003502060ee81d9076e0f041328371002a0de4040439184d631aa00dc1dd03b628444e6801b15c90de602683788703111c2268c0486f316b42da854100750dd61e683cb19650dc61db83c1087e09921b5c3c90796329a1b2c0850f4d000600087ec86ab000454d434780022d7219bc00110c50cae00083dc864300043bc43198002219218ac00107f10c4e00083be861700043e943038002206a180c0010b650bc600088f085ab00043f942b580021eea159c00107fd0a2e0008fcc850b000418c426f80021c8a12cc00115250956000845e84a700041bc41538002054a11fc00107e508f60008736846b00041ce423380023cba117c0011ec108960008b7c844300041d1421f80020a12050c00101410876000872e83e700043a141e180022c0a0efc0010e510616000872482ff0004396417980023da20b6c0010ebd057e0008f5082b700043fa415180023cb20a3c0010b8904fe000883080070004001412780021efa086c0010cc9041622783e080d3000403440fb980200045f38069178503567c08a7a819f02bc233827c814f07740ed8034807701ac2dd85ad03ae0edc2df83af00750216000873480770d14072839a803f16b40ee81d70b7e02bc058827908e100060f081df010a39cc000801f05b2029a00fc03b00020ad40f081df010a39cc32c8eaf0caa007c24a8acd187603542b084c7198a057c129403b83c2077c0428e73003e00ec75780cf096203ec75184cd0f2230ec4e4842f04a903ee0f081df010a39cc00b803b0002007c24a8c4d01f633140f9878707ce0f94070828a81f707840ef80851ce6005c07d82e10cf607fc3038c3a819f02140f08184807700ec0428001060607840ef826f1ce500ee0428001061228e418182e903c2077c7398147003e0b3417082dd05660ac47568c6b096a00ec751810d1a0a04e4067881302521d9c3b288c30ee220340828159034214740a88e3302ee05f4026855e821b07840ef80851ce6005c00083e704720fc401c403b803e051c04281e103be39cc1708ead096a0b3451c875d101a1d94566881317c600ec68240cf810a28e40a381e11a0a04e409f400183c202140a3801f019e1abc0bc8ea300023ab425a815b059a05b442c876d102a03e424c875d024e1324086415b819e07840ef80851ce605fc0ad41f98cb20b1a0adc1f90cb2056a0fcc01f028e02140f080011d5a12d40bc8ea3019e3abc3658b1f099a145c4b0415b800202140f081791d46077c739801f092a0b1c0c180e5147238cc2678eb101aa2b3429383b912d1000604281e102f23a8c06781df1ce6007c62680010caa0b8419e82c703060ce4004800701ca28e47d081ff1c66133c19a8c63070e0e14758852702b63dc40d18441016e36320bcc1e103be02147398f9102f20f9a0f9c1e103be0214739801f092a3314566826d187505e606786af03c2077c0428e73003e132424c8811101a1e2c412816d02f2195432c8b1f02ff0cd45944179819e07840ef80851ce6007c24a82c70306039451c82591c6603545668eb1098a149c537822082db07840ef80851ce60b3417086671d59033e0b680cf0cb20354355416d819e19640f081df010a39cc17082c701ca0cf433d836302d71aa40b0c389068904ae32a8bce819f07840ef80851ce6051c00b80cf07560ecc16c8b29047a0ccc682812b0252058451c412b810a078475781df1ce6033c16c8b29066608fc754812b075607e410f416181c20474161800b02d60d12095c085003e04ac0f081df010a39cc00b814712d624b446986b101de03ac756896111f20cf426281610af9033e0f081df010a39cc7578147003e033c16682e105ba3ab425a816d1d463f844068765104a03e458981271d5203542ee85e302f20ab41208c6b1a0a0e544098123147105b604281e103be39cc06782e101f70f9c06ac1e103be0214739801f092a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3561dc86b6812b0edc1d783a301d219641db83af012a0c1c31640958c060ebc2d685b50a82177c0ec81dd05ae0edc1e0834504fa088c1748c670c2a035404a85590955035600083af01aa139c20a83e28c2b0e740eb81d903b618541e488ab11d6040447d84e7179204a460f4615875e0edc1a281e7059a3ddc0bc876b1786306c57b839c8c0707740ed8a8889570f2425545ff885e17cc30445df8bea3e022edc3f11909174e5d481068817102c2e6c5ef1941171607281748b87165c2cd805f0b67018c4c2459b83ba07640ed859713de01844c0457d899e049a296c57d0a59165e0ec81db13ea07740ed8a0b00ba262a2bec1dd03ae07642be8a2f00ba26ca2bec1dd03ae07640318061132d0af61a282bc8af3014c66c455980a607740eb80ae8a7b13441bc452d83ba075c0ec8a991446017c4d7450983ba07644ec8b0d00ba29da281c1d903b627bc02f8a0a872b000432c8394898b068c7ec817e89572f9c6008a2b191d0af603585ad03ae07642da853f0a76039415e44718bde1eba15bc441056d11be267837888bf056425883d087e3039c1f8406780ce1d4c0bf43f183ae07641f843f983ae07641fc441381ce14e401d43ff83ba07640ed898701da26721fcc05102e50fc629c805502e901fe009807e873b0004617439181ca3e921a5c3cb0086021219bcf4f15fd033e0208084817b1d240c240a7808a149c1bc408f842a07aa041c3c907e2080a010c5ed0dd900060418c7f011e008402585bf0b5a00042dd81d701c20e6c0ed811f099200f405380bd18f208d460040a7988a029c642408f811e2f9a053c52506f1023e1a5808f1f860d2c0478005014d00ee0eb81d90075023e0eb81db0106038408e82e900b23dd404783bd076e0f041d78c7f18d62f0c62d83cb042a0cda04acc49183e06045f5408f8106004c00b81ff01c2000403581d703b63dba041c021000201ac1d783b700aa0d12010c00100d60ebc1db81d703b203840ba8344800307740eb83c1075e0d2c04180cf18020e7407083f90722020c05e865b0a720ebc1db834505960ba463c8f7700020f240ee81d703b602140fa81270f663c941028095011e2f0c010898280030fe41ce8083017a038432d8539075e0edc1a282cb05d231e4053800d17ce0f240ee81db142e00021fcc34b18cd0e460eb80e103b60e421f9c76503090fc604287b2873b076c0eb80e107220e721dfc37918110e766428f77070314741bcc3cd0739022e4d489c500c6276a040c1dd03ae0764040873d01162c1402e8a508117022c0478ac6810703840eb81db01060dd408f84c91eee14741ce8c84810731fc05e801301c20d2c7bb851d03ae16fc1e083af03b631e41c0850904f63004041839106f1020e0ee81d9084202040418be687030ebc1de83b706960f0463580bd18f203840eb81db023e0474264849f05d20e040ee81d7015e0efc05843b99e6204fa1cec2c10939033e02980cf016107d61e481f48723132408f4381800a0f521bcc449109e3d0c2034371885e0f4a04cc0990eae080a1b5c215090d0cde44881de8583000c40b42bd80aa05ca0fac0030b3507c635486230bb904be27383e6810307740eb8081025e07c403189af012a26f20f8c1dd03ae07644cd8095132d04be0eb81d900c2023402f8a22810300cc02f83b8806707740ec89c300c6269a009c0130066020432c8307041e07bc269807480670204019812f00ea005c7d3412f806603ee2d681d703b216d403a853b01ca00ee0288174806702040098c3104a216ec2d685bf0b6a0d2c097803306ea13dc1f48475072201ac01d82bd139217c41088655019218ac304842101f500ce00983c1075e196c0198895041900ce32d80e903ea004c0408c31077a0edc1e083af03e2002c019824b095a13242588c1d1ef231fc1e58337178504be009834b1ef204bc1608bfb186a30cc61b8449187a049a160c08100260d2c09785bb0b5a13ec2df847318620764160836b06e22f2c5db8bcd177211244c88a7d01da1e421b8c36b1ef20dc46108bf70892049a1b8c36b02522644600436b899e135466342c1979230146588c1f195604a42688990825f31e409781f509aa326a15bc39d081907d6009834b185d04be009834b185e02042dd8013069616b427d828304963de41b585bf08e61474258865b186217242f4812f13221e840b8cbcb02523082097cbb7066e2fda019c08103de05c40f3401b89aa049a009c12f000a076c0ee8035025e006c0198013000a02042d685b503fa14ec03582b71391004e040812f0fe2004c2d683bd0b7e0f04126807500a217c42398a7280af1ac451f4033825e004c019800903ea015c63341f5807a07d4019426384c6329c1c08cae84c711242278cb883eb0f041d7827d0b5a16fc23881d703b631fc6478c79185e11241b88a111542061e080812680af075c0ed811d023e0ba42648c8f030e31e2019c1dd03ae16b42df847107820ebc13e8f968037196c040812f0012001400985ad03ba075c2df83c1075e076c4e4847104fa02d402b82c703de00cc600801b191d05c60b8807480af07740eb85ad0b7e004c097865b139211c41e083af04fa02d40048263095e0b0402b8171180207d416442c1825e16b42da8b7e83eb07d4647426389920ba47da812f000a004c04085ad03ba16fc1e083af08e2) (ReplayFast.packedGroup 6 0x51a2dac51907a916ce2c1848901d516b62c481da870700441f38b391ed60f9428885610b120e5c07540fb870607fc0fe832701f5167e2f48f808b3717a42e4459783160f9224cc2c109310996292815900920f3416040d9872e0f9205ac007013b0f9413283e680e308340088b391ed602d401b84910016027403880d88b0f071c28c8521174515fe21f8f6a8ad3001c1b8451f8a7210c4214842d00aa12ec075817d0b1a1644415417d82fa05d41b08568814b029428f457b802a0dc22b1c6b1110204fa2a9c5ef0a5208722a8c42f0af104061f283e7091204022a7cf5903fd14b661c81248a1f1d44014450982ea072c0bd45038bde3bca27ec4470e8e0b52262c667096f20940ad44a5890a385c2748efe890b139c2758e0e88bb0f3402081788753092c0eb8b1a85430ea41da828081b30a8406c441f8ca62e1a20ac4bd1635104e3048fbd0c19102e02480411aa9101e02480411a690ffe02485290bde08921adc00507ad0cd62ee85e1066a2c7c1f34001800204aa123c35b048d0abe1578b62870f1b1407541cb870e072a1fcc7e50365022e248808a87e30d741c280c287bb0c141e3c655022217221e0c55301f50efe291821c8717005c0eec20d041e2ca40fd838b03b90ef63228c4e876f12ec07543af886230ea1cfc3c907722f6a1cec2ef09aa042a1cac48d17250e06020877a8133113c135809886eb06f408e43578c4e122c07584df18210d3e21081f286531164075431f879608f218bc56307ad0b5e1978138857b06042624167902604a40b342b78b0e163412542918bd616e2132c58904c70f4c24481da81e30f4c21c80f084bb148c112423f84063db41f0400180021e1a0eec001106d076e0008aa883b300045c441d780022ac20e6c001083d070e0008aae8373000455541b1800220ea0d7c00108b9062e00087f6830f00047e5417180020e7a08fc00104b904460008f3e8203000465f40fb8002318a037c00100dd03c60008ac281d700042e040c380020f1a05fc047000502f621783d0816b166427e811117350256184882e811b014c7d4408b80f23f3a040c01703f630ec30285e080ff014c1be407580a2070c613403b8a4a087200fc11f06520502009c5ed0449000603a81d903ba01fc03a801300aa31fc2e680750026014460080950796000c400800108421024220844d0892323c63c85f1072a1722009c0010026007c04a83c90006200421080bd0a3a102c63f401380ea0fc4642801f073a133c00940338792105200fc07503ae076401d851d0b89004e04a83810179000600f8c0117ce030c00f8075000216ec2d683b70782004c1f880b509ea14740198c3b04c900ce01d8095073a14b4045808d030e03c2009c39d000216ec2d681dd039a07642df83c1075e004c239852d006602040d881af04c6023413d861301d603fc04584fb0d0a03ec4e08999137e11ec2aa86a10d4a271c05f87190a1e223c2bd40fb8d0a022c296839d01d603fc0ee81cd03b203ec4d289d106ae082435086a5137227744ef831f05221c647c740fb83ba07640318307133d022e1ce852d01d604040ee81d90115030e5f381db03ba2a245e183d90076147405a801301860e7405d80eb0252306a075c1dd03b6165c2d9859a8187007c60040b580ea015405e401f80ea01440eb81d90b8a030c28e81dd03ae03ac22080b504ce2f9c00981dd03b614b42e1839d00760f2404a80850f6601d402883d9003e03fc7928c6681d7004c0ee81db17ce14b407585c281e3165c030850281d700ec1ce8095030d00ce0ec85090066018402f8a4681870e7403a8051017a147401d8f890882104c06184cf1909030e01d8095024d02f603a81d703b2171204acf7700ea075c0ec803d0b8901fe16b801500fd00ee01d8ba918f100ee63c803b03b2077416b83171f1a0de42ed807480d702f4011403b807631e463f8f790796000c4008ca10bde2b6c206403b80ea01ac073839d03ba075c0ed805100763ddc04a8c7915120f740b880b119a60f2c15b409598f201ac1f3807500a2039c01d83f907ba0304044800109ce0d3c25280131ee63d14061809517cd030e566849500ea050c1de81dd03ae07641db81db131e26544c489831302154428280f107fe06e4173879b0cba206425b409580ea050c0eb81cd03b602540c5805d1402283c5068a090e2a15fc0dc8505090a030a04ac0750286075c0e681d903b627fc4f689f913e6166c38a857f037214142428af50e7217242a785fb13f901ae07d806b0b5a16d429d80eb012a3de41df409583ba076c4c981d7140e16b42df808d14320f7c23a406b8b5a076c0ee80010b7601ac27a8a89073a05c41f285ad0b7616d429d807501ca16fc0eb839b1eea0dd40bf872703b205d40028441080e10341ea89f1096208fa035c5ad0b6a14ec0ed8a1b073a075c56780ff1692076454181dd13c601ac03a85bb0b5a16fc04a40eb80d601d41ce80010b7616b40ee81d703b216fc0ed84f713c6286c5678a8301fe2d2404ac2bb05620e6c59f801301d62c3c02e8bde80eb01d404a8c9b057a31e41ce8c4509aa167c09384410ab1167e0ec81dd1ef915662178b43095700141e9441580061c121d1c01116950af615e85ad000216ec04a859e857b0edc1d78fb5068a01d4035841507c909f62238126812b0edc1d780950579)) (q (ReplayFast.packedGroup 6 0x9464184e9185a310c26481d303a2073c0688079020e1dcc3c581550672088a03cc03d006e31dc0128c8309d213846218041008a01245f28bff18fa118434c4067806e31dc0128c8309d2019c616406d806e31dc0128c8309d230b400c84e109ae13240e981d103aa073c08387730ede1c1c3a48023042601b403c807d17fe062c230845b18fa010c0248be51886039c298819502760e6c051898080fb00dc63b81d5039e011c04d8c7d04ce109c1068c8d04d6319203cc03707ca31da036c03715b631da035c0d1004a320c60c879d059a132a033c4c903a6073c1f8404f87f229c41b0819e806f0f240128c8303a6074401b84b1183203d43b58179007a2cc45f280410086310c63e853906e500de01b80bd18f900de1e883c9084200dc6158be4806f07440ea804300cd00960e98037185a00940e781070ede1d943a487730ea607440ea804f0022005c00a8c19178231645f2879d00d6008c0f2884b00d9013e0e98037185a00940e7804f18ee041c3b8880f00ef2c5c6684037806e004403b4037806e31940e981d5178201dc00b8c1918b20854374802319261d343a786550ed61ecc3ce8205059a112a03bc0e103a2073c1ea84b100ee06cc7a2800b18862f9401e805308b901de5ff8077008e0dc463e4077809e31dc01b8c65004a0dfc5c540658bde097201bcc19004a01943b2880d0ad600dc5668c5880cb00dc62c8f9114c900de5a8821303a61ba4649803181c20f72012c04f18ee133c2668c2d193200943798213183200c412f8c58806300940278c77099a32642678c2d0de60c3c264822b00c9009660c81d3009e31dc63280311782009462c821503aa008c3a6876b099a32642678c2d02fe1e72018c04f18ee133464c84cf185a0f340e981d1002230640bf826301e50096632804f18ee133c61684c903a607440ea8017159a30ec2588025183201dc1918037165201e41ed89a3006227ca03cc0d1064615840e981d103aa073c03c8981132e269c0878489037101e6068832303a6074401880790922048c4fb80a30cdd00de128842103a607440ea82cd03de03dc01b876900f21d4c0368be480ef1324068804f18ee133c6168c190962005c0e981d10f3221bc10982cd01ee1d9c3b280a50eaa20341ed807718863d0464f407783aa073c06f87cb00162ffc01e8096804b2b3461d8561002e013c63b84cf185a13240e981d517820ca403e879910de0b347eb812301160d9c60c81091f3e0094551843900ee07041ed87cb08e62632045c1d303a207544c089f309220aac1ed80db014627da03ecbc1159a30ec2b08017009e31dc2678c2d09920f340e981d103aa073c045807d1302265c4d183db134e0e5c2c8851901d501f61288421151a01f43e58be500d22ffa194c04f18ee133464c84cf16bd098e3b58179022f00f479e40a58022013c63b83cd0ece1dac7988f29139602945f2811702f1097e0e981d102fe07ac7d180f282ff0b3409a4117807a010400580df188502960278c770406099c2208f4b17fe11241d78c7c804b074c0ea879d004a1d2c3b3406581c21964090851b0d55013e0278c2d03a607540e780651782045c1f383e50992110408387730ede1c1c3a480230426083c1068a8f04ce029404d8983015a2ffa08bcc65009e30b40328bc103a607540e78117159a316410a80230e9a1dd42e94117809e30b45d4806a822b11a4194406b8962074c0e7806a80cb019460c406b947a041a032c04f185a074c0e881cf167212c407a87670ee2174a027c0e107ce0e0c2648c1900ca310c08b8c7d04c6013a032c115023630645e081bd17fe0194035816517820f340e981d50b76077c5f2874b10ae008c10a8c58822b3064277811504be224c5f2832f18fa010c2dd8bff0366005c0bf8c58865f3efc131c065052a2ffa12fc1cf03a607444f684951886327c293825f140d045e02485cc822b0fcc1f38117022a098c55d83ab07660cbc1a282c284c713bc1f2801104c5013e5e0800b007a171426485cd18fa2d2c5ff85bb009e2f922ddcbc1079a073c56d85ba8b9b07440e7852513f621522e2c00b007a0f340e881cf0b8a2f942e68bff1696117663e852502ae1e3422e45cd839e2bac2dd45c5807a07440ea81cf0096013c5ff8c7d0a4a055c3c4875515d6025a035c3cd03a60754632800b041e00f4109806a80cb005c00a8c5917ca00fc03243f38b8a316400b80010016324c01e83cd03a6074460c84b507e603d22e2c89317ca05fc01f80430b872ffc14a8c7c82ff30644498be500cb0f340e981d103aa077c0bf81850e961d4c3b280650f3a29940f284b100462ce45e045c18bde112412e40a5891a02922dfc2cd1eb50fc60ef8771020d0d7e2c08540862303a400042b98ec21df43e5423b847607ea14fc311044e030a126c3ad05fe09320fbc29f03ee0e4c12d827301860d7c1f8886e853f16fc1c98ad304b61c3c4a2870b0b4e0c1c36d8c910d9e0b84592812a84131f9c1f041f78726096c15c8ad30b7e07dc16e80c3053e1e620fbc2c5059208240fb42b98726096c13980c305ba17041c9825b04e6030c16e85c304120b0c08f82b88b87096c13980c305ba2ca215ec03f057917065df82c48b7f0e4c12d811e869f0b6403741f7800e07da11bc449008e0d3c1eb4071846e01c22ddc03f01761d6c0ef45b98bd6) (ReplayFast.packedGroup 6 0x200c405881d08a214ac0448143029221f445744df87920f2c14c8589166203ac6b1848d00be225a1f7c8cb093e235c25e84b1053203d445587670ee20fbc466858907a62cc407584dd80f60dbc245861087df15241e583cd079213242b8847b0846200c402880b103a1f6c228852b0d6612940d181068217237c26d8325093e235c25883cb07923bf46528ca9079a13241e7843703b616b4464856d09c6162c35284e5119a142c47386b11c1e11f434483ef0216179c3b788210eca153407a432587960f2477e88d10cbe198c47188bd17e60da41eb8883000e0b9c32d8b1b064a0ec416544db8ca6130433c83d107920f2c14c843f086e358c1b7831b115603dc0c0880685330f2c1e683c90b6e13fc28985110a2a0f545988acd07a2004421784dd1ac634746ed8ef709b613647078eff0252234446484df0ca619e4300860706de236c45b88ab053201744598b93112d137e46f83cb07920f3477b8efd0d62197c3318ef911c622f430083690bca0cb417344dd8a220f4421783d50022001c0028b310a2a169c2d783cb079a135c26f8ddf1a3e384409484dd0a7606841e583cd11ae05f472b8199029222aa26ec5130a2a0f3428883d507a210bc1e584d71bbe137c70880111a3e04a446f84dd1e1222bc785829b11ce1bf43448f0711821f7463646a59e12138477f46a3962e0882350c4d105a612d453a8b648d3f137c075469d886e0f4a34cca270e662d92349c49d0e66289a343c6a3071d18a632c82cb058e058431486a88d070b2c1ae82c68a6b1eb45258664893314d424c467b85de2fbc3d886948ccb08642eb46618476030a327c2270452030a325c0e1060a044204cc03f01760262321c65502222dac17a82ff018607b416483630d01190628c812084db0f5413683d283f7003c0fd4639899a213a31bc0451a5d02c62c480b08c6b2bec354463193ae07aa317c4b5037118b616682e90995189e2f7816c8c4711fc52b8b148c3b3c94220861c8c3f1b0c17344ad879612b230ec2670ec112fe27084bf01d5186610b82ef0e61185e2f78d548c2b05f41e84605899a03c440a8f548abf2c6c07381e70abe05ea301c4cd096a0d822edc4490f51174e266870486cb0d945a9407980f20b1a2e8c5150635173602880b6865b0c9c19684ca8b8b17c458c45c3889e0dda2dfc44706ed16ee23280ea85830f3416087bc8273156c09c45b3886215e2231c46301d5161e1f384c90b0d164e2f7823c8b0f12d41698b650ad6203410987650e06207a2b5caff15c62d922adc33312b1146e1e5851a817f02fc181451f85421bfa28dc39905a9143e1e68ec08a031bbc3de44f5896a088218fc049063d13be1e5808505a9134e29287bc896f05e43b58812895b011c04244998a5e03aa247c67b0d02145c623407980f20b2a0dbc3ed0432209c0db438d8012048208cc38d0231120e16480fb03f111fe10d81ea861f0f24187429f864e0a7a234c65b0b0d0d5e2c78356877f17bc1df40758b5201d2230c30715f1117607e8b32889717c455b441f8792057a206c659128109361d5824c87f3039c28f43f38982107a1f8c58316210f76007879287b7196426943b98ab616ca1d8c55d0191025607080948737164c516431587920c521cbc6bd0ca219e41b4887287131aac2c586a8870f0fb410c850f16290d9e070830502410d861e68498839f073c0e1432f8a2603aa124c24f04920c9c10842998906174414c86eb07dd0cae28883d48653162c419406f870a01ba154c2a90c9d0c8e1c3864e8637156c2c080ea86030f34180430f889e17ac1dc83e0861b2db407842fd814614dc07540c181d20c2404a84eb01820ab2087c501060e043a156c65b0d590a3618682fd018507b616d82df0185022e0458a6913d207b201dc0490075090617485be828b135409483ed174e0512040c24101010826104879684c70f24195425f879208f212ec0051729091610a82171a2507be1358d7883cb039400041d5802e06c2071c0e30cb60c140e9c10f058d07462898a6c839f16a42db84f483730b4c589821708fe216a0cac043063d05fe21480ea82cf145c18d8c47058d055635e8ad90bc60ab4122413b879a056a06ac3cd01a9048e265810f80f2088a07bc4c1157d03c61e4814681b7114c1f240d194263452052c6ab0d520e244a2407986ba165448e8078814712bc256809b89c212f40754097896e2c4a045c4b505a62a5a035c52900d6103203ccccf018501b62608acc80d70954400406788ae106a01bcfd709950096012803707ce31da012c1d303aa019c5e0806b004a1dbc3a48022804b00dc63b8025190613a461684c903a6073c083406b80ce2f04035803718ee009464184e9185a13240e981d5042601b462c821504363194644820f0bc2022c1748a8f051a306444b81e080db084c0338bc1006e31dc0128c8309c2005c1c58c65043232242f08c3b091e076a033c01100d60094641807901ce3efc63e83cb00cd01ae0128c83006e31dc2748c2d0992074c0e781070ede1d94036806b1781022e0128c83006e31dc270801501e101e601b8c77188601e402280490b8501e601b8c7700f22f040e98c43004a320c2748c2d0992073c08387730f1607440ab81550a3a0ce40458b1b03ce12c416681671831022e0128c8305d2088a03ec4c10ca60ec203cc03718ee))) (q (q (ReplayFast.packedGroup 6 0x19441f3828d154a2c2c276823102ba061c1cb432380220a8e26686a282ff05fc801428d87ca0f9c2c4820d0bc2178c151862b09160c8c0c3814a82bb0a340ae80c288f71964183807888f319545aa82c7091e0ce437386e0871307b45aa4387826e09b2193c01d042a05b421e867d05d211fc16681f883b7133c1c340d9800e0f9c06c84ed03b5055632886bd033605542f183ab064e0e2435481f10e1d11a60b586bd0c3d118e5f48bda88b313341f68be91629114600e845088af12d41698aff0ad61cc43d2868b0a0d114e26882ef144e3dec5f74451887a05b4174867d0e423d6a11fc44f04d608fa21cc439101d10f600e879e811f007410a813f02b63ca47a782050482023a156c24b05060ab42c28c3e810f092c14180870d190e1e094838688733ca47c58204873b1abc1b1c01d09890b26094839c851f0a3c54384b907720fa214fc4e709c2135c260813300c603aa0e9c65b03a503ee26580fb03cd093617086550256123c1268305053e0d8c1644433966a111c31043bd94da0ef435786fa886300742c9442d888214d2215caef06f1108e28c8034818f031c2118f0d08923c12211c44f089a3be2197c581065d105e00e8712827b16dc09e44158b1e1c22207c5890d3e11ca1f9cb8301e10fbe6c384491c7d0f8e1f68f870f590f3e2c78686847b007411e4087856e30fa00ec01d010d0d3e2ce834e81df17cc307401d803a03ba1e6c24f075609fa02ec45508c5007602e801d150e0a0c1258299076e0f2e2458558873717cc2ff8373073618321e4c4c107a10ede2f98ab483af115c2dd40ef83ae03ba1cdc36d02610dbe7d8855881af035c246855886af16942d384c6867714bc20a40ed897a1264075841d01da002425743298bea106c20e84550931021e0eb8086848f12ec1e840dd839a0f9a00fc01f0249017602e80dd09120ca41e784bb0b5a091a194c01d05060172192c561076d091e1dc824a80bb091c02e40dd848e0f2c1e4801d07c63afa039c24b050614dc1db402d85561244039802d01b90a6e11186831f090a6625d8498848f007412383e9003a03bc21482990932092a14cc4bb05050a3e26086530951091e0eb83cd07920074207824b1d81075e00e83e682fb10c402a80e702f907361f284e109ae0184229809b07a107262fd85c8835f00545b041338ca60cc42b3855d07e5034e26b84e909c2066407580d302662a220ccc4bd087905fe4338777144d059e00a809c825b16c42db84c700c5042e00a843907a5021e1e483cb1d7d01ee2608c2a80c7021c1f24061885a05fa01bc055006e17cc02a81af083500de2f9843308560c6c0e6401d806e0a6400e8437087603ac2c483e480bb0f2c1e68ecc803b00741f28036803b00dc084858907a2042c2d8801d093e14ea00ec03707a62cc41e8810b091601ec24684790b623dac08483cb079a007402e889f113215542118809111201846b28d3519be13a42508fc11a7604a444b40618532018c096889b098e17f425085c880bb007401b83d316620f44085848b00f6116c7b581090796072425085c90bfa3554030805d00be247a030c8f500c223b200ec589006e0f4c59883d10216122c03d848d08b6116423c85b11ed604241e586090b8e059c0e484e909ce06647e0870911e6241c47f8903003a22aa0e4c3cb079a359468f80bb1b4506661e584e909ce3f043848d5500be255c4a8894912aa232c00ec6d1003a348a0b3c03705320f2c44f88a1113222942a4842310122224123833b0cba1b4436b84c7114e22742738328825b19740318247113622942fe866a821700dc1e8858902120a641e583cd01d612f47664109817a036c0e1808106e500de01b80ef8792143a076c5810b12105a033c05300cd00de01b842f0be60f4424f81d7010300141b8403785320204076843701fe2cf401b83d081db020414c80ed094612f407584e508d103b61e880810ba22c6a040c3c90796376c040810b07920f2c096865309823c040b3843701fe0fcc68e84a702521294707848501da2d1c14d811c81db0f241e5843707ae00542d880ed0dfa272477d40ed92ce03bc07689350212241a0b3c4c10532059a096c081053204b40a4816781d6052e21d83d0829310dc1e8412d87960f24040810b053212f424f80eb08f210dc07f8d1d025204b42528e0f090a05243268b2082930f2c1e48efd194a32a414c8ef90d621b1c4b989530a92108c404880510a21f6c2b985750ae225fc489895d18960d5c1cd892712ee184c14740ff886e3daa040c10b07920f2c14c83cd0992169427185810b16163435284e51c1e2c6c25184c109423bf46ed81291a3a020407f82ef122e3acc344807102ce244a040c3c9079600446ed84b101023be40b386b113ce24fc42e88250cce0b341698f9901f63a12040c3c9079600446ed807101023acc74282d315ba1cc2085c3c90796376c14c810b029210ec21b80eb0636138c32d8b1b01d2059c2e484c10bee2c820a4c3d111960a6425e8149119a162426f83d3166203ac26e88aa80f701ec1b78610829311ec1e583cd0792128c25e849f0942235c2a485710846200c405881d08a214ac0448143029222ac59881988293050c0a4814b115e0724462410b87960f246528ca9079a237c26d8efd064a12f424f88d70216232c2a483ef09be23342b8847b0846) (ReplayFast.packedGroup 6 0x1a42069ce49013e009c72080e301d2034a0b0cb8501e1036626a81e081a738fc2508161047a3d14522409f9c9238fc04f80d30942392c723852302a636da069c09f1c7e009c32a85c90c96128472582ed1bcd027e0138e410cb603a41f389c901b100d607481d307ce12e4008884d0a420f9401a80390556027c06981a886b33d740af427184e22da21a2c047065b10ac11242f98bde0be2193c345028d0be603281470882205425283e885db148c18042e78a4608ca156c6bd05cd06762348b3482d7011c11e41619c7a379c07883ef0fd60dda064c0c9058504ce5cc8fb3097203a41f384bf0c8503660e984c905d2391418c8e4a810f111c0324027804e38ca014c03d0479009e1568087026638fc01480270cb20e7471184390cb204d404a832d06ba0582013c029004e04cc15680d91c7e3e042f484390022196409a809506123cf416f803d02d619d41eb8421077e392a081c2f91bcd03667c085e9092a389459d841f1eba127426484cf1bca04d404a840d05be0582014c383004f04cc32c82ad010e38fc0148e231c86009c1ce815b1e9e142c0af8f5d02b63d3c10b8327090a038424b85070d220acc0818db90dd23942013c2171f0217a40138cf508a20acc0708cea804f3e042f480d9004e0fb40c684c71ca903667c085e9064d00a632c8e3f1c46390c1ce802902b63d3c176850a805319641ce80d9094d009e32e82170d0a04fc0a3823d0e96209c25680430052009c2eb85d906b23d7c0ce44998cfa05b2181caff0cfa0c0a234cf31027d0ab671184ed1c82021c09986591c7e0e741568e42888b09ac20b42ad842e0ab4174843c855b03a432c82ad0d06136431442ed81b20c9a0f8c04306d5021e04381331c7e3e042f481f1088a057c7ae82ed08d2125c29186910932133c72881531b7112666f781531b61125e72a8dc31be61d7473742ed9f0217a432c80b507060bb414f8cfc888b125459d8e2d1f0217a427341f19c7e04cc0438f810d7a071c23481f11f0217a421cce3d0e36379a17cce4b1c7a295472241f18cb238fc7188e251bca111426781f10d220ba421c41c787060552043c1331c46390432c8087092e0ba417c8e3f073a03a40e3829f087a33cc109881e88d3196409a809506120d74234449781d2132c111868308d1121e02385c0888b19647188e2b014a29546f244439eba05e21f8c37f0f29029604a830901490fae04287b2803b00743134097803a025a1b2c01d06c90f0e00e8486874f007425b40bf803a02fa1cfc01d0b710e6600e85628523007414842bd803a0af2067c01d019d0d5600e8354864300741904319803a0c62178c01d05e10d4600e872a85170074145421f803a087a050c01d01410d1600e839883c300740f041df803a077a0c2c01d030905e600e817882db00740b6415f803a057a0adc01d02b5054600e8150828f00740a3413f803a04fa001c01d000501a600e8068865b04d418486350819021e275808685db007424c41339c66007471f81331ce217bc71782ed1cda0cb4734821709bd0cb671f85ef068a398c196801d0a4617bc10a8501110a05b40af84850cfa21ec17481eb059a0b0c19c810d0dc50d1600e8dc105a60d1467d8b39096205b41b1867d0d5e3e2c0f5434581d2196c14f42ed9c7e39c42748e6305da0cb667d8b3909620f0a176c6550bde0bb4729829f05662232176c6550bde02d414f42eb877e2c9c18941338266388c71f832d09520bac17685ef0a460d142878cf8868b131c59c42ed9c7e33f47378e55167213342588dc307e2180c200879085d700742548215068a17bc313815f090a1c4c33e8f5d05d60bb45a981eb06a20a241cf82d30d221334728439f8a4617bc6df8c15182636e41d387a9099a0e7c2218445092e0fac259882889530e0c2548cf919fa17bc291850f82a63392254c01d068a12662f7815f1eba12a21a2c2151cde115c6e1432d803a04cc7118e3f0caa0e74196815f1eba0d141f883130d2212c42668b3919e90fc667e83231ca90d1600e813f1e52085414f8bef000e0a8c416432d803a19541ce8383016a057c14f8f5d095233f2099c01d1c460cb40998e3f068a399472f8e610c4e085c1f84345803a38fc32d839d027e3ca424c80e90cb60ba426583450445142e67b8cf90dea3392283cded1bde1bd46d8439d939221da099ce23065a19542e485e90266397c10b843d05de1dfc228413381d204ca196ce3f073a13b41968e4089ff005458b432d8cb6172427f8cf300223dac7d585f70bc2177419686ca89ff03a432d85ef053d13b62748e4087e319f457f8dba80fb130403e83e507e20f421cec01d1cca196c07485c91b8617a42748e6f05a605b414f867d19fa2bfc59c821309620e742f144e981d2196c26080f7156616042a08b2307a1139e0a98db486bf13341bc413389822acc07b813306bd137e0b6867d15fe37021b5c01d06d50a7e00e816d0cfa08543188484851f0a7c14744dd899a136e51280f0898f12c418944c586a6330480344a9894a0f9a253c21708a1129626486908947010c12c4085803a02121a2c683068a0eac17344a18bde392a24cc8431c851236177843c8913085c21e4485842a10f21e7d007079e0d4a090c11d197a048223fc11f17ea21ba1cbc3ed073d04060808c3a851b096c08f8b06815302a440642318d7a)) (q (ReplayFast.packedGroup 6 0x39ec73e8e751ce606bc05c81db030a0e8c184c52b0ce1076e0ed80531c463a0c67f852707da1bc43388f4516863514220804104c5076e6c5853519fd06be73980b91cf639f40d78e74836f309439f41af830a03941d1805519fe2d0c1b98dc5088214740ed87fb1ee237d474084c906121f2a0c2cd8b089e09ac1f181a719fd02e673b80b91cf239d402a85390496132458d83f9083211041f940f18a722c6c125851100aa12f41fc84ae817339dc73a8e791ce639f473d80b901e2360c227826b07c633c40088a95109903c607481af0a6d02e6074805307463d140788e991c5634046a483ed043201044ea81850106110405c849681e339ec074805300160e8c7a2856301e233c46f283ed04321582078c4eb018203c466d81b71a9513ae6768d37008213aa2b1c56319e236d409f874b0f85158e3c1823c8ac32e4409f45379a8a03c606780f0836f06dc09f4535889e09ac1f144eb84320fb41bf89d50106210430d8664895f075c20c40c181d2196c27580c1095d131e0218d328973088426381f2894f17bc68d43778a460dda222c049068d0e760218cdc8737001404e431b93e208f218ccf4f02750bf60218064814717bc2f68f18813717bc1d0403581d200d432d83e70972116c051809b06360f42152ced50086357a148c0431a990a3e43f817884ab0bbc0bf424986323b5a11cc6171ac1081e521841507d107ee1cd8ece839b095473b41338a063b4a097c23903f50376020823c806b037401a407d807e353201ac561006a2e741248e00806b09242b1868500fa00d400b8b950cb60e740e6407d806a03a400b865b01f60b7415282491392005c5ca83d5096203ec16689eb02da1cec09782ef00f904be75c80971d6d048e01f823c80fb081c768403581ba158406e853701ba00d4124812f0246196c03e865b1e2a3c3c10b854513923c42091c12f0cb601f432d89c9049200d45ce81231c2a384c4d0844482473b441488ed6806b037412480350ac501f60e6807d073900d62538685026612e432d8249092a0f6401a82fd0a6a048c0134035851e00d218cc3191da1158e0978ed4875314e402a83a88ac309246c8455d807a02122aac4271dad151613585eb082d15062f58d9c8a6f092473b44a784923a92148c2ef05210f362f5828b851605b21c5c0451b210c0e48e83cd041d0a9603c838b05fe193a0bbc2cb18da05da124c101025e0a946c582a51b3614dc15287f90a822e74181856f049203a42538d7a86072e741248d7b1afa35fc10b83031ae5150629b82a50ff215bc12482ef0c6610f229bc7f9039901f632d807c8a630a7c67044e18bda17bc77744838bde3bd2152c65b05490e7619a85c90c4a0f9203ec48300f90a962cd816a84ab17bc74141cd839a0f9a00ec25500390926152828f0ff20e7415283f7020200d65ce803507ce196c074807905fe13841f2847519163cd424582488a3f0ed428f44d78086011c698448387ce135c17ecb9905f9087e133821e873717bc77442f18bde3ac2091c3e70246132417482f0849b08b412640ed897603b20e6c1cd0a610a762d2829c814b1964052434f885e0e6a118c659090507662d281d8838f08c40e341e7869e079a214c42907a1035e2bd80d6813712ec04d417d8a7205f224fc049148903be21780ee839f127c0e7408b896a022a17ec0e705f914c60978536854b0a941cecd8d073a3ac2152c3f7025e04ce2a0812f07ce196c0998560853b03a429885551635092612482a105020a742a24249841a09241da82a50a8907662ae81d9163515861f28b210c4a172217ec2fd0a62028a2a6c0e70a9915562b285088a9b14c45b34549810a0e7a2a0c3e70a6f0f942708c8b08ea122c1e4833488b7116c1f240cb800e032a011c129004514d67668ebf173a380210ec007043914be292821d845e2c9c10e452b899e06341104521808613ba132cd591e76344a01dc03b164e09920d5c0511069032e06581aa8a33012412f450f888e149402482248a1b02d4535419d8bda0672285c0431e8a355a283c0431a7113f66778f3b1a7113c67a28d3289db3d146af44e7808e3b3226fc03f1aa9100e01f8d628803100c20087fa89b7191419a44cb88d218e2062c0c51469131e258884a8027111c0094021888e008225fc265031b12c40c64445842e1112081c103028d0ad629282b4896f180c6e6418599aa0612259ce3d084e3912254c2151499129673a84271cf9126e02080451a59108e07883fb902a1fac26683fa8197032c211445f885e0dcc28e845e89330dcc5a1851d08821fea24bc2670165121658b8a5e87d7110c0ac420587d60812228c21507d6126a21cc043044910ae27885a11595107e24c8afe881b097441a43ef87da13f21dfc01117290e962f782b281a71944069420b849e082a1cec5ef02d50dde023853c82071ffc1d240d38d7a143204fc4cf09b5009e71f8027013e034c6f381d31c7a392c183810f1c82040c2678ca30c7e0fbc23841d3816a11ea0d4c0e108f5034e013809f01fa1d8c23d409f813e034c0d48e491c7e128401381d306ee13340a388150d22125a1bbcb6f060237a21aec3590939074e18281d304210786322860a83a738f472585db149e361c13c8e448353034c04f8e490caa009c2e4864b1c7e12840e982b309a206a472a41d39bd213746f941a986b2) (ReplayFast.packedGroup 6 0x3b246e58ec50dfa054c7638f450caa354c0c083ff06722d5416582df05fe065c3858a8a8167148c7648e75024a37fc2688691101e20543b882d51d8a09e46518adf0cda0ba417f8213144e14046868ec712660e22057c47b015e00ac05989f1004e0c7c76640b3815e00ac059802701ba328c56f82130222033412983051c15044676b8dcd0a4e14043f88ed281bb037476a8ed713d6181206ec4e1019a143c77640cd8a4a01241af40b3805602bc0608e231cee328c18282531be902be028883508f6044465182e904f2014406e802b034a02bc7668edf1c06142c06640af99460bfc17482790cda2b7c02880b30306051429180af0419051626782ff05d2376477a8d1b0d320514779817b1dd1060e26782ff05d23b546e68d0f0d3205147698ecf02f709c41c440b399460bfc0d28adf042609e433680511c02382c7068db3099a1ea42b584411c12072c0598389071e0aba088c47b0056069427c811114063b3476f8edb1b9e3b846888e0309aa1bf40bf8af108650446088817b0306148c52a846f00863d146ad41839dde111c2be80431e8a35820bdc111099e3b4476a8ed71b9a343c37e817f02520ba409c821100f2287413a8ad2822338047058e0d149e381a066c4d500362cb414740af834217340578395019a04420b8c3ed0619049602881a5060a04941c8411185ea05c4061819302f605cc28e81a10419037673c80c115be09e4028802b1d0639dc06e8e7b1e8a06ac6a286ff19fe010c1558263088202ca06ec5231b8a328c174827918e633fc06e81831be90376267869280c3390406e8d56805700ac02985f3092d00ae5a5802d00c2296423d802b00a637fc7608ec906e6147418040d3880a110c0884061858e17cc5a5802d1e8a06ac21780d308ca0182221c2ff05ea0e22015c47b00a62d2c18281bd00560692163cb4b005a030423d84770be610145a585f3005a014c7a281ab085e01841e885170bc6084c1638a0308863b72163c3730a3a0b1c24c85011b65126624c8e1e871305c41c44477860a16640d2402d80a6119c13c802d0af1119626183d0888705b433e8aff1b9d075e4d5814680c3014c221846503ae01844e9444380a601d4030841a841b133c4b2402d816600b4106401f8b4a16bc279801e82eb05d401a8613077105d63098174865b13442218f5482eb39e419681751cee04241dc432d830a0ee424d847707ee009c59d80490659126e1dc8185072211dc7418523065a010c00a8d4487d32bb41f4402f872203940d28305037a00bc1074491860a273c13f859516f20b0a23bc3b9052a39da221c7d7200510960728fbe87ff3d8c3c786e482eb3a0c291817487b7048c6a2410982120f9a1dcc0c11ce906de0db876085ef0eac17b4225808e08d40d6822487030f2414e42f787760bdc093434189360e0469e43098b4e16242c8801e85af0124003852e858f0dcc2128b42853b2d0c1be834f079611da12ac0450161082622383fe83db13541044137963632b4125412783da3d6a092c1bd005502c62278126805704740928137005602c4279402f805e04720cfc49107721cfa060ce7d018239dc22385ed033e03a433880e51cf2133c57380268467138c039419f818239dc0cf84ee8397224c03a41a5860a06f43e5855717f9067e02380431b163d146a2418f808635120bac2331b1503de2218f4081a701541b9834f0a660f2c1b782a9076a1be407740c1814a05d407b80e5030a0c240608659060e0f6c58580d30349060e0728b81060a06f45fe87ca81830f6407b818501ca015441a80c11cfa37147408e791d0633fc37e84cd09ea39fc32a803109f237d40bf812905d20b1c16582d706861c2c50e40f7814a03dc0bac0c11c463a0473c84cd1d063d547ae85110af6351207bc0f7014b17cc7c04095814a04d404a86c30d7a063a07bce7d01823a040c280e51ce637147418e790dfa133427a8e7f01ee362c1d18cff02ea09546fa417582ea0ba434a886710d21fac39d861d07c105d60de865501ca060c3e5811d05b62fe207bc44f04d60822060c0c101e3196c2cd40c187b203042bd85371c4503062bd80e907ee015429c80f1053a2c6c12580f70abe02e425e83f90682067c20c81750b1211dc0e5848b01822c821cfc44f182d0c267418309073e142473c86051c450c262848e8108f60c2473c439f8a12015407288350aba3a041cf8e9b1d2e0e5c681455d81ca11ea1cfce7b0a12039473e8e79099a0e7c18787eb1b162c541d18cfe879310bc1e445098cb610b62f985c8853b03a402a853901e215ec0718b1b0496157c14e83f90682067c20c85890a1102e605c842d1d0a3a242f584a4885b10b473b453f84321162216c42d017113ae40b8484885b06143fc84eb0bd2066c21645358a4e01041af442d9cf23a04216849889d706143fc84ea8a2301040bc44eb9cf239fc21785df0af23a042bd8d8b1a8a00fc3018dc4895f10bc00880ff01da0f5a24bc42f09030dcc1be853f09020f420c2ce830bd639f205cc0b9030a3a1430984a4830b02e40c28e7687e700a441a41af87da06ba0c2c3f3030910b601e8e831d022a54293835e87e7051c2ae83e3902a117a0c2ce7b1ce6061473c8e2301d20f8c67f83a30516362a1f1c5f503b70fb40a3815b02da1fac411873b035f10b44e541858bea0ea473c40b99cee)))) (q (q (q (ReplayFast.packedGroup 6 0xb12092c12500221094180842f07ae12c40a3881514be36bc7a08d88824b004421282d7049102c617a8da70c0a36a2056c0b107be00c40588125015a0fd46c88d9b09ba3672056c03101620494056815d0caa172432581cb1c1a382c2ed8e008397133c11a823d057e137a0aec0ad02ba3b542438ef482bb0a8426582a302ba072a056c7f1026601e405682d5047205740d44263946e38020aec4cd046a05720d4c4831da9057601f84b6815b04cc05681fb0bde0fb410d84631de902b676a8ecf015a3b4a092c3d9049200f413c40b18062098c09280b10352365c6c88d7914aa3672058c12502ba01d40d480b10aba009a058c045056a1e14058412582ba0f6409242638062098c13e8d9b017f3bb405f8ed484fb09f46cb8d91149e367213ec4cd00ea09f2150ced30bb63bca13ec161028e1fac181426380620f640a6424982f207d67ae842f0956117a0e8c03f1abd05362f9842f080a12ac14e41258be610bc04d85c90a3e195414e86f9000a0c5a091c2fd000600142e940b1816208d40fa82c71a4101e62538d0e806300c46c7803100f2109c0918d9109ae064431f4123884e0fd4193407983a6098a018c1d11d8209241ef81d10492048c09280e1060a00c403c820f042609f47658ebf1d8e148c0a6427d8af610bc13e4125824a3b2c7648ebf06ee37fa092c5f50af610147648dff1d8e354c268803f06c212d46e54123824603841828b59029e049c1508a5b1d963afc763852302490a86070830500f2171c106c2110af610bc2098bed0ab1048e10682a101ca224c52d8122854329240138dff008a14f4764420d8c2615ec106829381ca015441a82798fe20a72106c20d1bfe3b2c76484b30a4e14f20e8c1d303a1031606284c483a309240e8842704e7139c18d41d1849209cc1f383e503a20a4c4e780310c560cd2139c2a104f2092421382ad084e38044e780e1060a2d64139820f0706049c12782131da6156c1b384c90ad63732156c7f105750a8612482a11c1a273c070830516b209cc1078383024e093c109855b06ce1324779856b1bb10a863f88ef51dd23bcc3508dd884ff0b3418c81ea849309fc1248ec11d963b141738ebe84ff092452c857b02450926124815d04c704241f283e704c616246458465006213da124c1d30212092403a825389ce08f2124c2a100ea092413f823c849301d41a281470706094c17482491c02011c22680651c19092626884ad04910a8615082ad1e4210c478842ad8a9202fc78a42a1808a011c01f802710a6224c6b4427f808a011c01384df1092224a0aec659060e2c2c4da821104fe0a842ca815d055a0b121a2c0e109210abe0708305055d0aee7698ed51d9e1a846e6428b851638f204dc5ff0796026a155ce83057639da13ec5f104fa0aaa059c1cd1cee3a0c0598e78865b39dc0238e771d06170473c430d899e3d52181ced11daa0e7c76643018a82365a055c045008e00fc01380ab1aa90bf600184ea81cf039c7df42f5888a051a176ced5168a3b4a16bc045034e009a16ac015087e112c1eb4033899e00ca112c449044906b60ce81ad00250b1e1f68f0c857f3b540a38815002a121214ec29d16860d3c32486450c561bfa15dc44906910abe10881210ab605042d385150a590aae1e78210855305ac75f428f810a12b420141238246354a13ec645082509e629185ef0689045608a83e484c700d41f383e5025a2ab2129c3030421087605f8ec4841b00fc0228d42840f05d425241cb802a35520d0c03f1aad065e021825e8327111c3cb41839356381a088cef30bd63baa016c111005905fe20883d082f73b3c3118d0e82d31474045414d8a02372a09cc4c71b9904960a98dca8233010c13e409b81de0aa42ff402b813600ac08c87dd052a39e476d8ecd0eb2012428d4119813600ac0728119004e27c476085191d990376020857b1aad026e0158125052a1f7403a813901c2039401381d30136149c06e414582ea3a72092c02b01ca04640a28027029a292452d8124829b046475f8145827205142f785230056039408c8125004d051609c8119005603940b180e11c7e149c0a28ca305d20aec18384f91c02133c106846f029a2d6a0a2c11900ea00ac295802b02321ed209cc02b02323b5c072813919460afc4e4413980ea0b5c01341258092087208cc5690055044613c8ca3011a119c2fa868f02d218ec08c40dd9c020c0476a40b3813e37d2016c02d169502b61f6821b08c5028e0518f0b0bd63c1a03ac4e113d500be2c18074805700ac3ee802f1db60a54766850b052a13bc766402f80561f7414a802f004e03740158295005e009c3ee80b308f627ac7688ed51dae149c0a98ed30caa01e41748305065a3802017c02b052a11ec3ee802f015a375c6e68dd91b66138417640ad805600bc23d87dd015a138408881250a4600bc23d8f4507d211040a284d1027211c40218d5a828b10e427641398a461344514847102a60ba402183c71ab904967a283e91a72110417e41119dde3d142908d60815b00bc028847b040e0a547008ed11daa3b5c26886fd1e8a06ac1f481391a1e11ac094817f143a0ba427b82110b5e3cdc056853b0c2903766e680b389c20e82057c1751cf900ae23d80af1d8200ac0578a5b1d96372c75f8ec90a4602cc01381630092037465183050a7a37fa06ececb0a46) (ReplayFast.packedGroup 6 0xf5425e81cb02f903fe0e2801707aa03fc1fc83d281ff005c07d82d90cb607140e58b3107aa32dc25e816301fe01cc135812f02ed058e00b8311038a08cc32d81cb16620f5465b87f900ea03ec16c82cd097a12c40e7817d02c609541378097033e375c15283a71a3108ce00b83d5097a30ec21b8233064909be6ae8dd51c12345c02183a6825f0d0c097417d82fa1a741a1817700e5073e00b83d5097a09ac0e7807284d7005c1ea84bb097a139407581cf886e30ea0bbc0e90cb600d40e7855f00a205da12acd59008637447738d131c0a036617780d883970b747ed41c5839600d471e81cb002e03ec16683d509622cc401a8d53038a372a0e5c65b085a095471f84a11662072a12ac65b085a005c07d82cd07aa12c459882551ac207146ec42559662048c13582551b9909ae5988123002e03ec16683d50962071430b823c838b071428842558bde0c52097c0c3023e04ba129cec71d92025c761424f8a860d8a126c04b1e79092e0918fa7024108ee0218235836a0fc210cc21907da0e620d1c353069a068c1dd827a843f2a146ae40fd88ce15e404680fd036d08762838e00841b148c3de41d983b236ca105c42f1875081e2f4819b035107b6176807483b306cc6db41d79bb217bc6e641d3824608f20e5c123062907163b58f52834b34e42518e008347047c11d827a833f381c70283ef19dd05f608f866082c7343c7678ed5063a38020b0c6fd17c105763e285968133085404c414f9e823b5a0a6c1031b2504b613382b8824f356c1358d30824b121c6ca41238816127c71f412189ae137c6c8407782be3d7403b410784560932082c035025903f62db819e817f17cc25740b381be0692057c2911d49029e024838a80e316c40ec401383c6004a015c02b003501966c58065039a02bc11e4065840e01c473c8065014e02cc73b80c10bea3a042668673153e048a059c0c114ba39da057c0471ced02b60ef8645146629b41338697200d029e06080a7015a177c73b80658892011c0328e82815b01c473c40a780360f6405383f70172024406040a780e202b40e680a71cf2133426584f51b8d02b674a8e8f090e3a82053ce8d1d26176c74f4091885e1914225835b069d006e0098d8b0026024400d81d30772024400d81d3002639d42ef832c8123004c038c0350ff20ee200dc01b0026362a00dc0131cf2006c0098e8080370244009801b00e207342658e7680e3004c73a40318a46054a00dc03101220a4c056801b00e2024400982af15e637940538dfa815b0244009845d015a009c59d849d10221c9c1558e74815b00c404880130bea15ec1a081231ce9006e04880310026006c0578011016602b4070830516b2053c1088127070e0482059c013024a37d2057c0130062024400d814d015a0384182814f041e08441278333024102b66fb8dfb0bb637e200dc091002603f400d81a7016639d200dc09101fa13e4009845d006202b40138b3b02c6068c56781c507560eb417f801a815b0534048c0310026109c0e6825300263a040098031012203944498427039a0f6a048c0310706004c1578df5084e009c0228b3b0a7900c60578013812202b4009803101c635e2056c0130062196c01a89c9026e02fc6c78577015902fe018865b139204dc0098d90815b051c3f58d9b0b7e365a00dc2770415004e00987f90061004e01880bf0036041c082801300ea05742648161015905761828223049605bc2de40138036381c00d80bf0062041c08289a102ba1324125851d1c02011c00941058a72092c0718e07099204143f581d682bb11a40824107806221f400d8107099216f4703801b006221f408384c90b7a379c1e68e0c820f00c405f801b020e038c70341078cb603a408287e30fd63d3c0eb8305053610aa048c10f0061006e018810f017e00c432d80e90036024476a8075044902460188091015717cc1d4409180620244264824b0a3a006c724857b1abe0af46eb4091817e006c77682551c91006e05f801b09aa13840b0401b82ba02fc26a80311da23b5c6e6844f0b8607b43f4801b0eea024405581070252343a0aec031026f196c076c035079217cc1c0842f000a0f5c1db83cb01d902fe05f803107ee00d452d803507ee0aa205fc031017e196c01a88611d7d035e01a8ebe817f02fc0188035043902fe05f8031006a038c6ff40bf817e00c401a810f1d9102fe01880351d7e1a1407e8035017e14e402a813717aa106415b817c817f00d452c828a81630acc200853d07fa15f2056ced7061e3b42018c0ad0062364c008837104e500c601880ad0162364c1ec82730fe2020414e40b1815a02c41398d92816302b46c980ad006202c476d85f31f02113c7708edf1c060c1410f821081633b6c2f98f8101ae15ec22783d901fa13e47708d111dbe355c37e84d50176279420a89e0815b00c405680bf139219640d380b10396004411a81a8824b17c4182820c81630fd4058815c817f02b40088071006202fc32c8307136a152c108828107260e143548c87058a19d41ea40bf817e366c05f81250aee0c8a05fc125017e1964183847b136a084410780e50502084c0138385050a0b143d38720817f049405f8011046b08d40728835007a0bf211ac01105ae0bf20e5c16d04de057601380e507e504960928659060e167c4da8211041e0a04109838504fe)) (q (ReplayFast.packedGroup 6 0xec40988f590585027e2e5803f003217a404f40bb8fe2109c01f80190bd23a8c7608ec70176172c064c0a5013f034404f40bb8bd2032476140b3807e00642d980fc803f01d402681cd007e00640268083032e085400f803503121fc44f880bb0351007e026801f007e0064041819701be17a43fc89f1016603262e480c58b8a17a40f085670c8a196432a80c517ea0322059ca5b007e07ec4e486590caa06a429f8132803f00fc00c804d0106065c05982cd0fba007c05bc7f913e1007e24a8135007e006406f801e816701440de803f042a1d0412181eb05d2099c3d180b71e620ae452d40838166006a026c1d3001201540cb8305009901a601f83ed000605da026c069044e00140d8804d01be17a4041838d023a07040df811f0c9e07fc1b4860f0c162f1c323832b087603aa041c005009a00fc00c808280d300140ee404d809a08a45bd404d83a601340028cb504a201440048d8d1a9a00fc0da806883a7037c4dd41d181be0dd20cbc2f11d4905a63b08923160105160ea802a827b07446cd4111885e091a019c5e9006503461b9842f02d102b62f48405022101e66e985eb1bb100fe09e81d3007e01d403c89f103ae27241c18a5b1662004403a8239015a3b5c02182fd025d02b600885ef015a03441c8812281a317bc00481cd06fe0bf440b885b03da12d416981970f7902b600481cd00ea048412c82fd0f4e3b540f680ad028a2bfa01fc1d3034e0344688842f0af615e466e803f19c10766169850115fe1b541e241d38ff2076403a4145842e07ea09ec1d3028a04f400d802d03b3069c068413d8416074a01cc6b9007204f433741d3828a074c03c83dd0bde17b4015865b13923bba0e9c1451a1e01d41ee81cf8ff200aa0dcc25b023e044a0a2cd0500220bc41b88ea4820b005c079c2e3023e1e6443782e50c9d036e0158e72817b002474140a38146155408480748147167c0a283f70bd2017c01a85c90caa041405e8f1d1e2e378478d80a305a606e43ee86190962386c0a583e7081e0f9205ec5e916620e0c2e48655028a02f46f18d2b1e4635c416981f0817b17a42e483830caa051402f80db042a02f206dcce91a5218bc69340bd8bd2172432a814507ee02ee0eb84570265017e004805f038e0e0c68d8ef500be02ec2f484048177051402f83831bb20e6c05d8b31016a3b5c10a803500121fc47778ee11ac2114c0218e0d0cae0814228849305ee28ec1748d9d02820dd401340bb81b602f202fcdd9028a00d40e7821502122cc40798f1b1e2635bc021800303be05e4400874b0ed6074c710812908a6008c79180bb1b5a1f740ae83e51e3e052c22085ed0962102402f80f483a704247898b311ade010c01a8f1b03120f9c1f284db0992110478f85ed097103ce0e78109028a085401a80f315fe06241f3867d09b613242b580a302d9073e1c18d1a81e7051410a80f3175215aa079c035070605146f08f1b1a4a386c169821502520dac57f87a30f4e1d2c3b68023102603cc258805b07aa00546b64145801205143ee8064838b00246e2401f9e8a007a01fc03f0491068e26685ef02e1067e2688321091a19ec40b86d90939065e36a8668808f011c7524181883a333420d417d8b4610720bbc8410bad059606f801e817b0df40c380bc82af055c6c2803f1a7d055e0208636829b085c20f40cb809206d42a9404b82763d3c018400d801a012c41a8b39049a032a0a2c009028904961028241078503fe2668a5f0f22203c220885f077903de4308655012100c610b8631091100be2918030803f06f400f804f005e14ea073c36b0c5a081205bc46d016d036677481251db1008601087fd1eba2c5c38e40a99aa6010471e409f99ce37546e58dd70a7e3742041c5b502810026105800880d70d546ba4061802e1092018c5271c7d00260738017001200c400080611d82296c75f803b0fdd018600b80b5000100c6018800902023afa018c03101ce005c5668f3704d900c6030800914b6372c76580311d8d018659880e713e2005c11e816501ca048a004cb3101ce005c030800103ca3e84109800902460bf4103825e8013048c00489f11b9e355c7708ecd1c821e040c08511010614a415e806b0f1a099c6c984411656055a030c0e700c23b3476b8dcd1da612d404f812301ee38fa04fc0611b9a039c7668ed301ca027c68781ab024202a204fc0611b9a039c7668ed3013e02a63018ed50cb20c544e48074813f03946e680e71d9a005c09081b31c02133c0548699059a0bbc11882a480c3039c00b809f01b2018407f812303a6140c27085ef0c060f7c77a40d981ca06ac06c812105fa0c54270812f87be06a206cc9f10299027e0738017013e018406c80ff9b6e075c01d40d9824608d417e81791eba03fc099803b1c8d01864f88060813f005c0a180d9025e37640eb809f03b2121c6ba412f825e04cc0cb8d5c825f005c06c812f0086180c11a81791eba083477a816387be3bba097c2390062358206cc0e7002e34444f88d570086036411d8eda81b3005c073812f0d3a373c1ec820107be3b7c06c8e030366364c0d1823706ae11ca097cedd1db20fbc10c8edb07be3b7a054c4b501521d7207fc4d3041a39ac1ef8e7081cf071400b80e7038a08cc07f803514b6005c07d82cd0cb6072c59883d5196e12c418881cf04a6005c07d82d90cb6) (ReplayFast.packedGroup 6 0x28e00c822e813f0064110409b8032057a048c01902a1022e00c86e280ff00640864055867610bc2f983c900fe172c02a809b0df20ed41b6836f0c19015600c85f3085e16ac2bd857900a901fe045813700cf17cc217833b00ce01fc08880ea811700642f9842f0b560f24309809106e238e400a8147019e353c0488d5080ef006403b4085803205b201bc03716c9020600c830a80fb006418a4079803210f203ac019082d01be00c816a80d3096c32c830703f2083c1628007078207fa02ecc9105c211840fb821080b70bfc19e4057803204fa02ac1570479010600c815a8053006401440398032051a01bc01906b100ce00c8033021e36340048065006a196c0748d8f1392029414f8d971b2233840d6857f024100ce00c804107ee00cc01b80391b1a00d409f8f3102a220e432d80e91b1e366c6ce89c91b2e06b40c985bf024218fc50a81ee809b196c024c0e9035901066c880370cb602fa01cc297003500de01c80371b1900e601981d5003500de00c865b01d2002429880648067006401b8d8d001201940198d951aea05346cc4037821e006c00b80fb05ba0b341ea84b10066366412d8035007200dc17f803f8c9e047c3cc40398032093a01bc0190036005c07d865b07aa26dc7eb84b1059a00d40198d9902b600dc61d837113922cc421081211b4a031c0f94037803220943b28b1319c635dc0b8881309920d9c6c04033803200cc6c6800900ca03a4206808f19c100ce074801b02560c1c17f8107051900b607d825b005a044c1158acb00de079a016c25b045600e4089402380320c7a00fc23d0033007c00c802307ee017452d401f803e0bc4011401980460064270802307ee02da00cc023003228dc01180b1005a1384011402d80460fdc0974023804600fc026802d003e00dc01980f11d4d00de011803f009a00b421380408067012401f8023009a00b401b808100650126011803f009a0124016c02d0035013601f801f143e03c40154049803e00646fe403f8416008e02681d700ea012402b8055101e20343a58765004602dc03a84b50fe204ca011c03f025201d400f819701ea03e41668f570472048402d8adf0426008a02bc1791eba015603a85e913921fc47c0865b026606a45d689f0809b007c0cb81cf00e9012600c8e008083007c7514037803e287c213803d003237f475180371c66010403e80491b19010600f85e918aa10d480084410b5614745028ea6806f007c0208a810b66353200fc03703ae007c01b8d750aa201e200fc037003236cc02a803f009a085401b85e90752007c6db4055806e01346ec803f042a373c0cf80a51bad01360e28037801200dc0c28009006e07342a880648093119c5a1403781e2006401b8183007e08547018e0d00921fc47044037806e03c401f804d1406109c3f88ec11dba173c04f404d807e04a410a86e9015a00fc09482150dd2114c01b87f1014a3bc2024c4b503b100de07889f1007e085400c85e904c6114c09481a90dd2066c099401f808a039a00cc03703ae00fc00f8009009210fc01b80190246073410a836b05a604cc0708124803f015c02a804d009210fc01b80190bd2005c0d8808516b2007c0ee81050766084c23f863d0246296c03481fa810b00dc03a404d809210ec01b804d00e9017601a810100550136249811480930f4401b8075009200dc0268055032d01360248037002e01340cb4057806e065a02ac0e3005501262f485c90cb6002401b8019004e12c42f48055156a01240048037003200fc2f481cd00ea27c409982150c8a0d1c1f581df078607ec3d9883f005e3cc416981af01463772024c00900ae01240708f44809301040248037003217a46b58d65080e351c6b3802f0115015e01b80a680ab17a400480370032009c258803f0cd6183c128805506ca2d4c02487a7102a053c4f84055839a00de0408036809b007c4e482610a9d00de01b804d085e0444194404d803217a424b4037806e042452c4037806e00642f483d9085e2d0c0c0848b0b6210a41a784c102f900de00c85e9085e019c2408373085e0a641e8401f95fa2d6406182fb16b2193c1074019817600fc00c804d010602cc00f82130436085451a8ea8803f007c128803f0176015c059803700320134041805d00aa363202ec01f04a200fc05d81e90f4e015c00c804d010601742bd807d0109017600f8251017602cc02b8055818a0ba402a80df168610bc1b984550a6601741e881c30c8102ce01b80bb00ae00fc00c804d0106007c1288301143e08545a987a30f4e3ca4101857b06aa049a01bc0bb00ae00fc00c804d0106007c12880b3143e031417481d10f96032428a803714b1032601f80bb003e09445a987a31e620314174812d0f550316254803e8177015c02680650166061202bc04d039a015c01f8215003e09445a987a31e52080c13387a700320214598812100a205a41538b0080af00fc00c804d0106065a00fc057009a007c2f483a91406061402a807901a202b202bc04d003e015406f803f0bd202cc032801b07521fc405d80c500ae3aa47538ead043611640528eae80af03143f880c9014a015c76e8ef106e615ec266851d043e0de2064cee50192027a062c0c513910326213803f003217a407b80c8813f03dc76c40578fe2109c01f83ed014a027c76f8057085e0dcc07789c905d2))) (q (q (ReplayFast.packedGroup 6 0x13e0358d328077007c01d8eb1009e3a9405784ff0625013e01e803b07c600e2026c00d01ca02040db85b10b5214ec027404983ea026a01dc00d1d4d003e006803b00563a8c024806d001d01260068049009a01447608ecb1b96148c0528ec700aa00f4069808f1a1901560068ec100923b2c00a82ea80a300ec73a404d801a00ec02e4049801a00ec015800f1d4500ee0248ebf007602040378d8e807700340248ebf1d82005c01c803b1c7a0e441478d8e8093018471e83af028602a2007c00f1a1a002473a8215011e01ea007cebf0072003c0518d8e801f26b41aa8d52800b003c00280810092343468d8d0f099a148c1ce8378809300240248ebf1dae35540728535004d012600480e5002200ec01340058012003c68c80d3000a00f40288ed501be009a007c00d001e172c029803f01a634345e28d11004a00e426687eb102a2f6c1f08a5f093a141423e85710a8e2e3a01fc0a31a31003e01f8049001e028c68c83f70172341410b8d0d001a344401c87eb018a133403a83e104ce110468d8cef016e1d84679400f801e00340048d071a16342400b80ba80930034029800b005500fe0518d1280470034011802b002e37346e7803b1b6d008e01f80231b9900fe7198009004d00d60068dce806726b4673402d807203ac12c401b9a9a085c0208d32802703846ca400d806a196c00d800d006627240608067166200fc01680131de63bac76982091c8d00b60dc802d045609d458e40138cb600cc087800d006a27240608017009a0f5425880fb059a019c0248012809b08b42e48a210bf21782024c0971dda34641f78ed48027003401a865b006627240608b3100ce00fc0918ecf00923b8a006c65b003600d401989c90026019c040800d1dd635740458ed2801b00cc00980810cb627240338035007201340068d6101163b5a026ced10696356a006c0571e6200e432d80331392019c087800d006a0964009808103c6048c15281390106010416981a5042616fc26a817b14ce0282019c65b009a00d475880551d4a1fe47558049033a082414884c91c6606640858072801b069c00880331f4e00340744033809a00d432d8013019200ca026c035010a196c00487f9018202fc033804d1a2a15fc055404d9662196c01a8085017e02ac01a8cdd1a1e010c02640ab8022092c1bf4099801203046aa8ed10132343a03dcec70082372a01acb31006a01b4055403f8cb600fc1a1807a807f196c0e5825b007d02ae07680ab01ad03b601a80a98152007a014c029001503ae01e800a801f003c04640c981923a92074c123003d031e0638d788033021433e80188117010c024407b85fe01ea017c02f0115002e00b800a8003005c0004007800e0c2200cc0070031012e003804a8193001c06440e5800e06aa070c00704c9037600384f081a7001c41a40c7800e13f2061c0070185023e003808e817f001c05f40b5800e3d6a051c0070745027e0038b548003001c000408d800e2d2a040c0071e89002e003800a80f7001c165402d801e00b2033c06701d901c60048ea480d30224032405d80563a8a02dc065011a0ee2020c3370081007638f8040800f0634034805d0102001c074801d005601ec0fe8213153a017403881b100d203840728ded19d6027c02d8dee813f11640808de880f7017403880e9003a00ac00381b100d2038407282cd05c2027c6d88ded00f637ba04fc0e9003a00ac17082cd00ba01c400381b100d20394268809f1cce36f425a8b65101a1d9440983dd19ed027e074801d00560b84166805d00e201a40728e471b6e01ee25a809680bb01c400e80e9005601744354071800e01a407080a300e215a403b8e00806f133401b40718a1a0074074802b00ba001c0d8825b050e01a405a8ec91b96134401b809f1d8e12c40dd405b81d20074015807b0b2a016a00ec01d016a3a8c03480e11bfa039471980711d61028e25f806880f703a4015800701e501a6074875900f6031c766405d80d20c1c02e407b81d201ea00ec0e901461d640698ecd003a3b82069c0a301d21d64063c0dd003d028e00480e5014615a401340a38146039400385690246031c01d80031b9a3b5c6aa88170a4e0af40ac830d0a7a36442588ebf1daa0f5c21d815c818f15a4070800700763802051c00901ca15ec013857b000e028c01d8ed68147149c27f80a280f7008c3ac4071899e149c063406d94c2007a022c4cf013d006e2608b1b079213a42a682830b0201b400d84c10506194c022833080db1364069401b8982194c00d80ef050501160e483d08037006c078806d05b6130458d82830b0203a41df803509f605040228071044604740b784e880e301b42608283003603c458d8581006a13ec02280e900f60b7c7a4825d0562046c0b984e880db130458d82830ca61a0433f807102920cba00dc0e900da006a069c14901d5006e00d8fb304e2034c2f984e881e301b41df815481df144c1e881c90cf10116260817f1f6500c6022801e80330064018404b8032012a073c0190329038e00c81da81bf006429740d580320e5a068c0190845033e00c810281930064112403b803200ea063c01906b9031600c848c8187006423c408f8032023a05fc019053d025e00c80968177006415140b780321812059c019027502c600c80d4815b006438b40a780320d42052c01902a5) (ReplayFast.packedGroup 5 0x3400881e3005600ec0018dd101363d7400a86590caa3b9c7728fe10082003c2c38244802b003400181e3005600ec0098d5900720d546ca80bf1a26028c01240038006003432c8014800700340f1802b0076085c00180110026024401c801d10f20b3400c8dd9009e374c6eb86fd006a003c14a80c31b9a3754291807f0dbd006600681e3005600ec0098217003a0b3404888790072004416980191dea357c77883550caa023c05a809f091e366c68c83390dce039401f802e8033004c0088035001e0424006801303c600ac01d8011006a003c10b801d05a6006400f86550036010c7694035801a00e40f1802b00760f6403e80d5003200f400285c707f60482001c00d03c600ac01d80110026000c00783df006a006403e85c7007a038c002812101a204f201ac01100060f7c00780131ab237447738035006e3b9201ac6550b9217d4012403380860be2001c085084e004c03180028037003400981e3005600ec6ac801b1aba0e0c0478cdc804b003400881e3005600ec025801f00863b3a00cc00d002b078c0158019007500460068035004a364c77080151a22004407280a31c82032c7664025801a004c0d0801e802b00340f1802b00760854047806a8027003400981e3005600ec0408d93014e06447204013802600340f1802b0076009410a8167001e0054067801f007a15ec0698d0e804b059c0078015004a00cc00980cf00ae15ec6e6401382ce003c00a8013017601dc03383df00b1019e0408d9a80b300340f1802b0076016432c8095017e031a019c167001e005400980bb1dea0f7c03b805c802700340b3800f03c600ac01d80250066004c033805700da383406284cf1dea08fc0b1406d802a045c00f4057801a078c015803b0122015c03a8079003e007405388791e620dec134809305a20b3c0588c1705e61f3c3e687d10faa0cfc0564067801a004c0448167001e078c015803b042e09144d680668027003402c81e3005600ec0368217042a004a036c00d0066078c015803b00b202cc020801d1e9e208c16882cf03d201b46ca8ee5011e0382036c00d03c600ac01d8075051201e41bd8059004a175433b87c104ad00ce0068167001e078c015803b00b237646e88217006603746ba403380ae3cc4042873b0166208c24385451b9a374c2fa81af006501ae0208edc80cf003406c8ece80c71f740904061843a021c703405d83c6383404a8ef480a312c46e684b500a23b4a02ac00d03c600ac01d8b391a1e08546158d551b9a3b5c76a84531c02001c00780990a6a36440b28026800f2ce424983e50296018c003818b08e9014600681e3005600ec0478b391a1d)) (q (ReplayFast.packedGroup 4 0x2c023801e8017000400180690012005c01884251c65000600580110012005c0008d8d1d5a02740078dc9096a004c04680708027004400b8009088e008434d8e33036637f2008c00302e9002e00680030016036c0328e7d0fba37140078e8307be3a0400284cd002239dc34887a9019a203c2208e230ee201341648df48023000c6e2805b0bea101428e80a51cfd002e0068009002e00046c68ead00160e4401e805313620b040114007801a0512001c0150212003400881e3005600ec001801500be0e0c0098007006637346878215003e04843ee83e507ce116c23584c90ad63b4c0e3818700a9001e00681e3005600ec001801500be00440098d331aaa148c17c80a5024235743ee83e508b6071c6ad846b1abe29040c380070439005600181e30022004c007801500320f7c04a801b1ac235546ad8a551a71006e0f1801100320f7c0018095002a003c00d801d00a20114700401d8022004c1d280608037004400c83df0d0a0054007800300ba3b5c77784cf0231006600a80190036039c76b401b801a006400a81e3005600ec00780030022004c00d8ed500a2133429a8a5f01fe1e441b08027101e3b44220812110be01340b0821c8037039c00cc015001e00440098d331ac235546af8523149e02946ad87f11ab9005602480108007) (ReplayFast.packedGroup 2 0xd0002000c0148e7880030004003800f005a0034003800f0b96000c01580db00ca0ee405c8e8307be3a040d18004800f003400183d90052036c0328011094a020473b818f05f202f2000c001000600a473d4001800e000400180690012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29987 : (runProg 6 (evenMask 217) (s29987,get4 s29987 0) p29987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h74 h85 h89 h98 h100 h114 h115 h118 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29987 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z936,Z4922,Z936,Z936⟩,⟨Z1887,(R (R Z6122 u21 21) u85 85),Z1887,Z1887⟩,⟨(R u118 Z2774 118),(R (R Z7335 u21 21) u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z295,Z3874,Z295,Z295⟩,⟨(R Z1198 u85 85),Z5173,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2045 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2997 u114 114),(R (R Z7510 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z519,Z4177,Z519,Z519⟩,⟨(R u89 Z1398 89),Z5414,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2248 48),Z6802,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3229,(R Z7775 u125 125),Z3229,Z3229⟩⟩,⟨⟨Z676,Z4733,Z676,Z676⟩,⟨(R u32 Z1582 32),(R Z5788 u100 100),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),Z7066,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3436⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨Z1013,Z5057,Z1013,Z1013⟩,⟨Z1924,(R Z6202 u74 74),Z1924,Z1924⟩,⟨(R Z2813 u51 51),(R Z7396 u125 125),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z334,Z4031,Z334,Z334⟩,⟨(R u96 Z1235 96),Z5227,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2112,(R (R (R Z6490 u21 21) u85 85) u125 125),Z2112,Z2112⟩,⟨Z3035,(R Z7566 u125 125),Z3035,Z3035⟩⟩,⟨⟨(R Z562 u67 67),Z4389,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1431 32),(R Z5547 u100 100),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2311,Z6859,Z2311,Z2311⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7851 u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z724,Z4757,Z724,Z724⟩,⟨(R u32 Z1636 32),Z5859,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2468 48),Z7143,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3800,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1031,Z5077,Z1031,Z1031⟩,⟨Z1977,(R Z6290 u125 125),Z1977,Z1977⟩,⟨Z2865,(R (R Z7427 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨Z366,Z4075,Z366,Z366⟩,⟨(R u89 Z1299 89),Z5266,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u98 Z2170 98),(R Z6628 u125 125),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3086,(R (R Z7653 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨(R Z617 u74 74),Z4509,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 Z1498 89),Z5649,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R Z2345 u125 125),(R (R Z6934 u21 21) u85 85),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3335⟩,⟨⟨Z763,Z4804,Z763,Z763⟩,⟨(R u96 Z1655 96),(R (R Z5981 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R Z7200 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3531⟩⟩,⟨⟨⟨Z263,Z3853,Z263,Z263⟩,⟨(R u118 Z1139 118),(R Z5138 u100 100),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2016,Z6390,Z2016,Z2016⟩,⟨Z2959,Z7471,Z2959,Z2959⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4113,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1342 89),Z5328,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2226,(R (R Z6736 u21 21) u85 85),Z2226,Z2226⟩,⟨(R Z3127 u57 57),(R (R (R Z7672 u21 21) u85 85) u125 125),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z650,Z4649,Z650,Z650⟩,⟨(R u96 Z1548 96),Z5745,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z6981 u21 21) u85 85) u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4877,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6036 u74 74),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R Z7277 u74 74) u125 125),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R Z4956 u100 100),Z967,Z967⟩,⟨Z1894,Z6142,Z1894,Z1894⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z7340 u21 21) u85 85),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨(R u32 Z1203 32),Z5185,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),(R (R Z6469 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,(R Z7538 u125 125),Z3006,Z3006⟩⟩,⟨⟨(R Z535 u9 9),Z4189,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u89 Z1402 89),Z5459,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u48 Z2255 48),Z6811,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3258 u125 125),Z7801,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z680,(R Z4741 u100 100),Z680,Z680⟩,⟨(R u96 Z1602 96),Z5815,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),Z7080,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3762,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1017,Z5061,Z1017,Z1017⟩,⟨(R u98 Z1951 98),(R (R Z6230 u74 74) u125 125),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2822,Z7404,Z2822,Z2822⟩⟩,⟨⟨Z341,Z4049,Z341,Z341⟩,⟨(R u96 Z1242 96),Z5242,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2130 u97 97),Z6571,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3047 u115 115),(R (R Z7572 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z567,Z4417,Z567,Z567⟩,⟨(R u96 Z1445 96),Z5560,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2315,(R Z6882 u125 125),Z2315,Z2315⟩,Z3319⟩,⟨⟨Z738,Z4762,Z738,Z738⟩,⟨(R u96 Z1643 96),Z5870,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R Z7151 u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3827,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1038,Z5097,Z1038,Z1038⟩,⟨Z1990,Z6314,Z1990,Z1990⟩,⟨(R u118 Z2870 118),(R (R Z7432 u21 21) u85 85),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z379,(R Z4083 u100 100),Z379,Z379⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5280,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2189,Z6648,Z2189,Z2189⟩,⟨Z3100,(R (R Z7658 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z622,(R Z4555 u100 100),Z622,Z622⟩,⟨(R u32 Z1520 32),Z5693,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2350 48),Z6955,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3351⟩,⟨⟨Z774,Z4812,Z774,Z774⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5994,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3542⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3857,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1154,Z5143,Z1154,Z1154⟩,⟨Z2020,(R (R Z6403 u21 21) u85 85),Z2020,Z2020⟩,⟨(R (R Z2971 u50 50) u57 57),Z7477,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4121,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1360,Z5337,Z1360,Z1360⟩,⟨Z2230,(R (R Z6763 u74 74) u125 125),Z2230,Z2230⟩,⟨Z3164,(R (R (R Z7677 u21 21) u85 85) u125 125),Z3164,Z3164⟩⟩,⟨⟨Z657,Z4673,Z657,Z657⟩,⟨(R u96 Z1558 96),(R Z5765 u100 100),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),Z7014,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3415⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4902,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6056 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2681,Z7298,Z2681,Z2681⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3701,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4971,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1905,(R Z6168 u125 125),Z1905,Z1905⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7370,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z314,Z3884,Z314,Z314⟩,⟨(R u32 Z1212 32),Z5192,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7545 u125 125),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z541,Z4241,Z541,Z541⟩,⟨Z1411,Z5502,Z1411,Z1411⟩,⟨(R u112 Z2269 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3262,Z7813,Z3262,Z3262⟩⟩,⟨⟨Z697,Z4745,Z697,Z697⟩,⟨(R u96 Z1606 96),Z5828,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),(R (R Z7110 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3451⟩⟩,⟨⟨⟨Z184,Z3767,Z184,Z184⟩,⟨Z1022,Z5065,Z1022,Z1022⟩,⟨(R u98 Z1957 98),(R (R Z6248 u21 21) u85 85),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2833,(R Z7410 u125 125),Z2833,Z2833⟩⟩,⟨⟨(R Z348 u67 67),Z4057,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1281 89),(R Z5258 u100 100),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2136,Z6594,Z2136,Z2136⟩,⟨Z3054,(R (R (R Z7577 u21 21) u85 85) u125 125),Z3054,Z3054⟩⟩,⟨⟨Z588,Z4457,Z588,Z588⟩,⟨(R u96 Z1452 96),Z5580,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2328,(R (R Z6889 u21 21) u85 85),Z2328,Z2328⟩,Z3323⟩,⟨⟨Z742,Z4773,Z742,Z742⟩,⟨(R u96 Z1647 96),Z5943,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),(R Z7173 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3831,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,Z5106,Z1095,Z1095⟩,⟨Z1999,Z6328,Z1999,Z1999⟩,⟨(R u113 Z2921 113),Z7458,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z386,Z4095,Z386,Z386⟩,⟨Z1324,Z5302,Z1324,Z1324⟩,⟨Z2205,(R Z6672 u125 125),Z2205,Z2205⟩,⟨Z3108,(R (R Z7663 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z634,Z4603,Z634,Z634⟩,⟨(R u32 Z1530 32),Z5720,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2361 48),Z6967,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3359⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4840,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114),Z6008,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114)⟩,⟨Z2647,(R (R (R Z7232 u21 21) u74 74) u85 85),Z2647,Z2647⟩,Z3591⟩⟩,⟨⟨⟨Z277,Z3862,Z277,Z277⟩,⟨Z1180,Z5147,Z1180,Z1180⟩,⟨Z2024,Z6428,Z2024,Z2024⟩,⟨Z2984,(R Z7488 u125 125),Z2984,Z2984⟩⟩,⟨⟨Z478,Z4147,Z478,Z478⟩,⟨(R Z1382 u25 25),(R Z5377 u100 100),(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2235,Z6779,Z2235,Z2235⟩,⟨(R Z3180 u54 54),(R (R Z7685 u21 21) u85 85),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z664,Z4697,Z664,Z664⟩,⟨Z1572,(R Z5778 u100 100),Z1572,Z1572⟩,⟨(R u48 Z2403 48),(R Z7036 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3424⟩,⟨⟨Z921,Z4910,Z921,Z921⟩,⟨(R Z1840 u34 34),Z6090,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7305,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨Z999,Z5031,Z999,Z999⟩,⟨(R Z1919 u97 97),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2796,(R Z7376 u125 125),Z2796,Z2796⟩⟩,⟨⟨(R Z323 u3 3),Z3979,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1219 32),Z5213,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6485 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3028,Z7553,Z3028,Z3028⟩⟩,⟨⟨Z550,Z4289,Z550,Z550⟩,⟨(R u32 Z1420 32),Z5520,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7829 u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z719 u74 74),Z4753,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1628 32),Z5836,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2458 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3774,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z1027,Z5069,Z1027,Z1027⟩,⟨(R u98 Z1963 98),Z6272,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2838 u115 115),Z7417,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z353,Z4065,Z353,Z353⟩,⟨(R u89 Z1290 89),Z5262,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2159,Z6614,Z2159,Z2159⟩,⟨Z3077,Z7609,Z3077,Z3077⟩⟩,⟨⟨(R Z612 u74 74),Z4489,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1466,Z5586,Z1466,Z1466⟩,⟨Z2339,(R (R Z6920 u21 21) u85 85),Z2339,Z2339⟩,Z3327⟩,⟨⟨Z748,Z4790,Z748,Z748⟩,⟨(R u96 Z1651 96),(R Z5962 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R Z7193 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3512⟩⟩,⟨⟨⟨Z247,Z3848,Z247,Z247⟩,⟨(R Z1121 u54 54),Z5116,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2009,(R (R Z6353 u21 21) u85 85),Z2009,Z2009⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7464,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z403,Z4105,Z403,Z403⟩,⟨(R u89 Z1335 89),Z5306,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2218,(R Z6712 u125 125),Z2218,Z2218⟩,⟨Z3119,(R (R Z7667 u21 21) u85 85),Z3119,Z3119⟩⟩,⟨⟨(R Z643 u9 9),Z4633,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1534 32),Z5733,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3392⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4868,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R (R Z7237 u21 21) u74 74) u85 85) u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3616⟩⟩,⟨⟨⟨Z289,Z3869,Z289,Z289⟩,⟨Z1193,Z5160,Z1193,Z1193⟩,⟨Z2030,(R (R Z6458 u21 21) u85 85),Z2030,Z2030⟩,⟨(R Z2993 u114 114),(R (R Z7505 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4165,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1390 89),Z5394,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2239,Z6790,Z2239,Z2239⟩,⟨(R Z3207 u125 125),Z7770,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z668,Z4717,Z668,Z668⟩,⟨(R u32 Z1576 32),(R Z5782 u100 100),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3430⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4914,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1879,(R Z6104 u74 74),Z1879,Z1879⟩,⟨(R u118 Z2764 118),Z7312,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3671,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R (R Z959 u3 3) u51 51),Z4926,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1891,(R (R Z6124 u21 21) u85 85),Z1891,Z1891⟩,⟨(R u118 Z2775 118),(R (R Z7336 u21 21) u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z297,Z3875,Z297,Z297⟩,⟨Z1199,Z5178,Z1199,Z1199⟩,⟨(R u48 Z2047 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2998 u114 114),(R (R (R Z7511 u21 21) u85 85) u125 125),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z522,Z4183,Z522,Z522⟩,⟨(R u89 Z1399 89),Z5416,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2249 48),(R Z6805 u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3234,(R Z7781 u125 125),Z3234,Z3234⟩⟩,⟨⟨Z677,Z4734,Z677,Z677⟩,⟨(R u96 Z1599 96),Z5795,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),Z7068,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3437⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3759,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1014,Z5058,Z1014,Z1014⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z6208 u74 74),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2815,(R (R Z7399 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z335,Z4037,Z335,Z335⟩,⟨(R u96 Z1236 96),Z5230,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2113,(R (R (R Z6492 u21 21) u85 85) u125 125),Z2113,Z2113⟩,⟨Z3038,(R (R Z7569 u21 21) u85 85),Z3038,Z3038⟩⟩,⟨⟨(R Z563 u67 67),Z4405,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1432 32),(R Z5548 u100 100),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,(R Z6862 u125 125),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7852 u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z735,(R Z4758 u100 100),Z735,Z735⟩,⟨(R u32 Z1638 32),Z5861,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2471 48),Z7145,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3821,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1034,Z5083,Z1034,Z1034⟩,⟨Z1978,(R (R Z6301 u21 21) u85 85),Z1978,Z1978⟩,⟨(R Z2866 u54 54),(R (R Z7428 u21 21) u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z375,Z4077,Z375,Z375⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5267,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u98 Z2176 98),Z6632,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3087,(R (R Z7654 u21 21) u85 85),Z3087,Z3087⟩⟩,⟨⟨Z618,Z4525,Z618,Z618⟩,⟨(R u89 Z1504 89),Z5651,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2346 u125 125),Z6937,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3337⟩,⟨⟨Z765,Z4805,Z765,Z765⟩,⟨(R u96 Z1656 96),(R (R Z5982 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2501 49),(R (R Z7201 u74 74) u125 125),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3533⟩⟩,⟨⟨⟨Z267,Z3854,Z267,Z267⟩,⟨(R u118 Z1140 118),Z5139,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2017,(R Z6400 u125 125),Z2017,Z2017⟩,⟨Z2962,Z7472,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z447 65),Z4115,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R Z5330 u100 100),Z1348,Z1348⟩,⟨Z2227,Z6746,Z2227,Z2227⟩,⟨(R Z3130 u57 57),(R (R Z7674 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z651,Z4661,Z651,Z651⟩,⟨(R u96 Z1549 96),Z5746,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),Z7001,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3399⟩,⟨⟨Z883,Z4889,Z883,Z883⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),Z6044,(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R Z7292 u74 74) u125 125),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3680,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R Z984 u81 81) u115 115),Z4957,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1896,Z6154,Z1896,Z1896⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z7341 u21 21) u85 85),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z308,Z3879,Z308,Z308⟩,⟨(R u32 Z1206 32),Z5186,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),(R (R Z6472 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,Z7539,Z3009,Z3009⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4197,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1403,Z5463,Z1403,Z1403⟩,⟨(R u48 Z2259 48),Z6816,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3259 u125 125),(R Z7802 u125 125),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z689,Z4742,Z689,Z689⟩,⟨(R u96 Z1603 96),Z5816,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),(R (R Z7083 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3445⟩⟩,⟨⟨⟨Z178,Z3763,Z178,Z178⟩,⟨Z1018,Z5062,Z1018,Z1018⟩,⟨(R u118 Z1953 118),Z6236,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2823,Z7407,Z2823,Z2823⟩⟩,⟨⟨Z342,Z4051,Z342,Z342⟩,⟨(R u96 Z1244 96),Z5246,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2133 u97 97),Z6574,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3049 u115 115),(R (R Z7574 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z568,Z4441,Z568,Z568⟩,⟨(R u96 Z1446 96),Z5562,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2317,(R Z6883 u125 125),Z2317,Z2317⟩,Z3320⟩,⟨⟨Z739,Z4763,Z739,Z739⟩,⟨(R u96 Z1644 96),Z5871,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),Z7159,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1039,Z5100,Z1039,Z1039⟩,⟨Z1992,Z6316,Z1992,Z1992⟩,⟨Z2873,(R (R (R Z7433 u21 21) u85 85) u125 125),Z2873,Z2873⟩⟩,⟨⟨Z380,Z4087,Z380,Z380⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5287,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2201,(R Z6652 u125 125),Z2201,Z2201⟩,⟨Z3101,(R (R (R Z7659 u21 21) u85 85) u125 125),Z3101,Z3101⟩⟩,⟨⟨Z628,(R Z4565 u100 100),Z628,Z628⟩,⟨(R u32 Z1521 32),Z5704,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),Z6957,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3352⟩,⟨⟨Z775,Z4817,Z775,Z775⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5998,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,(R (R (R Z7229 u21 21) u74 74) u85 85),Z2628,Z2628⟩,Z3564⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3859,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1167,Z5144,Z1167,Z1167⟩,⟨Z2021,(R (R Z6404 u21 21) u85 85),Z2021,Z2021⟩,⟨Z2978,(R Z7485 u125 125),Z2978,Z2978⟩⟩,⟨⟨Z471,Z4123,Z471,Z471⟩,⟨Z1369,Z5339,Z1369,Z1369⟩,⟨Z2231,Z6764,Z2231,Z2231⟩,⟨Z3165,(R (R Z7682 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z658,Z4681,Z658,Z658⟩,⟨(R u96 Z1559 96),(R Z5767 u100 100),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),(R Z7015 u125 125),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3417⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4903,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1827,Z6066,Z1827,Z1827⟩,⟨(R u49 Z2692 49),Z7300,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3703,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z5007,Z989,Z989⟩,⟨Z1906,(R Z6173 u74 74),Z1906,Z1906⟩,⟨Z2787,Z7371,Z2787,Z2787⟩⟩,⟨⟨Z316,Z3885,Z316,Z316⟩,⟨(R u32 Z1215 32),Z5197,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),(R (R Z6481 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7549,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z544,Z4243,Z544,Z544⟩,⟨Z1413,Z5505,Z1413,Z1413⟩,⟨(R u112 Z2274 112),(R (R Z6823 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,(R Z7816 u125 125),Z3264,Z3264⟩⟩,⟨⟨Z705,Z4746,Z705,Z705⟩,⟨(R u96 Z1607 96),Z5832,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3452⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3769,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1023,Z5066,Z1023,Z1023⟩,⟨(R u118 Z1958 118),Z6258,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2834 u115 115),(R (R Z7411 u21 21) u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z4059,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1283 89),Z5259,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2142,Z6602,Z2142,Z2142⟩,⟨Z3055,Z7597,Z3055,Z3055⟩⟩,⟨⟨Z590,Z4465,Z590,Z590⟩,⟨(R u96 Z1456 96),Z5581,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2330,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2330,Z2330⟩,Z3324⟩,⟨⟨Z745,Z4775,Z745,Z745⟩,⟨(R u96 Z1648 96),(R Z5951 u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3832,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1116 u21 21),Z5107,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2004,Z6340,Z2004,Z2004⟩,⟨(R u113 Z2927 113),Z7459,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z392,Z4097,Z392,Z392⟩,⟨Z1327,Z5303,Z1327,Z1327⟩,⟨Z2208,(R Z6698 u125 125),Z2208,Z2208⟩,⟨Z3109,(R (R Z7664 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z638,Z4611,Z638,Z638⟩,⟨(R u32 Z1531 32),Z5724,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3375⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4854,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114),Z6014,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114)⟩,⟨Z2648,(R (R (R Z7234 u21 21) u74 74) u85 85),Z2648,Z2648⟩,Z3613⟩⟩,⟨⟨⟨Z286,Z3864,Z286,Z286⟩,⟨Z1181,(R Z5152 u100 100),Z1181,Z1181⟩,⟨Z2025,Z6444,Z2025,Z2025⟩,⟨Z2985,(R (R Z7489 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z4151 u100 100),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1383 u25 25),(R Z5381 u100 100),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2236,(R (R Z6781 u21 21) u85 85),Z2236,Z2236⟩,⟨Z3181,(R (R (R Z7686 u21 21) u85 85) u125 125),Z3181,Z3181⟩⟩,⟨⟨Z665,Z4699,Z665,Z665⟩,⟨(R u32 Z1573 32),(R Z5779 u100 100),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),(R Z7037 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3425⟩,⟨⟨Z923,(R Z4911 u100 100),Z923,Z923⟩,⟨Z1843,Z6096,Z1843,Z1843⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7306 u125 125),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨Z158,Z3715,Z158,Z158⟩,⟨Z1005,Z5042,Z1005,Z1005⟩,⟨(R Z1920 u97 97),(R (R (R Z6186 u21 21) u74 74) u85 85),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2797,(R Z7382 u125 125),Z2797,Z2797⟩⟩,⟨⟨(R Z325 u3 3),Z3991,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u32 Z1221 32),Z5217,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6486 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3029,(R Z7556 u125 125),Z3029,Z3029⟩⟩,⟨⟨Z557,Z4301,Z557,Z557⟩,⟨(R u32 Z1425 32),Z5537,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z6828 u21 21) u85 85) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7831 u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z720 u74 74),Z4754,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1629 32),Z5837,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3793,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1028,Z5070,Z1028,Z1028⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6284,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R Z2839 u115 115),(R Z7422 u125 125),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z354,Z4069,Z354,Z354⟩,⟨(R u89 Z1292 89),Z5263,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u98 Z2164 98),Z6616,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3078,(R Z7611 u125 125),Z3078,Z3078⟩⟩,⟨⟨(R Z613 u74 74),Z4493,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1476,Z5603,Z1476,Z1476⟩,⟨(R Z2342 u125 125),Z6924,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3328⟩,⟨⟨Z749,Z4798,Z749,Z749⟩,⟨(R u96 Z1652 96),(R Z5964 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R Z7195 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3514⟩⟩,⟨⟨⟨Z249,Z3849,Z249,Z249⟩,⟨Z1133,Z5122,Z1133,Z1133⟩,⟨Z2010,(R (R Z6354 u21 21) u85 85),Z2010,Z2010⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7466,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z404,Z4107,Z404,Z404⟩,⟨(R u89 Z1337 89),Z5309,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2219,Z6717,Z2219,Z2219⟩,⟨Z3120,(R (R Z7669 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨(R Z644 u9 9),Z4637,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1535 32),Z5738,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3393⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4870,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,Z6024,Z1770,Z1770⟩,⟨Z2672,(R Z7257 u74 74),Z2672,Z2672⟩,Z3617⟩⟩,⟨⟨⟨Z290,Z3870,Z290,Z290⟩,⟨(R Z1195 u85 85),Z5164,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2032 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2994 u114 114),(R (R Z7506 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4167,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1394,Z5409,Z1394,Z1394⟩,⟨Z2240,Z6791,Z2240,Z2240⟩,⟨Z3211,Z7772,Z3211,Z3211⟩⟩,⟨⟨Z669,Z4721,Z669,Z669⟩,⟨(R u32 Z1577 32),(R Z5785 u100 100),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),Z7062,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3432⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4916,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1881,Z6106,Z1881,Z1881⟩,⟨(R u118 Z2768 118),(R Z7319 u125 125),(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4931,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1892,Z6134,Z1892,Z1892⟩,⟨(R u118 Z2776 118),(R (R Z7337 u21 21) u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z298,Z3876,Z298,Z298⟩,⟨(R Z1200 u85 85),Z5183,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2048 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2999,Z7531,Z2999,Z2999⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4185,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1400 89),Z5422,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2253 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3235,Z7783,Z3235,Z3235⟩⟩,⟨⟨Z678,Z4736,Z678,Z678⟩,⟨(R u96 Z1600 96),Z5810,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),Z7069,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3439⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3760,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1015,Z5059,Z1015,Z1015⟩,⟨(R Z1948 u54 54),(R Z6212 u74 74),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2816,Z7402,Z2816,Z2816⟩⟩,⟨⟨Z336,Z4043,Z336,Z336⟩,⟨(R u96 Z1238 96),Z5234,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2121,Z6569,Z2121,Z2121⟩,⟨Z3044,(R (R Z7570 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R Z564 u67 67),Z4409,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1440 96),(R Z5550 u100 100),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2313,(R Z6868 u125 125),Z2313,Z2313⟩,Z3317⟩,⟨⟨Z736,Z4759,Z736,Z736⟩,⟨(R u32 Z1640 32),Z5865,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2472 112),Z7146,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3823,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1036,Z5091,Z1036,Z1036⟩,⟨Z1988,(R (R Z6302 u21 21) u85 85),Z1988,Z1988⟩,⟨(R u118 Z2867 118),(R (R Z7430 u21 21) u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z377,Z4079,Z377,Z377⟩,⟨(R u89 (R Z1302 u81 81) 89),(R Z5272 u100 100),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u98 Z2179 98),Z6644,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3092,(R (R Z7656 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z620,Z4535,Z620,Z620⟩,⟨(R (R Z1516 u85 85) u125 125),Z5658,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R Z2347 u125 125),(R (R Z6947 u21 21) u85 85),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3339⟩,⟨⟨Z771,Z4807,Z771,Z771⟩,⟨(R u96 Z1657 96),(R (R Z5983 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z7203 u21 21) u74 74) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3534⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3855,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1142 u85 85),Z5140,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2018,(R (R Z6401 u21 21) u85 85),Z2018,Z2018⟩,⟨Z2965,(R Z7473 u125 125),Z2965,Z2965⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4117,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1351,Z5332,Z1351,Z1351⟩,⟨Z2228,(R Z6749 u74 74),Z2228,Z2228⟩,⟨(R Z3131 u57 57),(R (R Z7675 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z652,Z4669,Z652,Z652⟩,⟨(R u96 Z1556 96),Z5749,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),Z7009,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3412⟩,⟨⟨Z894,Z4893,Z894,Z894⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R Z6053 u21 21) u85 85),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R (R Z2679 u100 100) u115 115),Z7293,(R (R Z2679 u100 100) u115 115),(R (R Z2679 u100 100) u115 115)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3697,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4959,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1897,Z6158,Z1897,Z1897⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R (R Z7342 u21 21) u85 85) u125 125),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z309,Z3880,Z309,Z309⟩,⟨(R u32 Z1209 32),Z5189,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),(R (R Z6477 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,Z7543,Z3018,Z3018⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4205,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1404,Z5473,Z1404,Z1404⟩,⟨(R u48 Z2260 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3260 u125 125),Z7804,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z694,Z4743,Z694,Z694⟩,⟨(R u96 Z1604 96),Z5824,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3446⟩⟩,⟨⟨⟨Z179,Z3764,Z179,Z179⟩,⟨Z1019,(R Z5063 u100 100),Z1019,Z1019⟩,⟨(R u98 Z1955 98),(R (R Z6245 u21 21) u85 85),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2827,Z7408,Z2827,Z2827⟩⟩,⟨⟨Z346,Z4053,Z346,Z346⟩,⟨(R u96 Z1245 96),Z5247,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2134 u97 97),Z6576,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3051 u115 115),(R (R Z7575 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z580,Z4445,Z580,Z580⟩,⟨(R u96 Z1450 96),Z5563,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2318,Z6887,Z2318,Z2318⟩,Z3321⟩,⟨⟨Z740,Z4767,Z740,Z740⟩,⟨(R u96 Z1645 96),Z5872,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R Z7171 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1040,Z5101,Z1040,Z1040⟩,⟨Z1993,Z6320,Z1993,Z1993⟩,⟨(R u118 Z2878 118),Z7453,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z382,Z4091,Z382,Z382⟩,⟨Z1307,Z5297,Z1307,Z1307⟩,⟨Z2203,Z6664,Z2203,Z2203⟩,⟨Z3103,(R (R Z7660 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z632,(R Z4577 u100 100),Z632,Z632⟩,⟨(R u32 Z1522 32),Z5706,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3355⟩,⟨⟨Z777,Z4818,Z777,Z777⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6002,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R (R (R Z7230 u21 21) u74 74) u85 85),Z2645,Z2645⟩,Z3572⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3860,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R Z1169 u21 21),Z5145,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2022,Z6420,Z2022,Z2022⟩,⟨Z2979,Z7486,Z2979,Z2979⟩⟩,⟨⟨Z472,Z4131,Z472,Z472⟩,⟨Z1378,Z5368,Z1378,Z1378⟩,⟨Z2232,Z6765,Z2232,Z2232⟩,⟨Z3177,(R (R Z7683 u21 21) u85 85),Z3177,Z3177⟩⟩,⟨⟨Z659,Z4685,Z659,Z659⟩,⟨(R u96 Z1560 96),(R Z5774 u100 100),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,(R Z7021 u125 125),Z2401,Z2401⟩,Z3418⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4904,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1828,Z6076,Z1828,Z1828⟩,⟨(R u49 Z2693 49),Z7301,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3704,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z992,Z5028,Z992,Z992⟩,⟨Z1911,(R Z6175 u74 74),Z1911,Z1911⟩,⟨Z2789,Z7373,Z2789,Z2789⟩⟩,⟨⟨Z320,Z3973,Z320,Z320⟩,⟨(R u32 Z1216 32),Z5203,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,(R (R Z6482 u21 21) u85 85),Z2083,Z2083⟩,⟨(R (R Z3025 u51 51) u57 57),Z7550,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z545,Z4249,Z545,Z545⟩,⟨(R u32 Z1418 32),Z5507,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2275 112),(R (R Z6825 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7817 u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z706,Z4750,Z706,Z706⟩,⟨(R u96 Z1608 96),Z5833,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3771,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1024,Z5067,Z1024,Z1024⟩,⟨(R u118 Z1960 118),Z6262,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2835 u115 115),Z7415,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z351 u67 67),Z4061,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1284 89),Z5260,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2146,Z6604,Z2146,Z2146⟩,⟨Z3056,Z7605,Z3056,Z3056⟩⟩,⟨⟨Z591,Z4467,Z591,Z591⟩,⟨(R u96 Z1457 96),Z5583,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2332,(R Z6909 u74 74),Z2332,Z2332⟩,Z3325⟩,⟨⟨Z746,Z4779,Z746,Z746⟩,⟨(R u96 Z1649 96),Z5956,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R Z7188 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3842,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5110,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z2006,Z6344,Z2006,Z2006⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7460 u125 125),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z398,Z4101,Z398,Z398⟩,⟨(R Z1329 u25 25),Z5304,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2209,(R Z6708 u125 125),Z2209,Z2209⟩,⟨Z3113,(R (R Z7665 u21 21) u85 85),Z3113,Z3113⟩⟩,⟨⟨(R Z639 u9 9),Z4615,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1532 32),Z5727,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3384⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4863 u100 100),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114),Z6018,(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7235 u21 21) u74 74) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3614⟩⟩,⟨⟨⟨Z287,Z3866,Z287,Z287⟩,⟨Z1191,(R Z5156 u100 100),Z1191,Z1191⟩,⟨Z2027,(R Z6448 u125 125),Z2027,Z2027⟩,⟨Z2988,(R (R Z7503 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4155,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1388 89),Z5389,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2237,Z6784,Z2237,Z2237⟩,⟨(R Z3182 u54 54),(R (R (R Z7687 u21 21) u85 85) u125 125),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z666,Z4705,Z666,Z666⟩,⟨(R u32 Z1574 32),(R Z5780 u100 100),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3427⟩,⟨⟨Z926,Z4912,Z926,Z926⟩,⟨(R Z1844 u34 34),(R Z6100 u125 125),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2719 113),(R (R Z7308 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨Z159,Z3733,Z159,Z159⟩,⟨Z1011,Z5046,Z1011,Z1011⟩,⟨(R Z1922 u97 97),(R (R (R Z6188 u21 21) u74 74) u85 85),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2807,(R Z7394 u125 125),Z2807,Z2807⟩⟩,⟨⟨Z329,Z4007,Z329,Z329⟩,⟨(R u96 Z1229 96),Z5221,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6488 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3031,(R Z7563 u125 125),Z3031,Z3031⟩⟩,⟨⟨(R Z559 u67 67),Z4309,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1426 32),Z5541,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,Z6848,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7832 u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z721,Z4755,Z721,Z721⟩,⟨(R u32 Z1632 32),Z5849,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2462 48),(R (R (R Z7117 u21 21) u85 85) u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3465⟩⟩,⟨⟨⟨Z194,Z3794,Z194,Z194⟩,⟨Z1029,Z5071,Z1029,Z1029⟩,⟨(R u98 Z1968 98),Z6286,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2840,(R (R Z7425 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z356,Z4071,Z356,Z356⟩,⟨(R u89 Z1293 89),Z5264,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u98 Z2167 98),Z6620,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3080,(R Z7617 u125 125),Z3080,Z3080⟩⟩,⟨⟨(R Z614 u74 74),Z4501,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1482,Z5624,Z1482,Z1482⟩,⟨Z2343,Z6932,Z2343,Z2343⟩,Z3331⟩,⟨⟨Z761,Z4799,Z761,Z761⟩,⟨(R u96 Z1653 96),Z5966,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R Z7196 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3515⟩⟩,⟨⟨⟨Z261,Z3850,Z261,Z261⟩,⟨(R u118 Z1134 118),Z5127,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2014,(R (R Z6355 u21 21) u85 85),Z2014,Z2014⟩,⟨Z2946,(R Z7467 u125 125),Z2946,Z2946⟩⟩,⟨⟨Z405,Z4109,Z405,Z405⟩,⟨(R u89 Z1338 89),Z5311,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2223,(R (R Z6719 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3121,(R (R Z7670 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z645,Z4639,Z645,Z645⟩,⟨(R u96 Z1546 96),Z5743,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4873,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6026 u125 125),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R Z7264 u74 74) u125 125),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,Z3618⟩⟩,⟨⟨⟨Z293,Z3871,Z293,Z293⟩,⟨(R Z1196 u85 85),Z5166,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2035 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2995,(R (R Z7508 u21 21) u85 85),Z2995,Z2995⟩⟩,⟨⟨Z512,Z4169,Z512,Z512⟩,⟨Z1395,Z5411,Z1395,Z1395⟩,⟨Z2241,(R Z6792 u125 125),Z2241,Z2241⟩,⟨Z3222,Z7773,Z3222,Z3222⟩⟩,⟨⟨Z670,Z4725,Z670,Z670⟩,⟨(R u32 Z1578 32),(R Z5786 u100 100),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),Z7064,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3433⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4919,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1885,Z6112,Z1885,Z1885⟩,⟨(R u118 Z2769 118),(R (R Z7320 u21 21) u85 85),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z4932,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1893,Z6138,Z1893,Z1893⟩,⟨(R u118 Z2780 118),(R (R Z7339 u21 21) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z299,Z3877,Z299,Z299⟩,⟨Z1201,Z5184,Z1201,Z1201⟩,⟨(R u48 Z2050 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3005,Z7537,Z3005,Z3005⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4187,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1401 89),Z5430,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2254 48),Z6809,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3236,Z7799,Z3236,Z3236⟩⟩,⟨⟨Z679,Z4738,Z679,Z679⟩,⟨(R u96 Z1601 96),Z5813,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3761,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1016,Z5060,Z1016,Z1016⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z6224 u74 74),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2821,Z7403,Z2821,Z2821⟩⟩,⟨⟨Z340,Z4047,Z340,Z340⟩,⟨(R u96 Z1241 96),Z5236,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2122,Z6570,Z2122,Z2122⟩,⟨(R Z3046 u115 115),(R (R Z7571 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z565,Z4411,Z565,Z565⟩,⟨(R u96 Z1444 96),Z5558,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,(R Z6873 u125 125),Z2314,Z2314⟩,Z3318⟩,⟨⟨Z737,Z4760,Z737,Z737⟩,⟨(R u32 Z1642 32),Z5867,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),Z7150,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3826,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1037,Z5094,Z1037,Z1037⟩,⟨Z1989,(R (R Z6304 u21 21) u85 85),Z1989,Z1989⟩,⟨(R u118 Z2869 118),(R (R Z7431 u21 21) u85 85),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z378,(R Z4081 u100 100),Z378,Z378⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5277,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R Z2185 u74 74),Z6646,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3099,(R (R Z7657 u21 21) u85 85),Z3099,Z3099⟩⟩,⟨⟨Z621,Z4541,Z621,Z621⟩,⟨Z1519,(R Z5671 u100 100),Z1519,Z1519⟩,⟨(R u48 Z2349 48),Z6951,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3341⟩,⟨⟨Z773,Z4810,Z773,Z773⟩,⟨(R u96 Z1658 96),(R (R Z5984 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2515 113),(R Z7207 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3536⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3856,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1148,Z5141,Z1148,Z1148⟩,⟨Z2019,(R (R Z6402 u21 21) u85 85),Z2019,Z2019⟩,⟨(R (R Z2970 u50 50) u57 57),Z7476,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1359 u74 74),Z5336,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2229,(R (R (R Z6752 u21 21) u74 74) u85 85),Z2229,Z2229⟩,⟨Z3158,(R (R Z7676 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z654,Z4671,Z654,Z654⟩,⟨(R u96 Z1557 96),(R Z5764 u100 100),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),Z7013,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3413⟩,⟨⟨(R Z905 u50 50),Z4900,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R Z6054 u21 21) u85 85),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R (R Z2680 u100 100) u114 114),(R (R Z7295 u21 21) u85 85),(R (R Z2680 u100 100) u114 114),(R (R Z2680 u100 100) u114 114)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3699,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4965,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1899,(R Z6166 u125 125),Z1899,Z1899⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7362,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z310,Z3881,Z310,Z310⟩,⟨(R u32 Z1210 32),Z5191,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7544,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z539,Z4229,Z539,Z539⟩,⟨Z1406,Z5494,Z1406,Z1406⟩,⟨(R u48 Z2261 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3261 u125 125),Z7806,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z695,Z4744,Z695,Z695⟩,⟨(R u96 Z1605 96),Z5827,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3447⟩⟩,⟨⟨⟨Z181,Z3765,Z181,Z181⟩,⟨Z1021,Z5064,Z1021,Z1021⟩,⟨(R u118 (R u98 Z1956 98) 118),(R (R Z6246 u21 21) u85 85),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2829,Z7409,Z2829,Z2829⟩⟩,⟨⟨(R Z347 u67 67),Z4055,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1247 96),Z5253,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2135 u97 97),Z6586,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3052,(R (R Z7576 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z586,Z4449,Z586,Z586⟩,⟨(R u96 Z1451 96),Z5577,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2326,Z6888,Z2326,Z2326⟩,Z3322⟩,⟨⟨Z741,Z4769,Z741,Z741⟩,⟨(R u96 Z1646 96),Z5879,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),(R Z7172 u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1041,Z5104,Z1041,Z1041⟩,⟨Z1996,Z6324,Z1996,Z1996⟩,⟨Z2891,Z7454,Z2891,Z2891⟩⟩,⟨⟨Z385,Z4093,Z385,Z385⟩,⟨Z1321,Z5298,Z1321,Z1321⟩,⟨Z2204,Z6668,Z2204,Z2204⟩,⟨Z3104,(R (R Z7661 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨Z633,(R Z4585 u100 100),Z633,Z633⟩,⟨(R u32 Z1523 32),(R Z5712 u100 100),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),Z6965,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3357⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4837,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1756 98),Z6004,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2646,(R (R (R Z7231 u21 21) u74 74) u85 85),Z2646,Z2646⟩,Z3574⟩⟩,⟨⟨⟨Z276,Z3861,Z276,Z276⟩,⟨(R Z1174 u21 21),Z5146,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2023,Z6424,Z2023,Z2023⟩,⟨Z2982,(R Z7487 u125 125),Z2982,Z2982⟩⟩,⟨⟨Z475,Z4141,Z475,Z475⟩,⟨Z1380,(R Z5374 u100 100),Z1380,Z1380⟩,⟨Z2233,(R (R Z6767 u21 21) u85 85),Z2233,Z2233⟩,⟨(R Z3179 u54 54),(R (R (R Z7684 u21 21) u85 85) u125 125),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z660,Z4689,Z660,Z660⟩,⟨(R u96 Z1561 96),(R Z5777 u100 100),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),(R Z7035 u125 125),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3422⟩,⟨⟨Z920,Z4906,Z920,Z920⟩,⟨(R Z1839 u34 34),Z6080,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u49 Z2698 49),Z7304,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3706,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z993,Z5030,Z993,Z993⟩,⟨(R Z1918 u97 97),(R Z6176 u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2795,Z7375,Z2795,Z2795⟩⟩,⟨⟨(R Z322 u3 3),Z3975,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1218 32),Z5211,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2105 u9 9),(R (R Z6484 u21 21) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3026,(R Z7551 u125 125),Z3026,Z3026⟩⟩,⟨⟨Z548,Z4251,Z548,Z548⟩,⟨(R u32 Z1419 32),Z5508,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7822 u125 125),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z718 u74 74),Z4751,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1627 32),Z5834,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2457 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3773,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1025,Z5068,Z1025,Z1025⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6266,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R Z2836 u115 115),Z7416,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z4063,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1287 89),Z5261,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2157 u34 34),Z6608,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3075,Z7606,Z3075,Z3075⟩⟩,⟨⟨Z600,Z4469,Z600,Z600⟩,⟨(R u96 Z1458 96),Z5585,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2334,Z6918,Z2334,Z2334⟩,Z3326⟩,⟨⟨Z747,Z4783,Z747,Z747⟩,⟨(R u96 Z1650 96),Z5958,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3508⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3847,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5114,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2007,(R Z6348 u125 125),Z2007,Z2007⟩,⟨(R u113 Z2933 113),Z7461,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z401,Z4103,Z401,Z401⟩,⟨(R Z1330 u25 25),Z5305,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2217,(R Z6710 u125 125),Z2217,Z2217⟩,⟨Z3115,(R (R (R Z7666 u21 21) u85 85) u125 125),Z3115,Z3115⟩⟩,⟨⟨(R Z640 u9 9),Z4619,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1533 32),Z5728,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3385⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4867 u100 100),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z6020,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7236 u21 21) u74 74) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3615⟩⟩,⟨⟨⟨Z288,Z3868,Z288,Z288⟩,⟨Z1192,Z5157,Z1192,Z1192⟩,⟨Z2028,(R (R Z6457 u21 21) u85 85),Z2028,Z2028⟩,⟨Z2991,(R (R Z7504 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R Z482 u9 9),Z4161,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u89 Z1389 89),Z5393,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2238,Z6787,Z2238,Z2238⟩,⟨(R Z3184 u54 54),Z7769,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z667,Z4711,Z667,Z667⟩,⟨(R u32 Z1575 32),(R Z5781 u100 100),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),(R Z7051 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3428⟩,⟨⟨(R Z930 u81 81),Z4913,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1871,(R Z6102 u74 74),Z1871,Z1871⟩,⟨(R u118 Z2763 118),Z7311,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨Z160,Z3756,Z160,Z160⟩,⟨Z1012,Z5053,Z1012,Z1012⟩,⟨(R Z1923 u97 97),(R Z6198 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2809 u51 51),Z7395,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z330,Z4015,Z330,Z330⟩,⟨(R u96 Z1232 96),Z5224,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,(R (R (R Z6489 u21 21) u85 85) u125 125),Z2110,Z2110⟩,⟨Z3032,(R Z7565 u125 125),Z3032,Z3032⟩⟩,⟨⟨(R Z560 u67 67),Z4335,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1430 32),(R Z5543 u100 100),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2305,Z6856,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7850 u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z723 u74 74),Z4756,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1633 32),Z5851,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2465 48),Z7139,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1030,Z5072,Z1030,Z1030⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6288,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R Z2864 u54 54),(R (R Z7426 u21 21) u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z357,Z4073,Z357,Z357⟩,⟨(R u89 Z1296 89),Z5265,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2168,Z6624,Z2168,Z2168⟩,⟨Z3082,(R (R Z7652 u21 21) u85 85),Z3082,Z3082⟩⟩,⟨⟨Z616,Z4503,Z616,Z616⟩,⟨(R (R Z1487 u21 21) u25 25),Z5638,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R Z2344 u125 125),Z6933,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3333⟩,⟨⟨Z762,Z4801,Z762,Z762⟩,⟨(R u96 Z1654 96),Z5980,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R Z7199 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3528⟩⟩,⟨⟨⟨Z262,Z3852,Z262,Z262⟩,⟨Z1138,Z5133,Z1138,Z1138⟩,⟨Z2015,(R (R Z6356 u21 21) u85 85),Z2015,Z2015⟩,⟨Z2958,Z7468,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z443 65),Z4111,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1340 89),Z5312,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2224,Z6723,Z2224,Z2224⟩,⟨(R Z3126 u57 57),(R (R Z7671 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z647,Z4645,Z647,Z647⟩,⟨(R u96 Z1547 96),Z5744,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4875,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6034 u74 74),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7265 u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3619⟩⟩,⟨⟨⟨Z294,Z3873,Z294,Z294⟩,⟨(R Z1197 u85 85),Z5167,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2039 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2996 u114 114),(R (R Z7509 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z518,Z4171,Z518,Z518⟩,⟨(R u89 Z1397 89),Z5412,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2242,(R (R Z6794 u21 21) u85 85),Z2242,Z2242⟩,⟨Z3228,Z7774,Z3228,Z3228⟩⟩,⟨⟨Z671,Z4727,Z671,Z671⟩,⟨(R u32 Z1580 32),(R Z5787 u100 100),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2411 48),Z7065,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3434⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4920,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1886,(R (R Z6121 u21 21) u85 85),Z1886,Z1886⟩,⟨(R u118 Z2770 118),(R (R Z7334 u21 21) u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29987 ok29987)
