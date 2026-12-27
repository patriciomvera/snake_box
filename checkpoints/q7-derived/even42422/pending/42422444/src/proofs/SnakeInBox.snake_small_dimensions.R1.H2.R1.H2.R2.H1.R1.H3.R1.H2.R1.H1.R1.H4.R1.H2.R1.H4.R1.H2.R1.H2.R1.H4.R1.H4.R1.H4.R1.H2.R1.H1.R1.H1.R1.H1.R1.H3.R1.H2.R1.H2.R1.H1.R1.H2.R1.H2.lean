import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39620 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 3178861) (lf 8560090981101837107236) (lf 1204359)) (node (lf 15906218125) (lf 8855220868584682405918) (lf 15906218125) (lf 15906218125)) (node (lf 119860593524939) (lf 1157503178686709768) (lf 119860593524939) (lf 119860593524939)) (node (lf 876619) (lf 9395421196) (lf 876619) (lf 876619))) (node (node (lf 113811198713999) (lf 8043618164838932889616) (lf 8707809069770579001418) (lf 113811198713999)) (node (lf 11363464596172608782372) (lf 9150485872852442087464) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 185823505580115) (lf 17248600134) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982863572) (lf 7748326143371455447054) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 120409073885339) (lf 6715398552731947221016) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001394393243) (lf 9372080992216517935150) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 1157540564901183538) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 127554355527716) (lf 2105473) (lf 2105473))) (node (node (lf 161631833489447) (lf 7526983236581629083676) (lf 161631833489447) (lf 161631833489447)) (node (lf 1548465) (lf 9372062984415078187066) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 97865662087176) (lf 14967038159) (lf 14967038159)) (node (lf 3440941) (lf 1098969576328445974) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4899151881) (lf 3252619) (lf 9224317882944665042980) (lf 4899151881)) (node (lf 12819226791) (lf 8043618172535514284062) (lf 12819226791) (lf 12819226791)) (node (lf 15906513101) (lf 1157554855733985288) (lf 15906513101) (lf 15906513101)) (node (lf 138554573168812) (lf 945832893064855564) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 82209907356971112272592904) (lf 5829873772398985314328) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1098981675520925860) (lf 9372062974519473537064) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327403610195) (lf 141299189956630) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955257345633878072) (lf 9002758783581515202574) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280076) (lf 9150395792063801491480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 8043618185729653817398) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 1126008769299300422) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 129754318340146) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 8043564128240474112028) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9371927886321861476428) (lf 1630279) (lf 1630279)) (node (lf 1827025) (lf 6125012661583527231496) (lf 1827025) (lf 1827025)) (node (lf 3440961) (lf 1099005860212703254) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900812294652559497) (lf 3375485) (lf 8707773021182350671910) (lf 900812294652559497)) (node (lf 11879686313) (lf 8043744273325080887326) (lf 11879686313) (lf 11879686313)) (node (lf 114912858267791) (lf 1157554856002420748) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386739964330030) (lf 7305712370893166362636) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 115460667555987) (lf 6862900447727854010392) (lf 115460667555987) (lf 115460667555987)) (node (lf 104465887019174) (lf 9297969756748374245422) (lf 104465887019174) (lf 104465887019174)) (node (lf 52232641470487) (lf 1157533966220705818) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067229371) (lf 9002920913168100835342) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 86441664369572614550798358) (lf 9150422813661565763608) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 9150548930943806783542) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 1157562558757945448) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 134154512400466) (lf 3293463) (lf 3293463))) (node (node (lf 128104447402121) (lf 8043681221830785957916) (lf 128104447402121) (lf 128104447402121)) (node (lf 963883583378350214) (lf 9372062995410194464846) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15638257863) (lf 6567788562548890320904) (lf 15638257863) (lf 15638257863)) (node (lf 3244363) (lf 9002758790178584969242) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112161729937549) (lf 6715326490739862650896) (lf 8707773027779420438578) (lf 112161729937549)) (node (lf 133603213615283) (lf 9150395800859894513704) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436416017) (lf 1157554856136638478) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 91268994875406) (lf 16309182643) (lf 16309182643))) (node (node (lf 118757994471560) (lf 7379454317788934766616) (lf 118757994471560) (lf 118757994471560)) (node (lf 16711622837) (lf 8855364992568851546158) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 801732003941990438) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 16778215446) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319065) (lf 9298086838244058185752) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 9371864826031473524794) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 9002641686692668473352) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 1125984577425457174) (lf 3359007) (lf 3359007))) (node (node (lf 1523884) (lf 9372080982320913285148) (lf 1523884) (lf 1523884)) (node (lf 15638077641) (lf 9150666044325327929434) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 8560199052099731406856) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391835) (lf 9224317877447106904090) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 303117) (lf 3244399) (lf 7453376408669798318116) (lf 303117)) (node (lf 130303739076749) (lf 8043591150937750011934) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 141296371154952) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 97865930522636) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 7896134284241535614992) (lf 8707908153360427843666) (lf 113811198828687)) (node (lf 101716973740197) (lf 7896134297435675148328) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211795902611) (lf 17248698450) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982617780) (lf 6125057700878335901710) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120409073868947) (lf 7600842268271616311320) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325083) (lf 8043618184630142189620) (lf 12819325083) (lf 12819325083)) (node (lf 52232909905995) (lf 1157554858552557618) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056881) (lf 97867675353126) (lf 1056881) (lf 1056881))) (node (node (lf 127005338443943) (lf 8043492070646436053020) (lf 127005338443943) (lf 127005338443943)) (node (lf 1515681) (lf 9150512912042392404040) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 127552476479496) (lf 14966972575) (lf 14966972575)) (node (lf 3195187) (lf 945853783786012694) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 9224434976534976888868) (lf 40134926082057)) (node (lf 3288719405) (lf 9371783745845017919518) (lf 3288719405) (lf 3288719405)) (node (lf 15906480269) (lf 1157562552315494408) (lf 15906480269) (lf 15906480269)) (node (lf 8523751531) (lf 6567734521552385032204) (lf 8523751531) (lf 8523751531))) (node (node (lf 79724190736521) (lf 6715317487938654404632) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691405351) (lf 9371846803936382615596) (lf 3691405351) (lf 3691405351)) (node (lf 1531287651155116117) (lf 115459526115350) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1153058409375531192) (lf 7748434229762512535566) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8117414157133615939724) (lf 7527091320773662916632) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 9150485880549023481910) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 1157554860163170378) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 115462009143366) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241161) (lf 7896026204447548293148) (lf 57727112241161) (lf 57727112241161)) (node (lf 179226167328839) (lf 9372081008709192351820) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810641) (lf 8559982879317617229832) (lf 1810641) (lf 1810641)) (node (lf 3547567) (lf 6567779565245240213530) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5167521805) (lf 3473789) (lf 8707809049979369701414) (lf 5167521805)) (node (lf 16174686377) (lf 9298140884738121613342) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 10805690382) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722499121) (lf 9002812825677532119052) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 47832447049751) (lf 7822131139562495524888) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639543) (lf 7896026214343152943150) (lf 8120639543) (lf 8120639543)) (node (lf 6376054807) (lf 1157554856941944858) (lf 6376054807) (lf 6376054807)) (node (lf 1144052860663513306) (lf 9224416950041839468558) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 855771900802187406) (lf 7822320290746845429784) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8523341883) (lf 9150566945342316298294) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 1157562559563251828) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 137454523727976) (lf 3473689) (lf 3473689))) (node (node (lf 128104447385737) (lf 8043708243428550230044) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 9372026969911710318676) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9002758780282980319240) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 8560090975604278968346) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1171471) (lf 7600770206279531741200) (lf 9224317890641246437426) (lf 1171471)) (node (lf 133602945163411) (lf 8043600163634562908200) (lf 133602945163411) (lf 133602945163411)) (node (lf 16174948559) (lf 1318934) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 115458251046926) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 7895963151853741735960) (lf 1269787) (lf 1269787)) (node (lf 9150418326558640242840) (lf 9150539919346505515054) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 1157536166049300518) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345131228) (lf 108861986488346) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3557105701) (lf 9371909843336049639448) (lf 3557105701) (lf 3557105701)) (node (lf 17114325151) (lf 8043735281518988918842) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 5682236760618164142088) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 909817289648668694) (lf 3162407) (lf 3162407))) (node (node (lf 11068316686594672459788) (lf 6715371534432717832222) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15638012041) (lf 9372081016405773746266) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803241) (lf 8707809033486695284744) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473761) (lf 9003074042152501477402) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 11208351879) (lf 3441009) (lf 7748542328248197529636) (lf 11208351879)) (node (lf 3288719399) (lf 8043600158137004769310) (lf 3288719399) (lf 3288719399)) (node (lf 14027432139) (lf 801729253485199368) (lf 14027432139) (lf 14027432139)) (node (lf 13429788193594314407980) (lf 127552744914956) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927837191354318991) (lf 9371900831738748370960) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702322573477) (lf 8855401018067335692328) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953375891) (lf 17248977012) (lf 120410953375891) (lf 120410953375891)) (node (lf 8523538487) (lf 7748371179367729233934) (lf 8523538487) (lf 8523538487))) (node (node (lf 981886983818403986) (lf 9150368770466037219352) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856947) (lf 9150512901047276126260) (lf 16845856947) (lf 16845856947)) (node (lf 67626072629275) (lf 1157536168196784198) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105585) (lf 127554489745446) (lf 2105585) (lf 2105585))) (node (node (lf 100617059360903) (lf 9371657643955939688476) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105505) (lf 9371927884122838220872) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 693629111150755848) (lf 761937) (lf 761937)) (node (lf 3391797) (lf 909835981346619414) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261111943) (lf 3506553) (lf 8560090982201348735014) (lf 110512261111943)) (node (lf 7583703085) (lf 8043699237328807100446) (lf 7583703085) (lf 7583703085)) (node (lf 5302214727) (lf 17248124940) (lf 5302214727) (lf 5302214727)) (node (lf 8523751471) (lf 7305649320498383061004) (lf 8523751471) (lf 8523751471))) (node (node (lf 6493974569610265067656) (lf 7895909108658213191704) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93694038668630720082395158) (lf 9371900847131911159852) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206611) (lf 129753177489430) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827377979451) (lf 7453376396575170412558) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 34636696870935) (lf 8043600154838469885976) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107373) (lf 7896134305132256542774) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 1062964971585765458) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375377) (lf 137452242026566) (lf 3375377) (lf 3375377))) (node (node (lf 97318121824421) (lf 7379535384781250838556) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023060679) (lf 9298122896727891165262) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105561) (lf 6125057697579801018376) (lf 2105561) (lf 2105561)) (node (lf 3260743) (lf 8560027925209495666714) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5167620109) (lf 7600743184681767469072) (lf 9224471006431507546150) (lf 5167620109)) (node (lf 1378133375436881971) (lf 9298275992726942973982) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 999913480378728590) (lf 1157515273717448718) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153054011597390000) (lf 8560199054298754662412) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1252047979033116695) (lf 9150296712871999160344) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639529) (lf 8043618181331607306286) (lf 8120639529) (lf 8120639529)) (node (lf 999917878962176198) (lf 909817289648668705) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1144052310303523002) (lf 11140382742) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 999903581619609742) (lf 9150485864056349065240) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4228243487) (lf 9298239977124063477814) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 5682227753418909384712) (lf 6241755165) (lf 6241755165)) (node (lf 3244315) (lf 738675003700232214) (lf 3244315) (lf 3244315))) (node (node (lf 8560081976655523119240) (lf 8043744272225569259548) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12101532535098593320968) (lf 9150566962934502342742) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66527500509225) (lf 7748434226463977652232) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227987) (lf 7453376403172240179226) (lf 3227987) (lf 3227987)))) (node (node (node (lf 43433863667727) (lf 9371657637358869921808) (lf 8707773038774536716358) (lf 43433863667727)) (node (lf 1089971177462849682) (lf 7379535391378320605224) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14027432081) (lf 11007172644) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 137448483930126) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 50031738740763) (lf 9297915701458217795608) (lf 50031738740763) (lf 50031738740763)) (node (lf 67623924949019) (lf 9150548926545760272430) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384969) (lf 1062940782329954342) (lf 14564384969) (lf 14564384969)) (node (lf 9445872510601273245884) (lf 129752707727386) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11544101029) (lf 9372080980121890029592) (lf 11544101029) (lf 11544101029)) (node (lf 1056825) (lf 9371909862027747311674) (lf 1056825) (lf 1056825)) (node (lf 6376087583) (lf 7305550239107557474312) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 1098968476816801814) (lf 3309863) (lf 3309863))) (node (node (lf 11879686309) (lf 8043537107742221467678) (lf 11879686309) (lf 11879686309)) (node (lf 58829979623499) (lf 9372081032898448162936) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465768) (lf 9003056017858387312648) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3162467) (lf 7305658340891777351716) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1122313) (lf 3539313) (lf 9224281854147646013476) (lf 1122313)) (node (lf 11142112670088899641358) (lf 7527109338470707314718) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13758980237) (lf 1157536164036034568) (lf 13758980237) (lf 13758980237)) (node (lf 139104396091565) (lf 693631310174011404) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854089) (lf 9372026932528314974224) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424759972) (lf 9371927866530652176424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089988771796639890) (lf 141298250317846) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 205617130815542) (lf 9224110705267177717774) (lf 205617130815542) (lf 205617130815542))) (node (node (lf 51129237069837) (lf 7379508360984463310872) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 9372026952319524274228) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 1157552660871446598) (lf 138003542139091) (lf 138003542139091)) (node (lf 3285391) (lf 108863597101106) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981531660455) (lf 6862963500321660567580) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14228750536) (lf 9372081006510169096264) (lf 14228750536) (lf 14228750536)) (node (lf 1056849) (lf 1044909887320145928) (lf 1056849) (lf 1056849)) (node (lf 3391803) (lf 1062960569982205974) (lf 3391803) (lf 3391803)))) (node (node (node (lf 756688309946753158) (lf 3219847) (lf 8707755006783841157158) (lf 756688309946753158)) (node (lf 11879702701) (lf 9150512888952648220702) (lf 11879702701) (lf 11879702701)) (node (lf 5302181903) (lf 1157533965281181708) (lf 5302181903) (lf 5302181903)) (node (lf 8523472943) (lf 7453232280287582666764) (lf 8523472943) (lf 8523472943))) (node (node (lf 7674638256168252833928) (lf 6346391613663047041048) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 855785096552530086) (lf 9372062976718496792620) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1098999269854716114) (lf 141304022384662) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13946306041455445884986) (lf 9224263827654508593166) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 52231030431771) (lf 7379535382582227583000) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058205) (lf 8855392018564662329398) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 1157562557281550418) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490065) (lf 134153975529546) (lf 3490065) (lf 3490065))) (node (node (lf 97318121824393) (lf 8855274910680699322396) (lf 97318121824393) (lf 97318121824393)) (node (lf 118211393151111) (lf 9150666037728258162766) (lf 118211393151111) (lf 118211393151111)) (node (lf 9445732885817342951584) (lf 7748371176069194350600) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457353) (lf 6567788572444494970906) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112711552868493) (lf 6862891436130552741904) (lf 9002902918560800620594) (lf 112711552868493)) (node (lf 102816619602099) (lf 8855220874082240544808) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 1157533965415399438) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 9224434963340837355532) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107210760) (lf 6420223625954293252120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 9371846805035894243374) (lf 12416639129) (lf 12416639129)) (node (lf 122060287959238) (lf 1157554857613033508) (lf 122060287959238) (lf 122060287959238)) (node (lf 68727329366077) (lf 14093533206) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270361) (lf 7822347312344609701912) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 9372080996614564446262) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 7453115184498247565320) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 909811792090447894) (lf 3391773) (lf 3391773))) (node (node (lf 12550791341) (lf 9298140883638609985564) (lf 12550791341) (lf 12550791341)) (node (lf 13490512009) (lf 9372026971011221946454) (lf 13490512009) (lf 13490512009)) (node (lf 1621361843598065704) (lf 7453376393276635529224) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391829) (lf 9224263834251578359834) (lf 3391829) (lf 3391829)))) (node (node (node (lf 96216999387271) (lf 8855220860888101011472) (lf 9002956972751445442630) (lf 96216999387271)) (node (lf 31339638579237) (lf 9371783751342576058408) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 17248337958) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 6051225688587089690638) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102815008792731) (lf 7600833261072361553944) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107379) (lf 9298239972726016966702) (lf 12685107379) (lf 12685107379)) (node (lf 16711885013) (lf 1157562554328760358) (lf 16711885013) (lf 16711885013)) (node (lf 140754603163870) (lf 97867541135396) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 30239724216359) (lf 6641539521041959993372) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564849) (lf 9371927876426256826426) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 9126985736) (lf 14967070935) (lf 14967070935)) (node (lf 3457321) (lf 909818389160312854) (lf 3457321) (lf 3457321))) (node (node (lf 11611185293) (lf 6862972508620426952734) (lf 11611185293) (lf 11611185293)) (node (lf 1486246157188956235) (lf 134151224172660) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 893035) (lf 6051171644292049518604) (lf 893035) (lf 893035)) (node (lf 3309923) (lf 9224119724561060380708) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 1196166) (lf 3244397) (lf 8707664933691781955620) (lf 1196166)) (node (lf 130304007577765) (lf 9371729702649489375262) (lf 130304007577765) (lf 130304007577765)) (node (lf 13826097355) (lf 10805641224) (lf 13826097355) (lf 13826097355)) (node (lf 8255266891) (lf 84671790792716) (lf 8255266891) (lf 8255266891))) (node (node (lf 96217938911367) (lf 8043681215233716191248) (lf 9224317903835385970762) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 9298059825442386935848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 185823505596499) (lf 13557309514) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982863540) (lf 8559982882616152113166) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 102815008776339) (lf 6862972505321892069400) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325107) (lf 7896026217641687826484) (lf 12819325107) (lf 12819325107)) (node (lf 1794139) (lf 1044932980890206258) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 129753378816036) (lf 1056895) (lf 1056895))) (node (node (lf 161631833538599) (lf 7600770212876601507868) (lf 161631833538599) (lf 161631833538599)) (node (lf 1548449) (lf 9372080998813587701818) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 108860778528776) (lf 17114587351) (lf 17114587351)) (node (lf 3457325) (lf 1125991174495322134) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899282953) (lf 3277175) (lf 8707908128071660404772) (lf 4899282953)) (node (lf 11745419407) (lf 8855274911780210950174) (lf 11745419407) (lf 11745419407)) (node (lf 14027432077) (lf 1098966828892192776) (lf 14027432077) (lf 14027432077)) (node (lf 131957301805228) (lf 1098955282677153804) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 82209907429036952849072140) (lf 6198808653873847435288) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 9372080988917983051816) (lf 1499191) (lf 1499191)) (node (lf 64327672045651) (lf 108862456250390) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641238745) (lf 9224119712466432475150) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164998020239958028) (lf 9371756720948718764056) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094074925) (lf 9297996782744185028662) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 1157562556476244038) (lf 138003676356819) (lf 138003676356819)) (node (lf 3482023) (lf 134152364916786) (lf 3482023) (lf 3482023))) (node (node (lf 22542605918217) (lf 6862999529118679597084) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468220762757857351) (lf 9372026965513663807564) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 6567734519353361776648) (lf 2105567) (lf 2105567)) (node (lf 3473729) (lf 1126029657402867734) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155085) (lf 3391869) (lf 9002920926362240368678) (lf 1155085)) (node (lf 11879686289) (lf 9371909846634584522782) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 1157559254048997388) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194665) (lf 7453286323483111211020) (lf 7584194665) (lf 7584194665))) (node (node (lf 30238650343447) (lf 7379409281792660979736) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 9371756733043346669614) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 1157536165243994138) (lf 5839151175) (lf 5839151175)) (node (lf 139105067032763) (lf 9224281842053018107918) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798350) (lf 9297996766251510611992) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564735) (lf 9298122883533751631926) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 1157559260491448428) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 137453047332946) (lf 3326231) (lf 3326231))) (node (node (lf 97318121808009) (lf 9371846795140289593372) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035941177416278150) (lf 9372081009808703979598) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638257831) (lf 7453232278088559411208) (lf 15638257831) (lf 15638257831)) (node (lf 3260747) (lf 9224119719063502241818) (lf 3260747) (lf 3260747)))) (node (node (node (lf 918828892453732493) (lf 6862900443329807499280) (lf 9002920932959310135346) (lf 918828892453732493)) (node (lf 133602810945683) (lf 7379517376979811090472) (lf 133602810945683) (lf 133602810945683)) (node (lf 7583965201) (lf 1157559254183215118) (lf 7583965201) (lf 7583965201)) (node (lf 1126034063570387122) (lf 97866064740366) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 118759605141657) (lf 7527028270378879615000) (lf 118759605141657) (lf 118759605141657)) (node (lf 12416524441) (lf 9150512897748741242926) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 1157522971909570598) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 90170288537626) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319057) (lf 9371873814539030609944) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 7896134307331279798330) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 9224002615577585745928) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 747687700647411734) (lf 3408159) (lf 3408159))) (node (node (lf 1523886) (lf 6346436652957855711262) (lf 1523886) (lf 1523886)) (node (lf 14027399305) (lf 9298239996915272777818) (lf 14027399305) (lf 14027399305)) (node (lf 136904835915945) (lf 8707773004689676255240) (lf 136904835915945) (lf 136904835915945)) (node (lf 3318163) (lf 8707908122574102265882) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9597689991) (lf 3285391) (lf 7748524313849688014884) (lf 9597689991)) (node (lf 130304812884109) (lf 6863008537417445982238) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710733) (lf 725164211529007112) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 108861046964236) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908614) (lf 8043708236831480463376) (lf 9224416987425234813010) (lf 783713206245908614)) (node (lf 134702591025331) (lf 8855364989270316662824) (lf 134702591025331) (lf 134702591025331)) (node (lf 133605361361107) (lf 17248878696) (lf 133605361361107) (lf 133605361361107)) (node (lf 8523817047) (lf 6567779558648170446862) (lf 8523817047) (lf 8523817047))) (node (node (lf 837756402579759250) (lf 7822203197156533583896) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845889723) (lf 9150485879449511854132) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694859) (lf 1157559256599134258) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105599) (lf 108862791794726) (lf 2105599) (lf 2105599))) (node (node (lf 100616656707719) (lf 8855148809891132719132) (lf 100616656707719) (lf 100616656707719)) (node (lf 2105529) (lf 8855401035659521736776) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 129751499767816) (lf 17114587295) (lf 17114587295)) (node (lf 3277107) (lf 1044932977064558614) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 7305712385186817523750) (lf 92918464454791)) (node (lf 3288719377) (lf 8043681222930297585694) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 1157503178955145228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584178255) (lf 7748326142271943819276) (lf 7584178255) (lf 7584178255))) (node (node (lf 114908697059469) (lf 6862891440528599253016) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691405335) (lf 9371864818334892130348) (lf 3691405335) (lf 3691405335)) (node (lf 14564368595) (lf 141301337702422) (lf 14564368595) (lf 14564368595)) (node (lf 9445854496202495295672) (lf 8560090969007209201678) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 990895282853224588) (lf 7600878297068635340824) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8389107757) (lf 9371846809433940754486) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 1157559258209747018) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211535) (lf 127556637229126) (lf 3211535) (lf 3211535))) (node (node (lf 57727112224777) (lf 8043600157037493141532) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393167559) (lf 8043744299713359953998) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 8707556831907562078216) (lf 2105565) (lf 2105565)) (node (lf 3162439) (lf 7305649328194964455450) (lf 3162439) (lf 3162439)))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 9002956955159259398182) (lf 24740957921293)) (node (lf 16174686353) (lf 9371927861033094037534) (lf 16174686353) (lf 16174686353)) (node (lf 999913480378728646) (lf 17248141326) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 111225898279994892218925104) (lf 9224173754562449391628) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1252030385236410391) (lf 7895918115857467949080) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825639449) (lf 9150404811357684154414) (lf 3825639449) (lf 3825639449)) (node (lf 5839052823) (lf 1157559254988521498) (lf 5839052823) (lf 5839052823)) (node (lf 1144052860663513274) (lf 9224434964440348983310) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 999887088878043278) (lf 7896107267041817853976) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4228309039) (lf 9298140897932261146678) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 5239505895649074839560) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 134156257230956) (lf 3490073) (lf 3490073))) (node (node (lf 128105521160329) (lf 9371873816738053865500) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 9372062998708729348180) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 9224119709167897591816) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 8707664928194223816730) (lf 3457357) (lf 3457357)))) (node (node (node (lf 25840603766799) (lf 7895918111459421437968) (lf 9224416969833048768562) (lf 25840603766799)) (node (lf 133603213598867) (lf 8855256902879259574312) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027448465) (lf 2105366) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 127552879132686) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 32437673631771) (lf 8043537104443686584344) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 9371900848231422787630) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1157540564095877158) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345131196) (lf 111061009776666) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1315079681447624741) (lf 9150666008041444212760) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 499769) (lf 8043744288718243676218) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 6051171642093026263048) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 945846087204503574) (lf 3211559) (lf 3211559))) (node (node (lf 11068532865974057410572) (lf 6862945487022662680606) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8560262142083443769480) (lf 9298276037806919712880) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 9002956938666584981512) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490145) (lf 9224434971037418749978) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 13355835527) (lf 3457393) (lf 8560199067492894195748) (lf 13355835527)) (node (lf 4228243495) (lf 9150404802561591132190) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323595) (lf 891801246032773128) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429734148749316948012) (lf 129751768203276) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 927837191354310790) (lf 8855401004873196158992) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134702591025317) (lf 9150548923247225389096) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361344659) (lf 16778535034) (lf 133605361344659) (lf 133605361344659)) (node (lf 205617131094102) (lf 8560027918612425900046) (lf 205617131094102) (lf 205617131094102))) (node (node (lf 981886983952621714) (lf 9297942723055982067736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 138001260109979) (lf 9371909858729212428340) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357961242) (lf 945864784204152902) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 129753513033766) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 6862945485923151052828) (lf 127005875364007) (lf 127005875364007)) (node (lf 9445588753034933305504) (lf 9298239987019668127816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056861) (lf 738665108095549448) (lf 1056861) (lf 1056861)) (node (lf 3424565) (lf 1044943972181000214) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110511187435657) (lf 3539321) (lf 8707664934791293583398) (lf 110511187435657)) (node (lf 3288670225) (lf 7896134291938117009438) (lf 3288670225) (lf 3288670225)) (node (lf 43435743043599) (lf 1157509776025010188) (lf 43435743043599) (lf 43435743043599)) (node (lf 7583948847) (lf 7748371178268217606156) (lf 7583948847) (lf 7583948847))) (node (node (lf 7674566190327676371080) (lf 8043483061248158040088) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101717107957927) (lf 9371909854331165917228) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416787) (lf 141303082745878) (lf 16443416787) (lf 16443416787)) (node (lf 68727731871803) (lf 8560181040999756775438) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52228882915351) (lf 9150404799263056248856) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107357) (lf 8855364996966898057270) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 1157554860700041298) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408145) (lf 115462277578826) (lf 3408145) (lf 3408145))) (node (node (lf 101716168335525) (lf 7527109337371195686940) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 9371909873022863589454) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777825) (lf 6567779555349635563528) (lf 1777825) (lf 1777825)) (node (lf 3293511) (lf 8707601877799440515098) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42334217805837) (lf 7895891089861657165840) (lf 7453376416366379712562) (lf 42334217805837)) (node (lf 168228903354419) (lf 9372080983420424912926) (lf 168228903354419) (lf 168228903354419)) (node (lf 999913480378695822) (lf 1157516373229092878) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153054011328954544) (lf 9002920912068589207564) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1253401) (lf 9297870665461944008728) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 9371783754641110941742) (lf 8120639513) (lf 8120639513)) (node (lf 999917878962176198) (lf 909817293339967524) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2072701) (lf 11945787414) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 9298059816646293913624) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 9372026953419035902006) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 6124949611188743929864) (lf 8389369885) (lf 8389369885)) (node (lf 3277083) (lf 747682203089190934) (lf 3277083) (lf 3277083))) (node (node (lf 8560118005452542083208) (lf 9371909845535072895004) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027399367) (lf 9298140915524447191126) (lf 14027399367) (lf 14027399367)) (node (lf 1621361844068098120) (lf 8560090965708674318344) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3277139) (lf 7748524308352129875994) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1216014782356914191) (lf 7895963147455695224848) (lf 9002920943954426413126) (lf 1216014782356914191)) (node (lf 1089973376486105234) (lf 8043618178033072422952) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16174948553) (lf 11006910500) (lf 16174948553) (lf 16174948553)) (node (lf 136905641320661) (lf 693632409685639182) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1270046982769180699) (lf 9371702677753190219800) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 94905178124558541550665754) (lf 9371909855430677545006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 1157554857747251238) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 134150754304026) (lf 2089087) (lf 2089087))) (node (node (lf 12080971941) (lf 6198817663272125448220) (lf 12080971941) (lf 12080971941)) (node (lf 96718788214909369626001440) (lf 8855419042361449857082) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 7453124191697502322696) (lf 8523604055) (lf 8523604055)) (node (lf 3326247) (lf 1125990074983677974) (lf 3326247) (lf 3326247))) (node (node (lf 11879686285) (lf 6862963501421172195358) (lf 11879686285) (lf 11879686285)) (node (lf 12175328519692063703115) (lf 88520082333708) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1080992019110232232) (lf 9224416946743304585224) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3195235) (lf 7453232293481722200100) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1677860873) (lf 3178869) (lf 8560235096289913225252) (lf 1677860873)) (node (lf 11879702695) (lf 7600896314765679738910) (lf 11879702695) (lf 11879702695)) (node (lf 130306960629963) (lf 945844441561317384) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 747674506507763724) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898505) (lf 9298275985030361579536) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675520925874) (lf 9298239969427482083368) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1089990970819895442) (lf 91270269943830) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2039929) (lf 6567788565847425204238) (lf 2039929) (lf 2039929))) (node (node (lf 10478020867438799962124) (lf 7600869289869380583448) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124085) (lf 9372062981116543303732) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 1062958374515998790) (lf 121510733439131) (lf 121510733439131)) (node (lf 3318163) (lf 111062620389426) (lf 3318163) (lf 3318163))) (node (node (lf 1035923583082487942) (lf 8043555121041219354652) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1671368) (lf 9371873843126332932172) (lf 1671368) (lf 1671368)) (node (lf 106390194915959185433296928) (lf 1062924286098063368) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506491) (lf 1098989367538040854) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900803498022609030) (lf 3244411) (lf 9002902911963730853926) (lf 900803498022609030)) (node (lf 11879702697) (lf 9371873817837565493278) (lf 11879702697) (lf 11879702697)) (node (lf 6375989263) (lf 1157536164304470028) (lf 6375989263) (lf 6375989263)) (node (lf 1648386740367212622) (lf 8560036924712169029644) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 12013756563) (lf 6420178589958019465240) (lf 12013756563) (lf 12013756563)) (node (lf 104465954169010) (lf 9372080991117006307372) (lf 104465954169010) (lf 104465954169010)) (node (lf 1761367) (lf 1157515274522755098) (lf 1761367) (lf 1761367)) (node (lf 13946297033705294348346) (lf 7748542316153569624078) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 34636696838159) (lf 7600896311467144855576) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091061) (lf 9371900852629469298742) (lf 16980091061) (lf 16980091061)) (node (lf 9224362949183415074970) (lf 1157554862176436328) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522833) (lf 137452510462026) (lf 3522833) (lf 3522833))) (node (node (lf 128104984289447) (lf 9150422815860589019164) (lf 128104984289447) (lf 128104984289447)) (node (lf 127007486173319) (lf 9298239990318203011150) (lf 127007486173319) (lf 127007486173319)) (node (lf 2900074) (lf 8707601867903835865096) (lf 2900074) (lf 2900074)) (node (lf 3490121) (lf 7453232287984164061210) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552966797) (lf 8043483056850111528976) (lf 9224263847445717893170) (lf 112711552966797)) (node (lf 100617462112403) (lf 9150368779262130241576) (lf 100617462112403) (lf 100617462112403)) (node (lf 7583965261) (lf 1157536164438687758) (lf 7583965261) (lf 7583965261)) (node (lf 16443662515) (lf 9529638926) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028833030774792) (lf 6641584554839210524696) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622839) (lf 9371864819434403758126) (lf 16711622839) (lf 16711622839)) (node (lf 122060220809414) (lf 1157559255659610148) (lf 122060220809414) (lf 122060220809414)) (node (lf 114852675792889672658419804) (lf 15570108438) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270353) (lf 7896134288639582126104) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 8043681238323460374586) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 7748263089678137262088) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 945840589646282774) (lf 3440925) (lf 3440925))) (node (node (lf 12483674284) (lf 9371927859933582409756) (lf 12483674284) (lf 12483674284)) (node (lf 128107668906183) (lf 9298276023513268551766) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803303) (lf 7748524298456525225992) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424597) (lf 9224281848650087874586) (lf 3424597) (lf 3424597)))) (node (node (node (lf 113809185431687) (lf 7896026197850478526480) (lf 9224317901636362715206) (lf 113809185431687)) (node (lf 64325255864371) (lf 7600959370658021179432) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033618231379) (lf 11946696754) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 6567734522651896659982) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194837147) (lf 7895981166252251250712) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393267) (lf 9372026949020989390894) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368537) (lf 891810593559330866) (lf 14564368537) (lf 14564368537)) (node (lf 140754603163838) (lf 108862657576996) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 1324087980348211239) (lf 6715326497336932417564) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564833) (lf 9150666026733141884986) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 84671522357256) (lf 14967070927) (lf 14967070927)) (node (lf 3506473) (lf 945847186716147734) (lf 3506473) (lf 3506473))) (node (node (lf 15906218149) (lf 7379481342685233922078) (lf 15906218149) (lf 15906218149)) (node (lf 1486246157188972619) (lf 137449759055994) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255283307) (lf 6124958620587021942796) (lf 8255283307) (lf 8255283307)) (node (lf 3342691) (lf 7305712384087305895972) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 106505) (lf 3309933) (lf 9002812838871671652388) (lf 106505)) (node (lf 130304007577741) (lf 6715425577628246376478) (lf 130304007577741) (lf 130304007577741)) (node (lf 14631403723) (lf 17248092168) (lf 14631403723) (lf 14631403723)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955783) (lf 9150485859658302554128) (lf 9224416983027188301898) (lf 113810124955783)) (node (lf 11363716799950966136882) (lf 9371846801737359360040) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 120410953392339) (lf 17248632906) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004367540) (lf 9002704740385986658318) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 120407194820755) (lf 7379481339386699038744) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276699) (lf 9150404814656219037748) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398278219) (lf 1157552659529269298) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056893) (lf 134151425392676) (lf 1056893) (lf 1056893))) (node (node (lf 100617059377319) (lf 7822131141761518780444) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105533) (lf 9371864833728054919240) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 111059801817096) (lf 14967038111) (lf 14967038111)) (node (lf 3506477) (lf 891810587452260374) (lf 3506477) (lf 3506477)))) (node (node (node (lf 22541666230281) (lf 3309943) (lf 9003056033251550101540) (lf 22541666230281)) (node (lf 12819226767) (lf 9150422816960100646942) (lf 12819226767) (lf 12819226767)) (node (lf 15906611405) (lf 1157559253780561928) (lf 15906611405) (lf 15906611405)) (node (lf 138554371571884) (lf 1125976880844029964) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 82209907429036952849072136) (lf 6420169582758764707864) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772796951) (lf 9371765739143089799212) (lf 31339772796951) (lf 31339772796951)) (node (lf 1531274456747122770) (lf 141300532297750) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1153058410180968664) (lf 7305712371992677990414) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 103914386186381) (lf 6863008534118911098904) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094074909) (lf 9371783759039157452854) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 1157540566511796298) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 137450899849266) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241189) (lf 8043591149838238384156) (lf 57727112241189) (lf 57727112241189)) (node (lf 179225630408775) (lf 9298276018015710412876) (lf 179225630408775) (lf 179225630408775)) (node (lf 1826977) (lf 7305604282303086018568) (lf 1826977) (lf 1826977)) (node (lf 3506497) (lf 1126034055449444374) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1946296333) (lf 3416479) (lf 9224281855247157641254) (lf 1946296333)) (node (lf 16174686381) (lf 8855419026968287068190) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 1125988426924900364) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194641) (lf 7748434228663000907788) (lf 7584194641) (lf 7584194641))) (node (node (lf 47830836387863) (lf 7526983234382605828120) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 7600878309163263246382) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 1157540563290570778) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578660539) (lf 9224317870850037137422) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218076303) (lf 9371783742546483036184) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341815) (lf 9371909859828724056118) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 1126029660020228204) (lf 8389369947) (lf 8389369947)) (node (lf 3408153) (lf 129757942218856) (lf 3408153) (lf 3408153))) (node (node (lf 101716168319113) (lf 8043699236229295472668) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575462789254) (lf 9371909876321398472788) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15503777959) (lf 8560036922513145774088) (lf 15503777959) (lf 15503777959)) (node (lf 3293515) (lf 7305712378589747757082) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112161730035853) (lf 7379409277394614468624) (lf 9224281861844227407922) (lf 112161730035853)) (node (lf 102816619585683) (lf 7600878305864728363048) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448525) (lf 1125988427059118094) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 108861181181966) (lf 2007157) (lf 2007157))) (node (node (lf 972878685320454280) (lf 7600815246673852039192) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622825) (lf 9298086850338686091310) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 891803996489564198) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245805) (lf 91269800181786) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1351717) (lf 7896161310237346398232) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 8043708259921224646714) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 78074452492296) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 801730896981164054) (lf 3490079) (lf 3490079))) (node (node (lf 1417261) (lf 6420223629252828135454) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 9372026973210245202010) (lf 15638143177) (lf 15638143177)) (node (lf 128108608430249) (lf 9002920909869565952008) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408225) (lf 9003056027753991962650) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 11208302727) (lf 3309935) (lf 8560181053094384680996) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 7600878300367170224158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 747686057956655112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 111060070252556) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764486) (lf 9150512881256066826256) (lf 9003074072938827055186) (lf 927828394321764486)) (node (lf 103915996995749) (lf 9150512894450206359592) (lf 103915996995749) (lf 103915996995749)) (node (lf 120410819158163) (lf 15839010924) (lf 120410819158163) (lf 120410819158163)) (node (lf 8523817015) (lf 7305649321597894688782) (lf 8523817015) (lf 8523817015))) (node (node (lf 981871590655615122) (lf 7895990173451506008088) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001528610971) (lf 9371864822732938641460) (lf 138001528610971) (lf 138001528610971)) (node (lf 50033349713947) (lf 1157562555134066738) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105597) (lf 111061815083046) (lf 2105597) (lf 2105597))) (node (node (lf 127005875314855) (lf 9150296715071022415900) (lf 127005875314855) (lf 127005875314855)) (node (lf 1450145) (lf 9150548940839411433544) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 134149546344456) (lf 778333) (lf 778333)) (node (lf 3309875) (lf 1098976173398310934) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 7453286337776762372134) (lf 110510650499207)) (node (lf 7583703087) (lf 9150485867354883948574) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 10805673996) (lf 1695823) (lf 1695823)) (node (lf 7584178223) (lf 8559982881516640485388) (lf 7584178223) (lf 7584178223))) (node (node (lf 97316511015049) (lf 7379400274593406222360) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228309015) (lf 7896134299634698403884) (lf 4228309015) (lf 4228309015)) (node (lf 134704738771155) (lf 127554154201110) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056315) (lf 8707664921597154050062) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 7822239225953552613400) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 7896125297933001785398) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 1157562556744679498) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 129755660517446) (lf 3244303) (lf 3244303))) (node (node (lf 89464347826477860678582280) (lf 9150404801462079504412) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127007486189767) (lf 8855401038958056620110) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810593) (lf 9002704737087451774984) (lf 1810593) (lf 1810593)) (node (lf 3211591) (lf 7453223280784909303834) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42333143965709) (lf 3539325) (lf 9224317884044176670758) (lf 42333143965709)) (node (lf 1466419) (lf 9150666011339979096094) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 141296773808142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011597586640) (lf 7453376395475658784780) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1252047977422454807) (lf 8043492068447412797464) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639541) (lf 9297978763947629002798) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 1157562553523453978) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663316666) (lf 10334978070) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 999903581619609754) (lf 8043681219631762702360) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228309023) (lf 9371927874227233570870) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 76974940848136) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 137454792163436) (lf 3522841) (lf 3522841))) (node (node (lf 6789194545579406164104) (lf 8043735265026314502172) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259986953) (lf 9372081013107238862932) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 7305712368694143107080) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490125) (lf 9002812833374113513498) (lf 3490125) (lf 3490125)))) (node (node (node (lf 43432789811215) (lf 8043492064049366286352) (lf 7748542346939895201862) (lf 43432789811215)) (node (lf 837769598330101906) (lf 9150404808059149271080) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027432137) (lf 10805788698) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 129751902421006) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50029859676187) (lf 8855193843688383250456) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064487963) (lf 8043744282121173909550) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 1044926383820439590) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345000124) (lf 115459056353306) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413531813) (lf 9372026936926361485336) (lf 99517413531813) (lf 99517413531813)) (node (lf 499761) (lf 9150548933142830039098) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 6124958618387998687240) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 1044925280483049494) (lf 3227943) (lf 3227943))) (node (node (lf 11068532865973856010252) (lf 7379454321087469649950) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 9372063014101892137072) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 9224317867551502254088) (lf 136904835670185) (lf 136904835670185)) (node (lf 3514795) (lf 9224470999834437779482) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 13356032135) (lf 3482023) (lf 8707773020082839044132) (lf 13356032135)) (node (lf 3154436111) (lf 9371765731446508404766) (lf 3154436111) (lf 3154436111)) (node (lf 14832738507) (lf 1157533965012746248) (lf 14832738507) (lf 14832738507)) (node (lf 13429788191944845393964) (lf 134149814779916) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1187857) (lf 9371909838938003128336) (lf 1187857) (lf 1187857)) (node (lf 134702859460773) (lf 9371909852132142661672) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089990970954121427) (lf 17249026170) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 205617131094070) (lf 8707601871202370748430) (lf 205617131094070) (lf 205617131094070))) (node (node (lf 1286173) (lf 9371729699350954491928) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 9150666023434607001652) (lf 16845856923) (lf 16845856923)) (node (lf 104576584825608357357895706) (lf 1157540566243360838) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 134151559610406) (lf 3219847) (lf 3219847))) (node (node (lf 127005338427527) (lf 7379454319987958022172) (lf 127005338427527) (lf 127005338427527)) (node (lf 14295867593) (lf 9372026963314640552008) (lf 14295867593) (lf 14295867593)) (node (lf 1056857) (lf 891787497707847688) (lf 1056857) (lf 1056857)) (node (lf 3473719) (lf 1062958370958917654) (lf 3473719) (lf 3473719)))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 7748524314949199642662) (lf 110512261177481)) (node (lf 7583703081) (lf 8043708244528061857822) (lf 7583703081) (lf 7583703081)) (node (lf 5302214671) (lf 738678858970333196) (lf 5302214671) (lf 5302214671)) (node (lf 8523702351) (lf 9224110704167666089996) (lf 8523702351) (lf 8523702351))) (node (node (lf 7674638256168252850316) (lf 9371648634557661675544) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642841255) (lf 9372026947921477763116) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443449557) (lf 141303619682326) (lf 16443449557) (lf 16443449557)) (node (lf 69827243499579) (lf 8707754993589701623822) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 34636696870927) (lf 9297978751853001097240) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091067) (lf 9150512902146787754038) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 1157559258746617938) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440913) (lf 127556905664586) (lf 3440913) (lf 3440913))) (node (node (lf 92919941079177) (lf 7822257242551085383708) (lf 92919941079177) (lf 92919941079177)) (node (lf 127007083520135) (lf 8855419053356566134862) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105553) (lf 7305649318299359805448) (lf 2105553) (lf 2105553)) (node (lf 3342663) (lf 9002749782979330211866) (lf 3342663) (lf 3342663)))) (node (node (node (lf 95118293082253) (lf 9371630615761105649680) (lf 7748524321546269409330) (lf 95118293082253)) (node (lf 168229171789875) (lf 7379481348182792060968) (lf 168229171789875) (lf 168229171789875)) (node (lf 999912930287337614) (lf 1157522970298957838) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9445818463007429755056) (lf 9224281840953506480140) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10330428900450345598984) (lf 9371657641756916432920) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416639157) (lf 8855337970971087274030) (lf 12416639157) (lf 12416639157)) (node (lf 122060287959250) (lf 1157536165915082788) (lf 122060287959250) (lf 122060287959250)) (node (lf 68727732084845) (lf 13288128534) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270367) (lf 9371846792941266337816) (lf 270367) (lf 270367)) (node (lf 8523341855) (lf 9298276005921082507318) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 6567671468958578475016) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 801725399422943254) (lf 3293467) (lf 3293467))) (node (node (lf 8560118009301034123400) (lf 8855419025868775440412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14564270279) (lf 9371927891819419615318) (lf 14564270279) (lf 14564270279)) (node (lf 1621361844068098088) (lf 9002812823478508863496) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293523) (lf 8707755000186771390490) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1216014783430656015) (lf 9371720687753653223440) (lf 9224281872839343685702) (lf 1216014783430656015)) (node (lf 1089973376620322962) (lf 8855274917277769089064) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027399313) (lf 17248321572) (lf 14027399313) (lf 14027399313)) (node (lf 136905641320629) (lf 738668406630432782) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1270064576834289691) (lf 6420241640352802766872) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 11585104751533025091610) (lf 9371927869829187059758) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384921) (lf 1157559255793827878) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 137449289236506) (lf 1040507) (lf 1040507))) (node (node (lf 12081004709) (lf 6346391615862070296604) (lf 12081004709) (lf 12081004709)) (node (lf 1564861) (lf 9150566947541339553850) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 8707502788712033533960) (lf 6375989279) (lf 6375989279)) (node (lf 3408169) (lf 801731996492808214) (lf 3408169) (lf 3408169))) (node (node (lf 15906250925) (lf 8043555122140730982430) (lf 15906250925) (lf 15906250925)) (node (lf 1486237360290627659) (lf 141300532297761) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1117020816129196200) (lf 9224434961141814099976) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3228003) (lf 7748380198661611896868) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 2751602697) (lf 3277173) (lf 8707809048879858073636) (lf 2751602697)) (node (lf 11879702671) (lf 7822257243650597011486) (lf 11879702671) (lf 11879702671)) (node (lf 121509793849485) (lf 1157540562082611208) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127393965) (lf 801717702841516044) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 9372062961325334003728) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296319140) (lf 9372026945722454507560) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1089990970954113170) (lf 141298384551958) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8121131113) (lf 7748380186566983991310) (lf 8121131113) (lf 8121131113))) (node (node (lf 10478164982626875817996) (lf 7896017195049270280216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4094124077) (lf 9372080995515052818484) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 1157554859894734918) (lf 138003542139083) (lf 138003542139083)) (node (lf 3350935) (lf 115460666966066) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981128999046) (lf 9297933718055750565916) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1736904) (lf 9371900864724097204300) (lf 1736904) (lf 1736904)) (node (lf 1827037) (lf 1125974681820774408) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 1126010965704917014) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294115631238) (lf 3277179) (lf 7748542329347709157414) (lf 900812294115631238)) (node (lf 11879702673) (lf 8043735266125826129950) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300615) (lf 1157540562351046668) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740367212590) (lf 8707610877302113878028) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 14161240211) (lf 6641539518842936737816) (lf 14161240211) (lf 14161240211)) (node (lf 101167352135846) (lf 7822230230848925761582) (lf 101167352135846) (lf 101167352135846)) (node (lf 48934106587159) (lf 1157516374034399258) (lf 48934106587159) (lf 48934106587159)) (node (lf 13946306040904549089338) (lf 8560199055398266290190) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 52228882882575) (lf 7896044216647034552344) (lf 52228882882575) (lf 52228882882575)) (node (lf 12684992669) (lf 8043744286519220420662) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956382669815962) (lf 1157559260223012968) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 127557442535506) (lf 3211543) (lf 3211543))) (node (node (lf 101716168335497) (lf 9297996768450533867548) (lf 101716168335497) (lf 101716168335497)) (node (lf 127008023044231) (lf 9372026966613175435342) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887)) (node (lf 3539273) (lf 7748380193164053757978) (lf 3539273) (lf 3539273)))) (node (node (node (lf 94568470151309) (lf 9371648630159615164432) (lf 7748542335944778924082) (lf 94568470151309)) (node (lf 133602945179827) (lf 9371729708147047514152) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448785) (lf 1157540562485264398) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 84671925010446) (lf 16846315731) (lf 16846315731))) (node (node (lf 119309428007049) (lf 6715371531134182948888) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416622761) (lf 7896134300734210031662) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 1125990077601628196) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 15838576662) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319071) (lf 8043708241229526974488) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 8855337977568157040698) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 8559919828922833928200) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 1044919782924828694) (lf 3473693) (lf 3473693))) (node (node (lf 12483674284) (lf 9372026939125384740892) (lf 12483674284) (lf 12483674284)) (node (lf 119310502125705) (lf 9372062999808240975958) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404873) (lf 8707754990291166740488) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539285) (lf 8707809043382299934746) (lf 3539285) (lf 3539285)))) (node (node (node (lf 96217938927759) (lf 9150404794865009737744) (lf 9003074066341757288518) (lf 96217938927759)) (node (lf 33538661834789) (lf 7822320299542938452008) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157846528083) (lf 17248436274) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905641074869) (lf 7305604285601620901902) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102814874558611) (lf 9371720692151699734552) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107355) (lf 9298276001523035996206) (lf 12685107355) (lf 12685107355)) (node (lf 16711885001) (lf 1157533967831318578) (lf 16711885001) (lf 16711885001)) (node (lf 1153061709118423230) (lf 111061680865316) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1324087980348211239) (lf 6862900449926877265948) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105535) (lf 9298239979323086733370) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 90169080578056) (lf 17114587355) (lf 17114587355)) (node (lf 3522857) (lf 1044926379994693654) (lf 3522857) (lf 3522857))) (node (node (lf 12684992653) (lf 7600842271570151194654) (lf 12684992653) (lf 12684992653)) (node (lf 120410416455883) (lf 1157502079175065608) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742795) (lf 7305550241306580729868) (lf 7315742795) (lf 7315742795)) (node (lf 3178857) (lf 7453286336677250744356) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 303113) (lf 3211631) (lf 9224173767756588924964) (lf 303113)) (node (lf 103915460010125) (lf 6862999530218191224862) (lf 103915460010125) (lf 103915460010125)) (node (lf 14631420107) (lf 88519813021704) (lf 14631420107) (lf 14631420107)) (node (lf 68727060930637) (lf 91268860657676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697607) (lf 9371864802941729341456) (lf 9224434997425697816650) (lf 113811198697607)) (node (lf 11363716799950966136868) (lf 9371864816135868874792) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 133605092925651) (lf 14094180434) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135041812513849524) (lf 9224065669270903930894) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 120409073901723) (lf 7527055291976643887128) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610995) (lf 9371765743541136310324) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626206978075) (lf 1062947379399721010) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056889) (lf 137449960325156) (lf 1056889) (lf 1056889))) (node (node (lf 96218610196615) (lf 7895918118056491204636) (lf 96218610196615) (lf 96218610196615)) (node (lf 1515697) (lf 8855365006862502707272) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 115457848393736) (lf 17114587343) (lf 17114587343)) (node (lf 3457327) (lf 909824986230177814) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852274697) (lf 3342711) (lf 9224416962136467374116) (lf 40133852274697)) (node (lf 855780697969049742) (lf 9297996769550045495326) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738445) (lf 1125988426656464904) (lf 14832738445) (lf 14832738445)) (node (lf 1135039063399170220) (lf 6125012663782550487052) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849055752) (lf 6641530511643681980440) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 8043618180232095678508) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262711230546) (lf 141300800765974) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153058410180837560) (lf 7453286324582622838798) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 990895282853224602) (lf 7379517368183718068248) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107765) (lf 8855337975369133785142) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 1157552661139882058) (lf 138003676356811) (lf 138003676356811)) (node (lf 3547567) (lf 111063962566726) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128487) (lf 6863008536317934354460) (lf 57727649128487) (lf 57727649128487)) (node (lf 179226167279687) (lf 9372062994310682837068) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810649) (lf 7748326140072920563720) (lf 1810649) (lf 1810649)) (node (lf 3522881) (lf 6125057707475405668378) (lf 3522881) (lf 3522881)))) (node (node (node (lf 3020038157) (lf 3441021) (lf 8560235097389424853030) (lf 3020038157)) (node (lf 11879653521) (lf 9150566932148176764958) (lf 11879653521) (lf 11879653521)) (node (lf 122609439694991) (lf 1157562552583929868) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194609) (lf 8560090967907697573900) (lf 7584194609) (lf 7584194609))) (node (node (lf 47832447000599) (lf 7600770210677578252312) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 7822239238048180518958) (lf 3825655833) (lf 3825655833)) (node (lf 5839151127) (lf 1157552657918656538) (lf 5839151127) (lf 5839151127)) (node (lf 138005018534075) (lf 8707908115977032499214) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 122608365592731) (lf 7600959361861928157208) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341791) (lf 8855419040162426601526) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 1157562559026380908) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 134155988795496) (lf 3424537) (lf 3424537))) (node (node (lf 128105521160357) (lf 9371864809538799108124) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575865442438) (lf 9298239993616737894484) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 127558852591782) (lf 8707610875103090622472) (lf 127558852591782) (lf 127558852591782)) (node (lf 3342667) (lf 7748434236359582302234) (lf 3342667) (lf 3342667)))) (node (node (node (lf 918828892453732493) (lf 7526983229984559317008) (lf 8560235103986494619698) (lf 918828892453732493)) (node (lf 133603213631667) (lf 7896026211044618059816) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 1157562552718147598) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 111060204470286) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972878685320454280) (lf 7822176175558769311768) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622809) (lf 9371873826633658515502) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 1157533967026012198) (lf 5973385241) (lf 5973385241)) (node (lf 139105067180221) (lf 97866870046746) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3020234789) (lf 9150548914451132366872) (lf 3020234789) (lf 3020234789)) (node (lf 17114325167) (lf 8855364999165921312826) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 639585915353808904) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 891802890870751254) (lf 3178789) (lf 3178789))) (node (node (lf 59926403915789) (lf 6641584558137745408030) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270217) (lf 9372063002007264231514) (lf 14564270217) (lf 14564270217)) (node (lf 136905372803273) (lf 9224281838754483224584) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440993) (lf 9224416956638909235226) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 13355786375) (lf 3408241) (lf 9224263839749136498724) (lf 13355786375)) (node (lf 1433647) (lf 7896026205547059920926) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504204) (lf 1157516372826439688) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13429788193594314408012) (lf 115458116829196) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 927837190414786694) (lf 9371873810140984098832) (lf 9224435001823744327762) (lf 927837190414786694)) (node (lf 134702859460787) (lf 9371873823335123632168) (lf 134702859460787) (lf 134702859460787)) (node (lf 133604958691475) (lf 17248911468) (lf 133604958691475) (lf 133604958691475)) (node (lf 8120885303) (lf 7453223274187839537166) (lf 8120885303) (lf 8120885303))) (node (node (lf 981886983952629915) (lf 8043564126041450856472) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12550824091) (lf 8855364995867386429492) (lf 12550824091) (lf 12550824091)) (node (lf 67626072694811) (lf 909835987185123398) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105593) (lf 115459861659686) (lf 2105593) (lf 2105593))) (node (node (lf 127004935774343) (lf 9297870667660967264284) (lf 127004935774343) (lf 127004935774343)) (node (lf 2105521) (lf 8855419050058031251528) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 137448081276936) (lf 761945) (lf 761945)) (node (lf 3326259) (lf 1125997771565187094) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92919001325703) (lf 3473785) (lf 7748434242956652068902) (lf 92919001325703)) (node (lf 3288702993) (lf 9371846796239801221150) (lf 3288702993) (lf 3288702993)) (node (lf 5436465223) (lf 9396297740) (lf 5436465223) (lf 5436465223)) (node (lf 8523751503) (lf 9002704739286475030540) (lf 8523751503) (lf 8523751503))) (node (node (lf 114908697059465) (lf 7600761203478323494936) (lf 114908697059465) (lf 114908697059465)) (node (lf 3691307031) (lf 9371873825534146887724) (lf 3691307031) (lf 3691307031)) (node (lf 14832804051) (lf 141302814277654) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979483) (lf 9224173755661961019406) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 17044242358287) (lf 7896026202248525037592) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107381) (lf 9371864823832450269238) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 1157552661676752978) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293455) (lf 134153707094086) (lf 3293455) (lf 3293455))) (node (node (lf 89464347826477860678565896) (lf 9371765730346996776988) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113812943986823) (lf 9150548944137946316878) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777873) (lf 9224065665972369047560) (lf 1777873) (lf 1777873)) (node (lf 3227975) (lf 7748371185964799000602) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42334217707533) (lf 5829855753602429288464) (lf 9224434977634488516646) (lf 42334217707533)) (node (lf 32439284441139) (lf 9372026940224896368670) (lf 32439284441139) (lf 32439284441139)) (node (lf 936862535504150670) (lf 1157509776159227918) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153054011597586608) (lf 7748524300655548481548) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1252047979033067543) (lf 8855148807692109463576) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825541145) (lf 9371765740242601426990) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 1157516374705487908) (lf 122609976631495) (lf 122609976631495)) (node (lf 1135045111048782010) (lf 11006148630) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 8191210140627843104910) (lf 8855337958876459368472) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 9150666024534118629430) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 630578716099051528) (lf 8389369933) (lf 8389369933)) (node (lf 3195163) (lf 137455329034356) (lf 3195163) (lf 3195163))) (node (node (lf 8560118009301034123428) (lf 9371900838335818137628) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 8855419057754612645974) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 7453286321284087955464) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195219) (lf 9224173762259030786074) (lf 3195219) (lf 3195219)))) (node (node (node (lf 43433863553039) (lf 8855148803294062952464) (lf 8560199086184591867974) (lf 43433863553039)) (node (lf 1089973376620331187) (lf 9371765736944066543656) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948557) (lf 17248239642) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 134149948997646) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50031738724379) (lf 9150341748868272947224) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232283) (lf 8855401021365870575662) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384981) (lf 1157552658723962918) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 127553684439066) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 98967590600869) (lf 9372062965723380514840) (lf 98967590600869) (lf 98967590600869)) (node (lf 466993) (lf 9298122885732774887482) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 6567680476157833232392) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 1062939679260966934) (lf 3260711) (lf 3260711))) (node (node (lf 90673421238059478307602444) (lf 7895963155152276619294) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033081294923) (lf 9372081028500401651824) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465800) (lf 8707908112678497615880) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3539297) (lf 6567788577942053109796) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 891803995215036551) (lf 3506545) (lf 9002920925262728740900) (lf 891803995215036551)) (node (lf 4228243471) (lf 7379535385880762466334) (lf 4228243471) (lf 4228243471)) (node (lf 15906480331) (lf 909815644542287880) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091597) (lf 137448349712396) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9346855575561) (lf 9298239956233342550032) (lf 9346855575561) (lf 9346855575561)) (node (lf 846777897163571364) (lf 8855419032465845207080) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 981902380739747986) (lf 141297579147286) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 205616728162358) (lf 9002749776382260445198) (lf 205616728162358) (lf 205616728162358))) (node (node (lf 33537051025421) (lf 6715425574329711493144) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 9298239976024551850036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 1044943976006484038) (lf 121510733439179) (lf 121510733439179)) (node (lf 3252619) (lf 137450094542886) (lf 3252619) (lf 3252619))) (node (node (lf 819750800968704134) (lf 8043537106642709839900) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14228750536) (lf 9372062992111659581512) (lf 14228750536) (lf 14228750536)) (node (lf 729121) (lf 909801896485765128) (lf 729121) (lf 729121)) (node (lf 3359035) (lf 1126008766681628694) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110512261243017) (lf 3195259) (lf 8560181054193896308774) (lf 110512261243017)) (node (lf 7583703057) (lf 8855364983772758523934) (lf 7583703057) (lf 7583703057)) (node (lf 6375989319) (lf 1157515273583230988) (lf 6375989319) (lf 6375989319)) (node (lf 8523702319) (lf 6567788564747913576460) (lf 8523702319) (lf 8523702319))) (node (node (lf 7674638256168252850312) (lf 6198817661073102192664) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 855785096552530086) (lf 9298276000423524368428) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16443482325) (lf 137449758998550) (lf 16443482325) (lf 16443482325)) (node (lf 13946306041455445885018) (lf 9002902898769591320590) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 52228882915343) (lf 9371765728147973521432) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685058221) (lf 9371873831031705026614) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 1126015366369067090) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457297) (lf 129755928952906) (lf 3457297) (lf 3457297))) (node (node (lf 128104447402149) (lf 8043618171436002656284) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023109831) (lf 9371927887421373104206) (lf 127008023109831) (lf 127008023109831)) (node (lf 1712289) (lf 7453223270889304653832) (lf 1712289) (lf 1712289)) (node (lf 3424585) (lf 9224110711864247484442) (lf 3424585) (lf 3424585)))) (node (node (node (lf 112710479126669) (lf 5829873768000938803216) (lf 8707755013380910923826) (lf 112710479126669)) (node (lf 168229171806259) (lf 7600842277067709333544) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965263) (lf 891801246435426318) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 9224317869750525509644) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028833030774806) (lf 6346436649659320827928) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416639145) (lf 9150485876150976970798) (lf 12416639145) (lf 12416639145)) (node (lf 118761685926086) (lf 1157540563961659428) (lf 118761685926086) (lf 118761685926086)) (node (lf 68727329366109) (lf 13556596758) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270365) (lf 9371864807339775852568) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 9372062982216054931510) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 7305541231908302716936) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 891797393312530454) (lf 3375389) (lf 3375389))) (node (node (lf 8560118009301034107016) (lf 9150566931048665137180) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15638012103) (lf 9150666042126304673878) (lf 15638012103) (lf 15638012103)) (node (lf 1621357445551554600) (lf 9224173752363426136072) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342675) (lf 9002902905366661087258) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1216014783430770703) (lf 8043564121643404345360) (lf 8707809067571555745862) (lf 1216014783430770703)) (node (lf 1482805) (lf 9150422822457658785832) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 11141390374) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 1044913185855029262) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421711769747) (lf 7379472332187444281368) (lf 87421711769747) (lf 87421711769747)) (node (lf 11585104750433446281242) (lf 9150666020136072118318) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14564368585) (lf 1125991177113255974) (lf 14564368585) (lf 14564368585)) (node (lf 1040479) (lf 91270471270436) (lf 1040479) (lf 1040479))) (node (node (lf 1368103) (lf 6420178592157042720796) (lf 1368103) (lf 1368103)) (node (lf 1564857) (lf 9298140900131284402234) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 9224011622776840503304) (lf 8523603999) (lf 8523603999)) (node (lf 3424553) (lf 891803990382395414) (lf 3424553) (lf 3424553))) (node (node (lf 12684992677) (lf 9371720695450234617886) (lf 12684992677) (lf 12684992677)) (node (lf 1486246156383649867) (lf 141303082745889) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1117024664621220008) (lf 78074720927756) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3260771) (lf 8707610890496253411364) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 4899086345) (lf 3211639) (lf 9002956954059747770404) (lf 4899086345)) (node (lf 97318524477583) (lf 7896044219945569435678) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871693) (lf 1157552656710696968) (lf 130305886871693) (lf 130305886871693)) (node (lf 138554573168844) (lf 909804095509020684) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 82208726765350394861289480) (lf 9372080975723843518480) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1098981675319574692) (lf 9298275998224501112872) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 97867339808790) (lf 1744981) (lf 1744981)) (node (lf 66528305946681) (lf 8707610878401625505806) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10478164998020239958042) (lf 8043591147639215128600) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094124061) (lf 7896044233139708969014) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 1157559257941311558) (lf 121510733373595) (lf 121510733373595)) (node (lf 3416479) (lf 127555295051826) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981531652230) (lf 9371720694350722990108) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1736908) (lf 9371909871923351961676) (lf 1736908) (lf 1736908)) (node (lf 1827033) (lf 6051225685288554807304) (lf 1827033) (lf 1827033)) (node (lf 3408193) (lf 1098993765584617494) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900812294652502150) (lf 3309947) (lf 8560199068592405823526) (lf 900812294652502150)) (node (lf 16174686383) (lf 9371900839435329765406) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300559) (lf 1157552656979132428) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648379043382935598) (lf 9224119711366920847372) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 14161436819) (lf 6715326495137909162008) (lf 14161436819) (lf 14161436819)) (node (lf 104465954168998) (lf 9150395804158429397038) (lf 104465954168998) (lf 104465954168998)) (node (lf 6376054867) (lf 1157522971104264218) (lf 6376054867) (lf 6376054867)) (node (lf 140204713140467) (lf 8707773007988211138574) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 52231030431767) (lf 8043618169236979400728) (lf 52231030431767) (lf 52231030431767)) (node (lf 16980091053) (lf 8855401025763917086774) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1126027460996972648) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 129756465823826) (lf 3277079) (lf 3277079))) (node (node (lf 128105521160359) (lf 9371783744745506291740) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575865450695) (lf 9298276019115222040654) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1982694) (lf 9224110701968642834440) (lf 1982694) (lf 1982694)) (node (lf 3195211) (lf 8707610884998695272474) (lf 3195211) (lf 3195211)))) (node (node (node (lf 112160656195725) (lf 6198817656675055681552) (lf 8560199075189475590194) (lf 112160656195725)) (node (lf 102816485367955) (lf 7379508369780556333096) (lf 102816485367955) (lf 102816485367955)) (node (lf 7583965257) (lf 1157552657113350158) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 90169483231246) (lf 16846315699) (lf 16846315699))) (node (node (lf 101165808427144) (lf 6862945483724127797272) (lf 101165808427144) (lf 101165808427144)) (node (lf 12416622745) (lf 8043708253324154880046) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 1157562554194542628) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 16375513110) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319069) (lf 9150512885654113337368) (lf 1319069) (lf 1319069)) (node (lf 12819292335) (lf 8043699252721969889338) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 8707493781512778776584) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 1098962979258581014) (lf 3490077) (lf 3490077))) (node (node (lf 1425580) (lf 9372062967922403770396) (lf 1425580) (lf 1425580)) (node (lf 128106595147913) (lf 9372081014206750490710) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 7748542312855034740744) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359067) (lf 9002956948562189631514) (lf 3359067) (lf 3359067)))) (node (node (node (lf 113810124972175) (lf 9371765723749927010320) (lf 9224434995226674561094) (lf 113810124972175)) (node (lf 64324987412517) (lf 7896107275837910876200) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823237144659) (lf 13288874054) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664330421) (lf 7453178238191565750286) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407060603027) (lf 6641611576436974796824) (lf 120407060603027) (lf 120407060603027)) (node (lf 16845873339) (lf 9372062977818008420398) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 1157536166854606898) (lf 14564270233) (lf 14564270233)) (node (lf 140754602934462) (lf 115459727441956) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 161631296618535) (lf 7379409283991684235292) (lf 161631296618535) (lf 161631296618535)) (node (lf 1548473) (lf 9372026955618059157562) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 91268592222216) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 1062940778772611094) (lf 3391789) (lf 3391789))) (node (node (lf 15906349229) (lf 8043564129339985739806) (lf 15906349229) (lf 15906349229)) (node (lf 119860593524939) (lf 725157614459142152) (lf 119860593524939) (lf 119860593524939)) (node (lf 1007723) (lf 8707502790911056789516) (lf 1007723) (lf 1007723)) (node (lf 3211625) (lf 7748434241857140441124) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p39620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448615490eba1d6437288fc7110e1e17bc2f883c903420e9488ec17f22371ecc3f18770a2330f241cd51178e221c3c2e785d1169d44562e785d117ad444e26191118752440e24190c78f5a2d2641c87ce935b17f485747c190421f02316c70d0e1618b436686c90b7a195c32e865f05d626b468090dd0f161c643fb8b49197e34ca5a4c7110e1a187c869842919ae002461e49ad85d626b43e887d30faa1c5c38c871b0f821fdc3c68cbf21ba3424388870d0c3e43fc2048b4919fe18041fc4cbf8bf216ea4d6c9ad14d30aa463e49ad85d60df40bb838b057226b4241847f197e43fc8638a6918f9431e6858b4d1a8532fe5a48a691a5614346654b4999fe143465f4a698e221c3412b87890e2a207c34c86970cce42443148b50935b0e1417581770b560e4453490ff080a101c20c8129169226b465f8cc9169b17e48484b498e1e1c2c5a4868b169926b6388870f071e0df423d90c70d162d3c4d6863101da2b2c5098089044d431e38585b10b562b3e25c8b3a94d30bac388870d0e1629a4883868b169a2d4c59b8b590c662b3c0ec8621154a1824694850d199129a625d85b50b46112c2288013078a0f5c1ec8a69198632fc30090de94d305dc1c5838f03aa431c6958d3d184a14340d48a68a18f1c44387870b218e2d245a78b570a1a18a486f8cfea18f1c2c34e868b1a4e14345a64ca187ae1342316c5ab0b460ed429a90ff0c5a431c88185030b7e197c68485f90b761fdc38c87d30906131c65051039a0243de32f85bea18f1c3438585bd0d960c4486350ef88320e7a869c7110e1a440a863c62d18f933660bf8bbf834205c2316c5ab0b460ed429a85030e1a1c2c87785bd0d960bac3168bbf19112f1e31c863116652efe2de824d0e1e1c345d284830902127c34082a904ae1e243c587150e321dac3fb90d918c605dc388870b07160df415c84c31a3e1114883868b16a62cdc31585ba974b1f5438d878d21b92c5e25d848291371f8c3ea462d8b56168c29a82eb049a0e141be90f70cca140c0bb87110e1e1c34385838f0716226c3c5878d0e321c6c3fb87d5090216ec2fc8b17174a2fb45f8862b0c5a19b45e08aff16360ff40ec822701020a6430f8ba7218e2ae444e804f18812e9658b86650e1a1c2c1c583850cd6199c14d8b1c962f1994388870d07160e143148635174a19ac333829b162d2e9624f87110e1e2ee455bc3fd073d226e1be82eb0b56168c29a850302ee1c44387870d0e160e3c12a90d3178e443c8888beb17e218c43178afd177e0764113808107fa188455b889b174a013c3058c41218e3362888c66b2219442e88585baa21f19b4886c5bb0902442e3fb910990161f4a5e3c2770e221c3c386870b0bf22f1c885862d221a442457f510d8cca1c3438585b10b5619ac33484b91799442e388870f0e1a1c2c5f6866917dd2f1e2fc86650e221c342d885ab0c5218dc885866b0cd212e45e3510b84ee1c44387870d15ee44260ec862102ea3362881c1fb0c4143f625c839ca1ef09340bb87110e1e0e2c1be82b90552095c3c4878b0e2a1c643b587ad103e1fdc87e8d2f0d3a1a5487b8b4ea1fb1c44387870b0b8234540c08183034217dc1e483a50c6618e45a950ef876a09342d585a30a6a05dc388870f0e1a1c2c1c5837d0b7e195c36382b921de34d415491031a2a43f4883869d1a5e17bc2f883c9034206043b587710e2a1c6c3c487b304a60e9c334868b16b143f615487110e1a0ff430f90fd1a65440e0bb837d071e440c2229105844e078a881c2a902ee09341be838b0572440c88251078e221c3c3858b57169e18bc59a51058b62168c26a83bea20705dc387838f07160f641eb8c1d1a5e075434e81a914d944061eb85eea1df16ac2d185350e221c3415490ef21fa43e46a150fd8bf216ec3f9871503c61dac87e50ef855205dc126837d07160ae487750ff8e221c3487c50ef8a0643bc38c876f03c643f61078182a1df1c3c386878b0fa6094c8778480a1f716ec3b588390fe543e620b861ea1ef18a42dd50f58906095c879c7d50fc61e3286cc21503050ed632e83b50b7d43360d28180a12316ec8668256876b1c34385865d0d9614ac18885030e22436467f8601076a3424862861e876b33fc30085030b761fd4868871708121f04848839b073e0ed4878c48d000543be33590e18cda2d5286cc65d0a561c3438586cb0a06436417590e0a1cf0a9c87350ed88164342128c25121d7060c874d0970f11439e8718250a1cb094c871c7890e2a1dac0c050e18bf2437e86a90dd8552095a86dc7f70b754366388870d21b234a431081fb040233540048c3a8ecf20d43b350d98e221c3430090b30812187c64750c78b560e441c281f9218d435e86990d5a19a16ea869c27f04a943462fe90b2a19f42643e050cd8fee432e405878aa19302a4005808ea18f049c03250c5881242ca861c69115fd430634890bf8d1e2f0285ec70f0e1a0a4434150afa15e0fea85dc5bb08621fe485cc3fb216f1f8c3e250b599aa069469350b3a15e0fe2858c0130005336e66d81a51a7942be84f87c0a15b0ea4855d0a10f7d42a61578180a14f002c00150a58b760ea4851c7f3214320e43d6509f8e2e42763fa85baa1372edc3188bb4a13320843fa509790721daa84ac4310751424e388870f0ba2173c58a509199fe33f4300843107f5) (ReplayFast.packedGroup 6 0x23441a991b5864e0b343c9c6690f25052600c801b01d213048c7806902ba05240a5836506ea16742c4812713c5466e482806f128d45e6346869112cd1e0e810850d20310a0618d82c5049e0dcc3c18280a2c721143c8515d922a01bc4b14c73920201bc4954c378006279c617c1d5002a0faa4f3c1b707ae45b24f2c8ff00de246a4f1c8a500de22ba3c9c28706e61e0e3c888450f3d164e38384a90fb21c7c3f284c90b35130609780e90036007404c815b00d200140038c370d5a1304161837706fe46343c188b705ba0b5c45e88bf064a46648c28317049a0a043c985930e420d2c3c088bb03d225760ec88b88f070dfc1bb82c305be0b8c16c919b13d627a44f38317064a093414087930b261c841a5878113ca07a40ec89e2898330dc35684c1025e007c00d801d0132056c0028007003225748c788b7118631cc6188e05185e30b470381b1036e458c1c99179117a05b445c83290f0623242a6915c8f070ca41ca88c50aa2048c3ae87230f0607bc302860d11a619fc375517986860c948bc88c90a9a048c3ac871f0f3e0dcc16688d109fa1aa28bcc325068613dc1ca88c50aa2048c3ac871f0f3e0dcc16686a911a1458e0fb8175051a0cbc70482f111811d46410875098e7006400d895d025e007c003800502b6007461b918f118622dc04c917906860dd41bc91bb237207340eb8c7305420a5c2e485ed0cca0ad446888bf059246d48b188c90cfe234a8ddc019000e00140ad80990036007445b801f11860df41bc837506861ab445e83252372075c2f688d1059a458c2c9828711a6199433586ed0abe23228dcc115236f02548a551b589ca153425487d90fb61c7c39088290eb61a841b58122a3470b348ac51798032006c4ae81150036007445b86ad012a001c8a5917903fa01728bccc7118ea0e4c120824900ce22e4467842708523c0c37791b4986f130409780e9003e006c00e8069000a001c00c9179186e0ddc8c691a3116e38140d98e06a36b182446951b38442078a61bc01900362574003800502b600748bc8099098230dc70b8e07044246c618581e2860f0c1c15a865f04e930de0978c36a35f1d74391878303d146b62f686aaa33f30b41c94c37a31e22dc61b88b9065245f46188e05185a381c0d883930676234c2a9915d83d2048c8ae8782a2fb05d47024c37848230c47028c2d03ee0e4a61ac241066e05b461b8c35072545e608a812f01d2007c00d801d0132056c04a8069000a001c00c9179233e017402f917d05860ddc1bf838b231a468c45b82dd05ae22f445f8325233246140ec820111760d2c8b1859311a60a1c332917ea3330c948cc517d812a045402e800100d225748be837906f6037c45b81f9039a075c11085c3033e46ae1ab81e2a2fb03a40f981fd03f245f40e681d70b8633742df865d0181337666e8cdf072546a60b091730b620e4a8d3c5ed0d01469609182870eb620b43c9519fa2f2045409780e9003e006c00e8099012a01a40028007003201740fc919f06ee46348d188b705ae22fc1558ef8a3470e248d0c2e32311467e08a809500ba07e40fe820103e6017c074815b00d225748d0834306f60df406f88b71186000c0e681d70bda062c0c788d1117e0b248b1919f11a546868be81cd03ae170c8c788c3000617b40c5818711a222fc4fd82c90696458c469870d233f158c8bf86ef2317195c2df495d81d201a40ae814901d2462c077895ca33b05b419b8298a3370c7c16182df05c60b644f389e92333093c1a291978b260a028cac5c30b7d464e19b919184820e4a8c7c16101bd25761bd806902960d942cf857f0b1245cc487806f12b946360ae8148a3170dec034814b06b60d942cf858922e6240e49d806f120546264f6918789fe03828c2c9eb05c623028c1c75f06e61c943d2518198ee31e41c9517f8ac61bc2541c8f122ea2a0a8bed17d02920e4c45b85b122e545f60ae8161116d45ee00a800293f727ec8ba88baa2f304540978095000e017402f820103f210247818f0722be10641078efd0bfa10d48b74b4996921cf28bbc5c50b7d45d60b084ff01c945ce0b080e4a2e305741ad8148a2df01dc1fb872b8e5620e43df516d802e000a8b5cb490ed51f463e087d0a2d30014704483f8fc620fa8b3c72d0f5d459684b87bea207131488183a6a2c70cb48ac515b80ee1db4396c8210e59130610a915a897b130425e859a8e7f0abc39f5161817e3bfa8afc31103c5456e097915aa2bb20543ae515b803a006c157817aa2b31c142a9837302461e7c8abc8450eb145561b98813102a1e8a8a9c0f50ea61c643e183fa8e7f032c39f87190ede06028a8c7d1229f208441d514d87ae0efa8a5c1f900b9200641a8800a293106402f47138e2620043075147a1f605fa8a2c7f30b75450e05f8e0e8b271e443c9871f0e421e7c3ad83730b26048a0bdc17b019645063b7913f90161cfa89ec5a307220df4082814ca2771c44386870b16022bec3038adaa27316ac2d180bf017614da53bc50f222529d62da8391071e016405a4a718e221c3c53b8a710b9629d289bc0bf0005446e88d83a4a26b1f8c3d9471d8ee6120c38e87d6a267002c04651318ece1da2897c0030016075288ac7110e1e4452896d0ab074944ae38e8772a2531dcc1d491278e3a1ed2892c12f01ea01dc3a7912390721caa4d6c4331359)) (q (ReplayFast.packedGroup 6 0x52c07b892481f70a94092836906ca0d841be873d02ba007c00d809b02b601a41798589029603dc07d894312aa2414493894d0e060e648cc85b9233646be3468950a33713e4279894908f6252a8ccc4690c62253a8c1c16d03ad0e662b085650731250e2338925a2b2114a179c01b0e7a04941b2836118e60da48ae801f23360df417984f109fa45e239fc16d03b50bce8ae8c73239e1a3461b42a5824a0da41b2836106b60df41a1873d02ba032c00f801b003a02640ad80050e7e238445188f311be237446c8703063e01bc08d88e50eae1d642c484670e521c7c3cb879f06e60b2415288ef05e613f435a86b10b7223ac2ac88f08e7f04941b4836506c20d6c1be837906ea0d0c39e815d025a032c00f801b0132056c03480050032249445389430b121cfc0a5494386d20d941b0835b06fa0de41a191ae914f22b44aa8939124e1c0c18f811b0eae1d64394871f0f2e1e7c1b982c9054a254417986ad0d6a1ac44a689530cf61564376473f80360254002873f09e2460c05d80bd07aa46647078e09098e0aac497473f88ce16e4233801b003a025400280070032229c00080bb12860a5c0b681b700ba1cfc70351af82b60254639919b22ba240c4f18703063e046c47a87590e3e1e7c1b982c9186e17b40eb816d00ba13f48d682911c1130de4af806f12212496092836906ca0d841ad837d06f21cf400f801b0132056c0348005000e24948d18589186d468e8e98954986f05740a58467186e0f542295199a38e017a8c8c3d50899460e27b846702222adc2269159875e000a61bc467012a001400380190b7230dc000894307ae114a4a1c46712860faa61bc467114d250e1d6819f03a9229e088855700be229a492c15b18e6240c4f189e50e9f0b148cc41258e7a057400f801b003a026404d815b012a01a40028007003246340a8859d0b3e16842d1857f0b0a16242c5874f01ee03e409283390726249447088f311d623a4472870308f601bc47388d9047225061a2812a924b0ce41c99193124308ec0ed412582b6049446d88f311ca237c001870300de0a0446c88dd03220afa092c1250e06247c8e78954824b056c0928921239904960ad8069024a08ec4f28903050231cc490c00303160afa092c393024a229e61b8e048e9f01a40ae81510b1616142bf85a30b3a15a439e80cb0036007404d815b000a1d3c45388a311e623ac47487030a8e11ec08e88e70eae1d64394871f0fbe1f942cd84bd09c2144c47786ad0d6a1abc33e88df11e20cbc37648a7800e001404c801b01961cf43a788a700d205740a885a32326078247ac15b22ba278c639811b069e0a948c148a780d205740a885890b46056c1978393048208ec4f188a711530ca48d7811a914f23d403788f88e9f01a40ae81510b1616142bf85690e7a032c00f801b003a026404d815b000a001c8ea891f114e236c45188ef11d623a4192874e914f006c39e806902ba05442c58007000a026c04c801d003e032c8ea891f0b0a15fc2d18569231a056c04a91cb23b202ec45488a6923f1c0c383896e915347440f148a7a2fa464418c88a7067e247c1408937126622a449a83492345247e4558941124a25144a182cd069e4562453c91f114e2474490874f8a8e046c270874ea3b71c9c3f751d9800e001404a8069231a05740a885a3239615fc08851d580d205740a8858b0b0a15fc2d1859d0ad2056c8ea88db114623cc47588e9064a046c38185470eae1d6423d87290e3e239c3ef87e5097a144c35686b50d5e237c478833523af19e437651d580d205740a8858b0b1215fc2d1859f231a056c04a91cb022202ec8e7919b12aa47448e9c703239947460c282b6a39f17b435451cd924e24641408938a39705748be824106620e4a8bec05d22f91cf60ae806900321cf41bb81510b3e03828d0c11d0e9f166c3ac88450fc91cf60ae80de88f7150423d44c1a306046a156c37303d21e7c066c8450efd032e00f801b003a026404d815b00d2001c074812f0982032c1bb837f0712463415688a1116e0b7416b82e5117a22fc4688707050203cc3a787150e7a0334093853f8a7e156c2b088cd119211ee2b5847a868b0e540304281868a0a02156c389003246820a4c707050e1e4438f879f055a0dca065c4c1025e03a400d8019231e0524450815f01960dd409391c98ac215941cf51c788da114a252c15f0aca016c094447b89be11ec2cd84a5238b1f948e1c8450fb11fae39287eb0b3547061ac88c106860d7c1b388bf11aa46fe3818280819704bc00d8019000e001404d8099003a03a4260918f029222840af88b701960ce409385610aca159c61a88c511a622e419587849e0b0ebc00b47818e1a1c3c38888d311a2233c2a5832b0cce139430484a903de1f6c4168780986b30d402d839e81970064003800502b6026c04c801d0036007c074812f0982463c0a488c3116e228445e80cb23820c641c0833d068222e44698785118a0e54464866d02ea075c8df8f04a383057c09383930aca159c12088c511a622e41938784a37f17b434447cd89ba13c427e84f711962344464866b0a96164a3c2c54f0c1a07bc20787850fda1f328dec3fd0a69032e00387010e161c3438788d511a623441938669059a0a1c3c8871f0f3e0dcc1a4834f01e6032c3a791bb90721cf28dcc7010e161c3438788d511a6) (q (ReplayFast.packedGroup 6 0xb0c16e82e305ca246446188ad0e7a254225ec11b058603ec065801b003a02640ad8005003212f43a788b7114601ac09d806d11b2239445384c1063e0ca446f81d911ad229e233838b070e1c1c38488ef11da22962f386528e9f0e248c344bd82360e2c1c482c301f6032c00d809902b601a4002800705ba0b5c17182e5097a1d3c4538e05114a05d2453c2e305ae0b741c5838902b60254034805d114b0764457474f82b6144c3a7806b0696228445e82f311a11d3e45d88a511fe244439ec13b05e70c9438384c082f701bc03688ba823703ec065801f0036007404d815b000a006408d817b11c227b44ca9173027a137427d850114fa2a042a68707234105ee08d80fb0196006c00e809902b602540348005000e00648ba88b700d601b446c88e502f60bcc6188e05185a05cc0b88945066e08e4087830586b20e4a179c007003245d445b88e502f6119c02f82f311b60c141bd837d06b20d7c08788dd0af6155c06485b909e223a2182c05d066e08e400389e285e7228c002800705e60d641af88df0e9e2372179c05d0472017c4f288e482f731b47718c6f02e605c411c833707260d7c46e80c911d213c42c083ab09b1046e07d80cb003e006c04c815b012a001400382f30e7a046c46188ad00d604ec482817b18623814616830506ea229a182c23b11520e4c0fb88f682f7001c02e817b017624e41828756927322b40028007121207648e8891912721d3c493417b80ba0764085411b8e7a0bcc07d801b012a01a4002811b18e60dec1be830502f625140878359129905ee08d809501f61cf4639830505e6007c00d801912460d64087810b000a001c70289250032006c00f80fb12460d7c107837d06f6007400080bb017a3824707817b1c0e06dc0c490e7073e11b486884f107aa382c262843912b5439e28180050032127c27b848121a21f3c1e987151c16131c3d683a6860b0dd402e816d052e0c1405d810a991b15ec2dc4c7382360bcc07d801f003602540028007003231cc484805d186230b44918c8d04760e4a646c0190036007c07d82f318e6248c107811b000e001404a873d12120174702801d065e0a3414a810f1c1247440bd8e07030e06240db8c8d017a042a646c925185a30c47078c8d073e11b486884f107aa382c26288cb00da256a868c5b907d615e41e34c8d89ee12e2491c92306852426120890898e7046c13b873d01f6007404a8069000a001c639838d071e090402e8e0503622514703810f05d6439c1878e0898e7242402e8c31185a0e4c1978945021d279e27b839e921305b419b89088cab1c44239865491eb08ec47a8003030e073208dc73d05e603ec00d809902b601a4002800718e6046c1bd837d06b20d7c457494588ce4642103c57b08ce2ada08dcc73000e001404a82f30e7a046c8be8241017603ec00d809902b601a48e88207186230b41c98331115f043c8cb892500da22bc2338944840f090400d809902b602540348005000e006402f846d03b2043c281919700da22bc2bd83fd089a279c20482410412081c6468393190a43446474c8d991a434464148af915e246c49d874f1255465e45088bf11821d3c45e515d8e221952639c019000e001404a82f30e7a45f407d801f003601a4491834308ce45741bd837d18e625348cb49458af62512639c069012a03ec39e82f30032006c00f89230686119c02f8c73012a01a407d873d05e60064003800522fa006c00f892306860c248aec467048200148ae8c31185a0e4c1989197821e46462bd8925128b25142b4515d88ce090402f89e593ca31ce0878c378af62ade1fe845093cf0f5c0eb49e5800e0cc44f1d14b1211248e037806d13f5046e179873d01f6032c00d8099000a248c08d83590215253618283571c120aac289411b86fa0dec034810d02160d7408d846722b215ec226851f128b2adc27b85b88237046c381915c92471cf407d8005000e248a492c5550aae0e7a491c095021645f41988241121246dc618919e921331d46388392920711b48ac857b07fa11323abc36706b20d7c8d14343918e01ac484411b8686056c4f189e50eae0c9408d84fd0eb230dc38f82cd12031e7c1b948a786ce0d641af88a7234505ee153817b00da24aa47ac9e70006061c0ea48f18c8618fa3efc0c912551d5e1be834302b6278c4f2832502361d6438f879f06e60b348e78c368e7b032c0028007097915a623391910b71144e45f806b120112f604a8ee32296380a179c019231d04960e681d7023b170c0cf40fb8196006c00e8099013601a4002800702ba1cf407d8377231a05442c285890b16047407c80f7024a23cc47482f307330b6c34588ee85e723cc474869111b904961c3837700d20b7416b82e5123e049400182a5830e089a092c15b13ca31cc1408902823b01a40ae837702a2162c2c2857f0b3a15a41c5837f02b6049445188f311d623a4381854708f6047447387570eb21ca438f87df0fca166c25e84e10a2623bc35686af23ae23c2092c06902ba0ddc0a8858b0b1216142bf918d0586056c04a82dd05ae0b9448f812505ae0b9448f82dd054a040c1799179125e0d3e345893285e7248c4a28281126d0a9616e811103b245f2092c15b22ba278c4f28c73064a0d3c47a919681f71cf40ae801f00360074034812506ca0a9407d88e111b201bc472858908ce) (ReplayFast.packedGroup 6 0x158417282d70716057c064892b1266119c2dc85871189082617282d705ba0b0c0ad88c3117a22fc46887070502461410488c90cd60524191895c84130dfc04a82078ac2057c09581d90689046e16b818b00d205ec2898343023601ac06489051152243208dc18b02f60d0c16b851305ca0b741c5837f0586056c46188bd11a21c1c1409185040e2324272866b02920c8c45c811b09e2232c23d8593119a152408084bc8237119c08d82f3119611ec466420782f60d0c23382d70a260e2c0af856109ee16e408d858711961a4446a418b82be0b8c16c82070316298c0648a7f09ea0382103c2e302be46220c5c15f230d037e06580fb003e006c00e80990136056c04a8069000a001c00c818b01be22dc470806b027604f403688d911ca081c18287010e1a1c3c54188ef04121cf447342098e2223b46188c75072a05c447182090c0e323a182c3050632239c16285a709e223a4064847b11ba23ac3c0800303223c1218cc33908ce057c2b084f70b7204ac2c088e9019223741af839304720d12103c8db040e1c04386870f150646d4477420791b623842338305040e239c16284dd0b3e13c427e88e911de11ec33588eb0b26152455b88e2858b239c23382f3058a23ac23d88e8840f238427b8206860b1c1c18288ee858b119c0af858105890c16233870911da08fc452420791c2119c0af85610b72160447480c911ba0d7c1038393047215840af8940840f238418c833d0682235c5418785072a238a0c5c0cb02be03ec00f801b0132056c04a8069000a001c00c80df0316230c035813b120a08ec1038339069e0e4c182836706be255449380c9129613cc8d740178772061c00b44c182be049a1a7c711129e1c344a9837d1862242447b80610c1210a46474305867208ec0af839306ce0d7c4aa8927235e0e7433e86a6840f08ec0af89190eae081c1c987010e1a1c3c4a991b512a1081e3ab823b06660d044a987050e9e47320c5c019000e001404d80990036007c07d80cb01be057c103833909820c142d385b109e213f427b818b04760e4c1b3835f0fbe0d9c1af834e831701ac0ad806912462434488890b01921c1c289847b121e1e040c5430580da04f40ad809500d2137c29f87010e1a1c3c18287cd1152257c4b089590e7b139439e47cd8f9a1c3c38587df0e1e1c2c1a7c0c9069e24da3c9c92d01922592182c37d060a30c229fc23b0672057c1c9836706be473c29f88a912c624ac346895e8a7f0ce40af823b07260d9c1ac835f239e247c3c9846705e614fc3cf87df925e45e44b4479f819224b423d89308a7f0ce40af8561024e04ac3ef811289bf04f4035815b012a01a449188a9121a032428988a31216137c29f87010e1a1c3c48989110e7b199c2a5859b238a12a229fc46705e6243c23d87050e0e244c488867b235913060ad80690a7e13042d384f109fa13dc46588d111921c1c23d879f119913063e688bf0e7a231c45484c111951cf639e87cd117e08ec19c815f07260d9c46a91cf0d1a23423efc0bb0fbd1e7e3c088f48a7f056c04a8069124614fc2cf85a709e213f427b88cb11a22324383847b119a250c3c0c33902be03fc093453f88ce22a4465853f0f3e234438388a3119211ec46682f306fa1e0461a88b891470ce40af85610256228c0c5d1590006062c00b48a384b61f7e14b816d06891e7e233870f235a19f4179867b11922334469870508f514fe45488cb117e130645184c0860b24241a242f382be1e7a162c39f0aca16e2103c019000e026c04c801b003e03ec06580df02b601a4179813b00da22b429f84dd0b6213c427e84f7115e1e4c3e6823b02be081c497896712ca0b14383866b0502052449e83190609081e0648933125a1c1c335847b0b2624c42a4820712511e4e4ad87cd0fbd14fe11d88bb0a7e228c45487cd02be1e4c49789670e0e0a0449e833306b20e4c385868d12d11e4e06489330f26233c38588c4919f057c1c98367118b1a2c49b479f8ab632323c9c2cd0e0e0c641a08373126a1e7c334871f0f220a1a29fc23b02be1f3449582c5118a14fc4af8707050224ec19983930e1a1e4c4b048c586ce0d644b191bf127522ee48d88a9115f247406489170f9b0d7c3e648ad80d6057c0ad8069124623fc45684dd0b3e169c2d884f109fa13dc486891112161c1c335847b0b26243c2a489070ad30ff42b448ad88ce01ac09d815b00d2228c4888707059a22a448688af115a1c344898793864e1e4a456c15f115a16e2457c55b0ac2243c23d890a915b161c34589149153119c2c083ab08a5228e38791ce85e70064003809b0132006c00f80fb0196037c0ad8069117a0bcc11d91c10f9a22fc451853f11a1228e065815f01f6006c04c815b000e1c1c166828111820ccc1c9870d11a60c9c33481488f9b08ec3a7c185044d1cf6385871111aa18bc467453f82be1c3c2f6839303ae0cf40ba42f3917a057c0ad8069124627ec17984dd0b4e13c427e84f70f9a232c46888c911a61c1c335847b0682164c46681270a9203fc48188c485e722f48dc846702be046c46591cf11a21c1c17944c18d1e234225ec4a511890bce179853f0b710bce2c3868b11a9046e233815f0b0247242dc40df82be037a065c0fb0196007c00d801d0132056c002811b058612f426088e113da265416f82e70276297c1798a808983)))) (q (q (ReplayFast.packedGroup 6 0x1f7c304875715491f7e386870b16b21c3c5ab8b3b0cce1c445a9854914de17341a28d3b0fbe350a2a4c3450a92323a3efc3450e161c3c38685b10b461a0432c8d3307ae347426884c316891d3601b80190e161c3c5ab85b107220e2c276874c8fb31c343858b59065a154c3888b5308c608dc0ad870f16ae1c041c886a1105220ac38f87210eb21cd43f381210146166c074813700d2007450a45498e161c345ac88a90e1e2d5c38083951676199c272854b0a92172435088290e3e1f6425445498e1a1c2c5ac839516761c3c5ab86670e222d4c01b80190c122a941c7838b03ae05b434486431a7900de1a2870b0e1e2d5c3888b530e1a2d641c7838b0fbe17242e68a6f006e30840eb86090c0e2a94597816d072a2c1c3448669184900de385871116a61c3c5ab87df0b9a29bc3868b59114a00dc01a893710fe05642318549165e153c30388a30086029c399871f0f92103a451c70b0e222d4c3868b590c0e0d14620804d11711526385871116a61c3c5ab87df0b9a29bc01a887f006e24dc45388a511460e544568549154a012c45cc34f135d1526385871116a61c3c5ab85cd14de0d14386838f070a08342a488af82da1a22456c70d0e162d643878b571676199c1a2871116a60e3c1c28c41188618243448aa502da0832451c70b0e222d4c231870f16ae13b40ac870d16b2010c05387330e6a1cdc38f87210e461d643bf87470f461fa406c813f135e016c5528609065607aa09fc70d0e162d6438085a307220df42a9832d0b3604841b9813f01d2053450a47df9152228c3ef48a98e161c3c5ab85b107220e2c16988a70e991f7e385870f16ae2cec272870d16b2199c3888b530fbe181c5978609154a0d14380838f070a1a8441587210e6a22a460f8715184a21fc11b86890d021f342de820d02da17c2454c70b0e1e2d5c59d84e50e1a2d6433387010d4220bc391877910561c8439a871116a61f7c3038b2f0c122a941a2838f070a22943e6820d07d2059469e81af0d1205b453747cd8086016443f815b0f991f7e1a287de914f0b441698a6f006e24da452c235046e29bc01a887e91470d14385871116a61c345ac8395165e181c3efcc2107d234ea3e6c463014d0d16385870f16ae1c44386861f068a13942748b3b072a2caa3cfc5111a491e4e11b84630c9512f619386e2868b0d14388870d0c3e188438585ab07220e143c984bd135e016c09544bd897a1814385870f16ae1c445a9870d16b21c042d883910716154c19686e30f02210c1b782d105a61c7c5378937101e039c325803708be2caa3c9c70b0e1e2d5c3868b590b6216ac3328667159d1e0619685530d421b8c4148593908a210a1a2c7110e1a187c31084bd0c0a1c2c3878b5716a62d6438085ab07220e142c98a6f05a208d43c087930d4220a4415871f0e42210c408864b0b22118c371887f065a01641a247938e161c3c5ab84ed0f0b0e6449b47818e1a1c2c3878b5716b20e2c1c286650cd22c1c86982a08eaf1c5443f80250e9b039c49b47158b6a0e441c780590171164e388870d0c42079425e870f071e0e2c1c2837d0342164c32c86830b7e09dc0b68297017e09d41758c8b0b861c548c0816b2262060238ac38f07160e141be8ccf04121c5466e45938e161c44386862107160e142c987198a7e2c1a38ac1810bfe1dac3b787150e3220dc41186bd0d321cf628184bb0939164e385870f16ae1c342b48b588aeb0e5434045698cd2324225ec70b0e222d4c3878b570b962cac38684bd0c3e0e542a4c70d0e162d643878b571676199c648453f82da0a82289c7270e99137e02d834e89bb1c3c386838f071616fc34185c502da073a25ec7110e1a187c310870b16a61c3c5ab85cb16561734537838b070a0e5434086890cb605b414b447b8d3a322a1dacb370aea28521ccc5b107220e2c071434f8b560e441c2812a868b04ac4d74323870a0df431683168413197410443198cbe0c4c05d8274860b069454e42f38862348a162c65b21790b0e0848002850343ec0c142098e1a1c2c1da86c8840f3474679838f07160e141be800b00f232cc61091a90b62168c1c5837d09960abc26c82bf125e060c43d802703171dcc89383a6829302f400141258e221c3430f411b8e16161c2dc40fb8bd21aaa06fc24102da0492065c24102da073204dc09b06420c744ce409b93320cac4de40998b46114a00ec37d0b46053a00bc01f0036007404c809b02b601a4003801901f6032c0af80df0716062c00b88b711c201b447288a70236239c16284dd0b3e169c27884fd11d223bc064847b11ba23ac16a88db0cd6164c2a4856911c5046e233838b02be158427b85b90b0e160447988e901920e6446e401783160b0c0ad809500d20b7416b82e5023608240368207124e251c48c895101921c1c4a591cd002e03f417989490cd6052419389530ace0a02179c561050103f607e800285030dfc260420785ca0b5c16e82c3040e0bcc14088a90f2624bc48e89670cd6052419188fb0636076449e428185ca0b5c16e82c3123624ac4af89590e0e19ac140814912760c8c0ec88f885e712ec06487931256245c49984e50cd6164c23387070a921e7c61b8928840f0b9416b82dd06fe0bcc18288a9125e24744b387070502081c49e430585ca0b5c16e837f123624ac4af87070502081c49d42f389ee) (q (ReplayFast.packedGroup 6 0xe641508957161a13b4169887e8e3316d41c8838f071600ac38c81cc90ff19a419382850f231a843c88845105100be387870b174e16c41c582d312ae00bc8b9482f8e161c345d480330e1e2e9c1c58385053215a458648139a56142c6a44797824a323a3bcc3e907351dd6388870f0b8607042f847318e1604943888ba30e1a2ea41c2838f006608343ba47278e4e1cea02ac70f0e162e9c3888ba300aa2a1c17bc5cd191508c60128c1e80ab00cc387870b174e1c445d18055071e0e2c0eb81cf001a08c422d8b84846304941c2838f006608343858003008600643868ba90e222e8c2d5839107160df401a888700be056c11b8463014e1cc43948797024e03a405d80fd01fe0a5c15d8b6117422c3401b8321049e1acc17b405580660494385870f174e1c345d4871117460e3c1c58aab0c1234ec2e585cd170a2a1c0eb8035110e08c44e38061069d00ce02a817103f200ca1d1c3a3076b428c2dd4055824a1c2c3878ba70e1a2ea43888ba300aa19a4586816d0ee90156019804302ca1c3c3858ba70e1a2ea41da888700aa271c0328553065a05b458682cd02ae469202ac033024a1c2c3868ba90e222e8c02a87759556182464743b5812a0ed4019c1250e161c445d180330c86323a3a6c5b50b620e3c1c58031185d0a0e00a81d4842f16d41c8838f006a02e2019c70b0b560e441c28033050604ac4e34033842e322c408870b024a1c3c5d3870d17521c442da85b10b560e441c7838b150e17dc0198667173a12e41f480b901ce221c4ab8025181e308410486d5185100ce64587110e1e1c2c5d38a8705a217dc40881650065085e64588110e1605943878ba70e2216ac1c883850cca04ac4e38283150e17dc16880338e161c345d483850b560e4409589c7065a154c0ab85b1071600cc443821700321d3210bc7110e162e8c23182350e1a2ea4380838f06fa06bc3ba87770e3e1c8442187350f421b8c052837300d2085c113913a80671c443858ba3046a1c3c5d387010b6a0e441c780b9003200cc0d789570ef213b4391882f0d410a0e3858283161a322c092870d17521c445d185b507220e3c0b681c9155602e4118888690231c4438785c3036e17c23f8c81119e50a0e387870d04ee322c388838b06fa0a0c16286830b7a19642f885ef036e0ae401b870f0e162e9c2d885a30d1e32845cf42838e161c345d4870f174e0b34193866904ee322c0b2870110260a0c3c8871f10521a842748b8502e617943f8481399161c3c3858ba70e1a2ea433487f1049a0e2c1be85c319ea204615c880f855200da3f8c70f0e162e9c3868ba90cd2310c64587110be207243efc00518491f663f885ba8f9b16ec86783f68e9b00943a647b98eb221143a2478595b601bc5cd477d8e46204a3a6c0e712ad1c6600880b6868b0e2c1c282a0846304540f286090096019c62041ef8d420f4441788150f7104fe008800280fb0e3c1c5912e806f1c44387870d0e161c045ac8b5316ae00dc595845f09d2172c09f8aa50462182432588110e421edc1e8807d00861c2c1cc8937006e2cac2da8391071e006401380b910fd01f6385871116a600dc595845f0e1e2d5c2e5870d16b204fc55286090e0208c4325880f0e3e1dfc03e83451a8619a4583832b07160e140f78165054104fe385807d0e222d4c3878b57006e2cac2e583450e1a2d641c583850e9a19a4583813f165e181c69d82a10e221c3c0b685f6827f1c2c3878b57073224dc1698159006e2cac274871116a6117c38c877d0086016c02c89af10fe08dc3e687330e6a1cdc38f87210e461d643a387a30fd204fc06c477d8e321c2c3878b570e1a2d643a68669160e0e6449b82d30e222d4c01b8b2b0b9613a422f8345071e0e14106816502da0f4453787bd046a06bc3abc7270ef91d36385870f16ae0e6449b82d300fa1c445a980371656172c274845f068a1c345ac87011a861a84303882f165e1c8c3dc83d10e331c2c1cc8937006e2cac00c80270e2a21fa2a4c1c902e101f6385871116a61c3c5ab80371656172c274845f0e1a2d6438085b107220e2c3328549154a08c4304864b10221c84415807d0d4115262a4870f0e1a1c4401b85ef0b7a1a0c2e185f70cca0d14385838f07160e14065816d003208343c280430e161c445a9870f16ae00dc59585cb09d2117c38082d30d4220ac390871902b21cd44d7805510fe08dc053471980861c2c3888b530e1e2d5c01b8b2b0b9613a43868b590e021e043ec860710fe0164597407d85a601f22a4c70b0e222d4c3878b57006e2cac22dc5cb191501f60718936806f16d401b80190b6201f41f585c90e161c445a98549165e116c3868b590c0e153c3878b570e020e2c1c287df0086103c3e487cb0e3e1c8c40788490c960db411882350dc62a9453786650cd21c6203ec3450e161c445a9870d16b21524597860717ee116c2a7803700321c3c5ab8701071e0e2c1eb87571a76173453781d703aa17140cf87df0086103c3a687c90e3e1f942cd807d076b07e4030407d8e1616d41c8838f016e020403e83b48fbf1c2c2a48b2f006e00642da8391071e02e4451887e8eaf1c2c3888b530e1a2d642a48b2f0c0e00dc00c83450b460e441c7838b070a0df400983b302a246a46598b45142a031449b4549872a1c2c3888b530a9229bc01b80190e1a2d642d883910716) (ReplayFast.packedGroup 6 0x122426a42138e221c3c386870b1632084c386870b0e222fbc387856917d907a63858711073225b404f80f900061c345f7870f17da07a458c866919220e6404f870b0e2225b407c800303d21c3c38682138d0607b6388870b0b62168c1c5837d0cb20afc26a88da83d31c4438585a307220e2c1c2837d052e028612d80bb006e05340618a4e813f0e3c1be81ed044e03e4050870b0e1e1c445f6839912da0b4c276815900860e3c1c5806903d2006405480d9113200e401d874707be1c840e7873503f2027c1178ab483d30284388870f03d208462e0910083d3302464e87110e160e3c1c58caf03aa07a20f6cc9d0e161c3c3888bed073225b4169815900861c345f7870115f608541098211189a2394414816503f22ad419582ac83d306a454e40a181f21c2c387871117da0e644b682d309da05643868bef0e0216c42d5838b070a1c5c00c80d900061d2c39288310142172435086650cce19a45e48b190972069e05f829a81431c2c387871117da0e644b682d309da056438b801901b21d1c39087e70e8a1c7c3bf87590b460df41c880a102a2293c6268ca5193a0e3c1c58caf034e073c1828c98834f1c2c387871117da0e644b684ed02b2010c3868bef0e0205940fc8ab5065607a40f6822f034e00cc44c8a9d005e00d402b8b9513ba0f2c2a98121026e166a38bc37d01420e3c11388d88143327465288e7041e028441481f902e206840bf876d0e2e202431e85f921a632ca050c06901f21c2c387871117da0e644b682d309da056402180190152036444c803900761d1c0d083c90e4205fc39a877101421c6c22c87b30749239e385871115f62364472c0690e161c3c3888bed073225b416984ed02b2010c00c80a901b222643a3822b0e421cd404f48d9905207e40ef482998123274388870b071e0e2c0e68c9903462a7207cc70b0e220e644b680f91052004c03c807b177a23646528431194e077c02c840291b31c2c38880f9073225b441480130022237a414c70b0e1e1c445f685b507220e3c05b800f001a00b401587850bee237c6574791871e0df4152428780021c44385870f0b460e441c7838b06fa004c00a815103aa293c2e088d90bde2f648ac80c5177a01b462640f98e161c4444c80f9050e117422c8461005e2ef45ca800122b216d42d18419089503e63858711073225b41158233045e2bec54e8ab5030e03e4602800f11be31aa143c70b0e2222643878bed073225b416984ed00861c345f7838f0716238c00c8027004a2e5454e874d0b9223940e680f9156a01841438667072a2f22143c70d0e161c445f7832b02ca1c3c5f6839912da0b4c27680430e021a84414871f0efe07a207cc01907160e3c3858711004a2a7447281cd02ca009c5ca874d0b921c3c5f682d309da1c345f7870101f2032c58c86690f220a1a472c7110e16168c1c8837d0022061c625815115f601ac52740f98e1a1c2c3888bef0b560e441c58385065a0c9c19089dd16322dfc09380cb01f200440c38a4f189601ac57d48e382b2036c05388e18e8e20b439a48df8e221c2c2d885a307160df426c82bf11b72f64063803691b31c4438585b507220e3c1dc800f07662ef405b8b951132009c0368c0091af13145ec48d38fda1d2a468c32d024512f633484bc919f33d465a838b06fa1e5e15f82af006d1e16388870b0f0a172c3cb47858e221c2c3c28b9491930e3c1c591828463173411848c58b361cde3a3882d0fcd1c8e3918736917f16c42d1839107160df48b9800b02a122f62188bc09177036c3dc812291731a64456c789103f20e440f48a985e24242453c47f21e6094a452ccb31a120e2c1be82bb11470aac01b460b8b62168c26a860a910f0e2c1be82b690ff0e3c1c2805f0419182e388870f0e16182a06fcd1d098634ca019c7110e1a1c2c01980df17dd1fc6684838b06fa1fc2417c0b911311e5e2e88a9c8f0b1734542471992de1a3c4b4460b846a181c5f684e18d1e2f6211ac70f0e1a1c2c5f8868f17bd037e3058aba80671c44385803280ab1c4438785f70e162fb44b68a9d172a17440148c1e8067181c3068ab4805f00bc41786650e62010c02a85c900661c3c3858ba70e222e8c38085b50b460e3c1c580df0732255c0ac84ed0d4220ac3908735046a1c64443823708c6029c051801900d2073400a818708a61e1211ac0550e221c3c1c5837d0be2170c15f8385071600cc417870f00aa1c3438885f10b7a1a0c14b870b17462a1c11a8ba70b921994017870101be0e644ab84ed0d4220ac39087a102b200045d487970c122aac2d58391006e09d40ec830f15b6049c1a589c7065a0dca06fc055105e00cc38587110e1a1c3c5d385b10b460e2c1c2800301be17c42de85c10d060a5c12d80bf006e134c3478b9e81bf00cc385871117461c345d487970c122aac0018055105e0e141c787310e1e16d42d583910716138432d80bb0d06049c12d805f07360fa405b81cd0446037a270c02f00aa20bc33280330e161c341c285c90e1e2e9c38085b10b460e441c582970d0619641cd83d707d213440738b9f12ae13840ac86a110621c943a582cd006e031c06b42cd87160df415d42c9862e078a017c0330e161c3c5d3838b070a0b4416682c9150e2c3401b802f0006096c14b482f905e0934019870b0e1a2ea41c280550b921c3c5d387010716))) (q (ReplayFast.packedGroup 6 0x16c42d1838b06fa08a426a82bb078a06741ca88ae810b0e14387870d0b62168c1c580850efe17142df86590cb60a5c3a586888eff0e2c1be877f0cb602ec18787a1857e09d23bfc70f0e1a16c42d1838b070a0a5c34486830b7a19643a5c39509aa0f12143c70f0e1a0e141be80f7050e0c5c32d868304be000a143c6570b7e18b41c2838f07160df42e2918081ef16ac1c2839102521c3438587590e96078407b8213199a1dfc0fd828713c2276c35989be8427084c4ed89bf01e226423bfcc33001232ea143c7590e960a1c0f181e100aa1c2c2da85ab07220e3c1c2837d08560834394801d044e204410987611991084e1098a2901da2de23b0c643198d0a1e2d58385072204a402a87110e1a1c2c01784050c3e1dfc64786070ec20a1a3bfc0550e1a1c2c4f089db137e1acc3038d468ec32fa40778b828eb31c3438586570d951d2e2d585a30a6e1964387870d21e21a023a3d13900051ca622284068e4303c4666471f8b620e442b6c38b01c600ea2b5c7110e1a1882168c5cd05a213968aa864a89930f6401e42ad80aa1c3c3858b810b9a29e2109c0ef01d6292a042c38f070a021207ec4510785027e67782a91a090156388870b0b560e441c2809f00aa04ac4ee4055813e1c2c38885b507220e3c07e80b911320154017804d186100ce313803318810216092820c80ab1c2c387871117da0e3c1be8385071603f48d4896d0b6a0e4404f80b911321c345f780850426199c3348bc916320e545ca8055004e2ff4025853f1569084e64880858b6a027c04285ab08561814385870f0e222fb41c7837d070a0e2c63580fd235225b42768391017222643868bef065a154c0ab87010b62168c33282290dc6210c38f87e509aa2f6426384c9187a307404e859a82830b340cb40fd8e161c4400c80fd17920e644b6870d17de154c19682130e1e2fb42768140850f330c2058c3284271c4438585b10b460e441c5837d01d2053452780ed0e522f9207ec0850e1a1c2c3888bef065a154c3878bed0e0216ac2d1839106fa199c27280fd01d2053452780ed17ca14e429a86ad08f21b7c42387210fb6129a07ec70b0e1e1c445f6870d17de0cb42a985b107220e2c07e84e50283055c16980db0f72047a042c21302821c44385808517ca14b463582870e221c2c2d885a307220e2c1be80030016003c0a884d3149e2f6406280fc850f14c4388870b0b620e441c5837d227244f40718a4f050e25b2109c1410e221c2c0428be50a6231ac1c7838b070a0df48d4896d042644e489e8a4f050f030c15d803684271c44385814101d20a1c1098bc8850f1c2c387871117da0e3c1be8385071646a44b684ed0e1a2fbc196855302ae199c08f875b0e421f6c25442138e161c441c7837d070a0e2c63591a912da16d41c8809f017222640a0808517ca14b42d885a300060ab42b58025153a0a1c269821317b20314527456b8e161c442da838f0722027c05c889917fa01341ca8730855b1c2c388838f06fa0e141c591a912da16d41c8809f017222642d885a3172a01540138287183a134c46b8c14810b050438587110b62168c1c8837d055a15b42b8856b177a293c5ec8151010a11140a484d28427168c1be839102a21c4438588bf0026004410942ad828203a404f87110e1616c41c8838b01c60ab46184141813e1c4438585a307220df40a68a4f02822f94076857118660e64156c96d0e161c3c3888bed05a613b43868bef065a154c0ab809f0e0216d41c8838f023e1d6438f87450fca036c2cd8019013a20ba0a0cc6f02820ab2394c72901f90ab615680028e531c2c388837d0b4631ac1c8814d149e16c40628bd90e4b121426a41418e161c441be85a318d60e440a68a4f01d62dfc1c28141062e14ac06041418e221c2c2d883910716099401b80e302810ab6385871106fa168c1c8814d149e31ac0978c4b0e221c2c1c7838b070a0df40058013002246a4109c8df12d907a6615800918a10506061896c81fb038c4b640f9806600ba04fc70d0e161c445f7870f17da010c1cc896d02b213b416982ad04260ab4385871103d2293c07c839912da05642d58391070a049c07480fd013e000c5bf884101fe0d1c3948be50ec215c40a0409f8e1a1c2c3888bef0e1e2fb404f8b190cd20c9c07c870101fa000c5bf80ff17ca151435986de855b1c2c38881e9149e0e644b6838b06fa030c01b82bb0e221c2c1cc896d03d2293c0628bd901f216c42d1913709a9027e07c809f000602fc12d82ad006d1c6e34e8cc688f711ec648409f813e0e2c1c2829709c307e40b8432b82b222ea04fc70b0e220e2c1c28297053605940b68ab5013e00dc11482ad8e161c3c3888bed0b62168c26a84e084531c3c38684b30cb21a0204fc70d0e161c445f7832b03d2293c04f870f17da0e644b682d302b2010c380818515f60d4411482ac8e2f0dcc06c87a1079720b43a341e981f207a400183058b460e441be80bb029907a61c5837d057600dc07c81e90005084e4ee855311a21ee406b41ed8f420dca0f4c70b0e1e1c445f685b10b460e441be868f17b2135405e814c81ef168c1c8837d029902862d58391070a03dc093409f81f21c2c388839912da168c1c8838b070a0df404f800303d2084c0f680a1053507b6388870f0e1a1c2c2d885a307160df416281ed056e1a0401b80c717b2) (q (ReplayFast.packedGroup 6 0x89a17bc15b009a154409142a582ae0ca4025812284b709fc78c423585a613b42cd873701ad01ee27a80e2806300c4001838b00f600441be82bf0469062e0c58180846b1c2c386847b012e2d6411a80e78b62168c26c403188f600c4386870b0e1e2fc41c885b107160e1417b8c9107d2039c4b882a5179a19ac58e829b04b60c145ac8c6b0186294a152c0310b6216ac15242f7806216c42d5839d054b12e405f848905ed0846001800b07d5069e11181e2812f1c44387821080f7025c0d383d7034e01ec04b870d0e161c3c5f88055071e0e2c64585cd15460f640eb41a78e1a1c2c3878bf100aa2e642e58c8b0e1e025c38882a4812b318c34e8c5e80f7025c03d80310e1a1c2c1c885b50b6216ac1c7838b070a025444f80b7016a0f640d342a58b8217ba0d3c39d073612e402c8003034e05d204ac097054a0f641c882a5012a01ec2d8856c854b025c386870b054a010c22d8b9907ae11ee018870d0e161c3c23d8bf088b71c2c3868391071616c407389710e1e2fc40728054854b30c43988c0481cb13b4231823702b6172c01380a707a21cec3d487bc812f312c640870d0e1616d42d1843908a62f0a03dc5a306fa01ec006800f0b6a0e3c229822708b501ee386870b00f62e641c885b50b62168c1c7838b06fa02dc44f8097002a03940a8897114a6009c600806b044e2c0204bc0550e1a1c2c3878bf100f62e642e585b50b460a9462f8d19012e349c226843317850a962da838f00f61c4438785a306fa17dc22982a508b71c343858bc30efe015204bc70b0e1a16d41c78391016e227c02a870f17e201ec5cc85cb18be307c04b839b083230fa03dc74d00f507be60a8097187101ee386870b00f62f0a092c7ed0e7101ee386870b00aa16c42d1838f06fa18cc58082270322005409240318e1a1c2c3878bf100aa1c0433280310b9207bc1cc897102b20b4c27686a1105620b439a845b008601ec016889f046e118c0538027004a2e64551874d17861e443bf474d8b6a168c1d78452805b1c4438783910b6a0e3c05b802d005617da03dc45b00861c34385870f17e219940f7839912e20b4c01885c90e0213b4350882b105a1cd40ac805500d2117c44f807900f62c043198bc288bf08dc23180a288b71c34385870f17e219940f7839912e20b4c01885c90e0213b4350882b105a1cd40ac8055072216ac1c5838502562784118889f046e118c22d845f00d2004405180a500960134013802515762ea45cc8aa301960e54344445f8e161c340f78231113e1d3422f477f8c662c023a6cc310e63025c625445f8e161c340f78231113e301422dc055046e1c04386870b0e1e2fc433281ef073225c416980310b9213b4350882b105a118c39a8159072216d42d1838f06fa0064007800d001602940a88453044e294c5e18071160108c61c885b5071e02e400580b483df00c411883e90e1a1c2c0f7839912e107be118870f0e1a1c2c5cc80190cca2fc402a870105a607ba118c23100620f5c386870b0e1e16c42d1822909a61f9c32d8683046a2d6412d800285ef1c3438587b884631c34385870f071616c401887110b460e3c1be85f70bde17042e181cd058a0ae4092cb5909b208d2018c031070a16ac1c88125024e000c05e80bb0e6100c6332870d0e161c3c5f880550e020e644b882d3046200643bf8231001e1c34385870f17e201542d885a3006208a455184d30b9a20a2118c70b0e1a0e644b8870f17e201541c885b50b620e3c17b8b990e9a0fac5518013046202dc44f41258e1a1c2c3878bf100aa0e442da838f024a0e644b8845f05ee116c5cc80b90e9a227c1188aa288bf1c34385870f17e20e644b882d30cca0154380801908be1dfe0f78b9888b71c2c3868125072216d42d8838f05ee2e641f5877f002602dc02f41258e161c340928b9905ef0154386870b0e1e116c5f841258e161c340928b1d0e1e2fc402a85b50b62117c1f580850efe019446482f715451dfe114870f0e1a1c2c2d585a3072a106434086571912325464285330a162fa222fc3d904523224640870d0e1616c42d184c309a22f7a0f7c45f0b9613a40f741258e1e1c3413b86830cb608a4344870b17e2015464585cb17320e545d481250efd20a668c8d2f195e13145ef47e78e1a1c2c2d885a309a61ee6166823516b117962f285be8f6716d42d184508e631c34385870f17e216c42d1838b06fa135415d8bdf0d1e00da143c55311a21cc437140338e221c34019802e810b021401b838b06fa0a1c15d875f8176000a3a5c3d90735021614381490109047e1878274810b0e442d883850b5604ac04280550e1e1c2c2d184d5046a1d2c304811f13be1a3c4e9474b8e1e1c2c55c868f1565047e2d885a309aa19941c8838b01c61c6411a828701d205643808553065a1b8c08f87319096182e3f6875e810b0a1c388870f0b62168c1c8838b010a0b140fd874b110e00dc3f88003017a182c07184d50e621ecc0b687190fb61ee42e085f08fb70f6401f47b98e1616d41c8838f01721f6c3dc88948fb71c3c385868f018e2a8444e802518111c66387870b0e311ee602a870f0e162f741188a948f671c3c38686890d060e542de83c48c1702f4305474b850e02140fd82c50e9600bc00180bd0eff01542d885a307160df426a88a50576181c11a80368e971714162870f0e1a) (ReplayFast.packedGroup 6 0x39c4a880bb13ca44e42d884d10e1604a447a88db0dea2dc2094c0e7006602ec12f8128919f1bd428784c717a904a62d885ab0b7a1c3438786830972168c268870b13ca254437a8031119e2f143368b1281f30abc2638b3c806700cc18788f2806716c42d180e709a21c2c2d58537006601e66918d1519821bd4287895317a900ce2d185ab01ce14dc4fe8033080e014e04380028067039c4fe89e50b4616ac388870d072216d41c2844b11e607643108033000601e4093805c80671c2c1c885b50b560e14094842b01f21bd42188aaf139600cc029802e93fb039c0f182eb061e27f46918d15198217fc37a850f135d27f607381e3061e168c2d5853703be16c426889e50ff61bd400185bd0e160e2c1be800b057e254413887b9006e032c4fdc17915291fee38587fa93cb168c2d585371a72130c3d08407085a0ea43d688390fe632fc87f8d468f431e841798d2c93c7180c857483799d629dc65e47a19a72333469681cd8a1a444a073c5bd0b56168c05f80e70932127441b87a1061e07640e68538840f17fc37a89ae839b1c4438686210b8e1c3c1c7838b0006002c0438403072a17dc0e682c5192a083c37a8031119e1b5410349e1806e18bc59f47a18b7a02fc3d04837817e0e2c1be8003106e0afc6528d2319ce0abc4efc6f5006d20de2de80bf01ce12742d585a303c60c3c29c82eb03be171c28184990e221c3c1c5837d00160afc13880cb0bee0f241ca8403085a0e943d68839106e32544eec5ff0dea1af207ccd290dea03e24e9c7f3197d271e301851107f523d6386870b11ea2daa4dfc23118ce316438585b50b460e3c1be822708a6078c2ff86f505d626fc2038c5b08622edc1878511189d26fe28189af8d7a427c41d499d8bfe16ea4cac5ff214925c667c838f071606840e7817f21a61dcc6a3896f8f3a25b62fc88ee92d31c443878b8f17c2174454b493d8e221c3c49e496799f2350449d891a92c30bc4663493b9a1a0a9c65c423192c21c442d885a307160df415c8457046213444a78951006e2cfc37a862f0c6223ec67c47fb99d632f437a84c30a1e2f52118c231041e0df41c582b9129e16f4387870d071e0e2c1c2837d006e1bd467c8d0d03061dcc3b5879d10721fec3c4825304ee1a0c6a48cbf04fe351c8698cdc88af0df41c582b91a46339c4078cfc86a71ebc168c5ff0dea2084404864084630df41c582b90b7a16d42d885a3071e0e140ef81e3062e02f426c894f127612742258107020202440498231001607e402c81cd05a216d42d1844b006e1a2c88342d1806e1c44387870d0e022d0c5988ac916822cfc50789a9165a299c22b8353045a0554196860705a125564a8895492c316d42d1838f06fa314c113845312c12596281850b080e316a4b0c1e305d63154166896092c72f04571863117712416388870b120a2b724b0c711189a0a9c8758bc7006d24de49b8c6692bf083c875495d966225663468bae92af1c443878bd70d1a2cfa4aacd1512a7131c65249518986132c65549118e2224424a7ca69193a0aac671494d8f0a1c4438788eb0d6229c45bd85d116b923ae388870f0e1a23aa4a5c7110e1a05e43188a9b0d5e2a5a4a4d135075124be2d185b109b21c446918d411972132c4978911952244545c547858e1e1c2c02a87851222173c5cb49478d7a454424149438b962b624a0c5cd0b9e2b5a49ecaf714b2174456a493b8b7a14b424e49398996429249bc37d07160ae46298c55101f1bd440749358e1e1c2c02a8bdd0b9a2a52499cd230e2216c42d184d91972132c1558b3e925f1c44386864321f2351a496c2a3212124a625d90a4924f130c491d10b0905246e388870f1236445c59385cd1651247e6868d390552130c38ec71d030524768908d0c813f33bc04f90eb1a09246e388870f14d629b42e58a62923343ec0c04917967e299c2e68b40922b344438585b10b46329c26c84cb15e5244e5458a8d0b9629ea488c70f0e161e14550490f8dea1902486cd230b62168c26c8cb909960aac59847b98e1e1c2c3dc490b899632ba484ccaf1a0a228e37a88a2920f168c2d884d90e221c2c69182f31972132c482cbb30c622eb23dcc7b9120a1a343458ac8920b1c2c38787b9006e1a3c57949038f7e1904403c839100d23fe1c5837d0572027c01b48fba252060a47cc5cb152523de1548d0091eb2f4c3588bd491e716f43d0c38b06fa1e82477c7fb0b7523b625d83a891d72fac54d85d11725239e2da85b10421239667982a91a11237e386803716421abc59148db8d6a1acc01848d98b7a0e2c1be80bb0f41235e2188d1c91a31c2c0188af50d662b4a43cc62f10f201b450048c98b6a168c2e2844a917f10243e646338c7218cc02a4877917e21b40388876917f01b403789fe91771c2c1c7837d189e319c218851118b2171411386f5115f01543198af4913f1c443858a3b146e18c44fe489d886a1f3244cc5110c0642ca421c5bb21460e92420c7110e1a10a430f482f82ae0b3c06d482b804e08bc02588e28cef19dc2df4829848602d23f3c6010c7e0fdc85b880c8f7b15f437f47b99596430c57847918c7a173434a477f88da155c2dc474d88ea02d239dc67f0abe1bb239cc70d05c219ec353412b82be04aa39bc0bf09391cc619686e08adb16742d0842a88f713c42c084670b71116e1c383770b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x16d4019806908a616f438c893d03c6064c13a80bb22720c14203878712aa2d8c51988370e422eaa49ec7190b62168c08484d10b6a00cc03484530b861c4438685ab061e14dc2038787122625440ec8621127a244410c80df042e252a49ec837127a351a4a8c5b10b461344386870b120a2b9c5728adf0d5e0862489c5a30b5614dc2d884d10e221c2c10789050432085c84d48bb8e1e22ea3fdc7110e1e244a084c03300d20df41c782270b4604241c582b90b6213443fd8941045a08543dc47fb806601a41be838f044e078c08483150ff60c8c47c494180d20df41c782270b4616d422985b109a2115c21c8904922f1c443878916927b1c443868bad1762182455649119a32130c69747fb821216f4386870b0d920c5428183230ff6339a47cc43919cd237e388870b15ba2366577862f15e523262d185ab0a6e1c443878ae115c62b7c52b82170b9a350245dc93d1282296c2e58a54906f1c3438585ab0b462ecc5d881290d6214dc1878b62845b339c2618cea83d31c3c0f4822c8ff7444c67547958dea1b540184787886a10e468847198b7a1c34385871586221b2a1dec2af195629dc64b434b99ce0abc65242b184be1c2c15889fb106d0c9e43d806b141d0ac6387825f0d1a20dc0bc8a92821300cc034838f06fa089c084425f99f20abc65c410987160df415f810883d31c3c488911511f104262d185ab22be078c18785370b62134401987b9042a339c3fd8cf881ef180485d4033989600cc008822301ee1c2c2de870d0d960c5436483910b460df4084852b1192053404941098e1616f438680f70d960c441c5837d057600cc1118011032e171438585bd0e1a03dc36583150d92077c2d185ab0a6a16c42e183910b6a0e3c08481b503f20fac05c89ff011d0426019870b0b7a1c3407b86cb06220c54364822303be168c2d585350b621c3c1c58385052e1a0c25c838f070a43fc877820c81ef00cc084801101ee000a084c0330b861c4438681e881ef000407b80330b8a16d42d1838f070a0df411181df03c60c5c0848103059a024c04581970896101402c8715036a43fc10640f78066170c388870d01ee07a66338c5f0dea01543218c610c42434c10081e881ef03dc05f813f006508b64888b8d0b9a29fa07bc0330b7a16ac2d180f7227214dc18781e3032609d207bc0330b8a16c42d184d10e1616d407b8c6718b2114c62e89650dea130c5ea40f78066088c008800303c600cc2e285b10b461344126817704ca097c1cc87b901ee18c437a89570433254469140f78e161c040188055006e1c64116834b02b20b1c10c8787102a1e8c3ca837305620c9c0638b12806716f4386870b137e00cc07b83bd216224da26ec37d07160ae44a78967123624221dec0f7006622ec1de85ab0b4600cc07b84dd0a72170437a80552162233e62f864321fe318226ec38f06fa0c3c8589104877b03dc01985bd09ba12741de80028f3f1bd401b878519de0abc65744dd80661e7c2e0870f0e16137420383ad088a319c62f8c5d189e1bd4287805517ce172c5c844dd806603dc26e88bba162319a26ec4dd0f3f0c3c46c44dd8dea03dc019821721621c2c2da85a308a2316c45d8bb6842f085c3cf8cc4842f143c2858cc2824f1c3c385805517ce173454c40f780660e442d8838b070a0df400080f7126e049c89e8345088a100c04684dd017a124418b80e30782078402c82170e2913761a28403071600041c885b10b56168c29b810901c6078426a80590e2a0f0410bc2170fb50d162d585a30a720ab605e8532824f0df41c582b9070a049c05e8317129e325407cc8df11b603e2093c5c106fa0e2c15c894f006e168c2d884d50e1e277c6a08d391972131c4ab8b410c6217344b88a6681f31c3401b88df0d622d2a07bc0330e1616c42d180bb227202fc26a80f718ce313c62688cf18b903de05d9139017e03e439480f681f3168c2d884d50e1633e465e8c9d119e33aa07bc385072216ac05d8127060a44e42e0870b14c603dc6a08a69198d03de89c80bf0b7a0e2c1be82bf04de168c2d884d5055a03dc65c80f91a7103de2de838b06fa0afc1378385072216ac05d8127060a1c2c26e864314a60d1407b8cc914d31bd410940f783c202ec00082010dea03da529d0d3191d1376388870d00aa2f8c3588b72855b02ec05f81e10b8216f452984dd14d2236c37a82ac94a702fc05d834521a6294a531c0bf0b4616c426a9139017617043858a631a82331c65788cf1a5d298e05d9139017e16f4386870f04be1a0c2d885ab09720c140008a6303b2024c1d6839c94a7294c5344a638b4616c426a838b06fa0afc3888a6314d6190c02a8b470d222f3a535c7110e1a18846474a6394c629a66668d390a1a34b2531c7110e1a1884529ca5314bf190c52cc6f500a9294e664850f1a6500ce2de870d0e1600cc4dfc6cb062a18b463c42318bf2436a019c231006626fa527c503090528de204839a9403254c3d749ff87fa0e6a4fec5ff0daa32fc35d914f0fe9279632190ff19e5272e0ec862092d318c431788fa9297190c5da48f58f0a246c318894b12d233ac2878cbc82531c343858bb117661abc5d540e7a236060a03cc70d0e1623d446d8b710d5e2dba019c70b0b62168c07384d1006602ec89c812900f10d4e1a983a892a7208440448f38a1a2eaa094c0330b46) (ReplayFast.packedGroup 6 0xcc034802d000521061be801d07160ae40198069071e089c0f185a30b6a114c1918ce712ca07a48564721941e01b443d401d80de042405f801d031e000a00ec109017e01bc1c7838b003a17040ea8071801e000a00ec03300d20df41c7822703be168c2da845300e21e1c2018a75003a078c187887880e30074019806906fa0e3c1138070803b18cc1be838b057e007238cca3b00d6223a193ca3900d6223200ec03300d20df41c7822703be168c2da84530e3216ac0f1830f0e4214e42018a75072200742d884d903d21c3c385832712b22eca390c109017e16f42d885a30587136424e41e98e1e1c2c0f490bf006d07a63458691166901c62d185b5006601a4229838b06fa0afc464406f806601a42da85a30e42170c2e2845300e201bc44481e90586065400142c38e42170c038806f03c60b0c18a8d41059a2422161c5c30b8a168c2da803300d2114c4448391003a227a0f4cd05021200cc034892f017a0b346578cc7055604bc506406f8e4201bc0ca81930b8a168c2da803300d2114c08482c30f0a1fec48d87870d22101c0f4849100050b0e390806f032a064c03885c50b4616d4019806908a6170c08483910b620e3c1c5838507d608a4071829b007205cc05a884105861e1c42fc41908050b0e2d185b109b21c3c161885f028224d44ac891690bf190c68e41418996190c659406f80e21c842e285c30b6a16c403783eb001a0502038c7190e4217142d185b5006601a422985c300e234644448d410bfe1bd442f820f0326190401b880d226a26fa42fc0330b8a170c44485a30b6a01a4229870b0722078c187801d198e252c51d40718e42042405f89fb0b8a168c2d8878500de064c48d869109b207a2037c391006601a408487210b8a168c2da84530ff61e1c4b3801d08061c440ef88bb14ea01bc038886f10ca173c42f49fb8b8a170c2da85b107d6258600680028e4300cc034838f06fa089c390409f92c2027a49ec93d11f521f6509806d10f926fe387870b21820ea24b8c69d0d2d2216516806d11091fee38887fb12e217442e68b8692e31c443878bb90b9e2e2244fccc7113e252e0978cae90f30e440198069003a1c44385843910f23304652812f14051c860848721129617044df87b912e20ec410488bb19dd26fe1c5837d057d25c62e087b9076222ec3cf8d4092971c8401980690e1616d42d1838b06fa252c22988f915ce232437a82b90e3233e24b3c52d080d252e390838b06fa0afc2d185b5006601a42298109041216f4387870d0e161ee446487870872101c69184850dea1a040188aff15d6199c68f48c9958a1c3c3858ae70d1a2b8a390c1e300661c4438787210b8217dc1e488c91296339c47c83a50f5a20e43df87f312ca0c544ce8cf892cb16f4386870b070a0df418b86c911b2140c674860107f524f63458b349193078c187870f0e221c842fb85c10b4616c426c803300d2042405f87190b4616d422985bd0b56127424c8539072a100a390c1e3006601a41c885c7129618cc39088c9062a007465e889f025e3272390c3ad127a1c824a5c2150065236608485bd107b1c3438588238a561b221ddc80b1045049e405883c8213236425d81090b8a0e3c2e0838b0776049c0ea800f07b20f02093c03300d204242e2837d071e089c0f1812712960c541918c78929704241be85c50716049c15c83bb006601a41c7822711b212ec2e087b911931c3c3858633042a33bc67c86f500aa2f042e68a8e824f0eec0198069021217141be838f044e078c2e085ab0b461c641878537080e252c10a88c9086a349c69686f5042e049a4a5ccef19d633a467c850b0dea049a1ddc03300d204242e2837d071e089c0ef85c1072216d41c583ad0776252c0e781d503f202d438f494b806601a408485c506fa0e3c11388d9097617041c5893d042a22ec3dc82a30572060c38c87731a821e742ff88ee927b0e2c1be8cef0f0a1a4437a891b19f2457c15c492f8722168c1be815091bf14c431648d98b62168c26a88df006601a408485c506fa0e3c11387110e1618cc46c48df806601a408485c506fa0e3c11385b10b4624bc46f803300d20e3c1c885b50b8a0df411381df0b820e2c0e781f9016a075400783ad0e3d24be0198069021217141be838f044e16c42d1872111bf13544824721806601a42e2837d071e089c2e0870b07160eb41db81e919de08543dc8af305721bd438c8d4085870e2c1c282970e221c3c3868bb9177615a458741098b4600cc03481090e1616f438682c30d960c542d586c90a6a16c42688391003a25542d185b5006601a422984030b861c840c9818912ba222449a862f12ad222621c8d188e4300cc03481df11be29d449e8a3300d62222161c95502120b0c0f181950312064c0f087210b62168c26885c30b56252c29985a30b6a00cc0348453080624bc019806914ea0e442da85b107160fac071803892a31c44387870d0e162d8c5d68bb3175e2ec454485cd0d6235024a5c5a30b6a00cc03484530e1e1c2c203878712a10b0e4aa8721070a0df418b85b10b46042426885b5006601a4229894b032606544ae87870586101a497c92f03d224224aec70f0e1625464ae8bb292971c841c2837d062e16c42d184d10b6a00cc034845303be24143c38403080e29d408388df127b01bc038886a8e4316c42d1810909a2)) (q (ReplayFast.packedGroup 6 0x122c1ce48c9803a124c2df4141805a33bc37a89e500a901f62d185b109b200b43cc85b50b46112c464807d113e235c0a0483f8d7a20fc3e2414182820e2c1be82bb03d1050638586f5176501f601687990b6a168c22588c90d5a0e442d885ab070a0df433080bf0132136424e8539027e0544085812b11ae01f446788d90282242a46cc20103c1235e3c3843118b5233e386870b17622d8c3588bb291931c3c3858cef19d21bd42188bc10d3a08a467a483b8b6a168c4b3889f08a51fc61618798813302fc33085b10b56168c18780988f3325543cc883b0fe216c42d184d10b6a22ec0f1822308a61bd445ec70b00aa2ecc21c88ce917716c42d184d10b6a0bac44f8453080e140c37a85ff0e162ecc21c894718b9227e00e82cd0f4120ee2d885a309a200b41c7838b19de08b437a809f126a434c0e747f18b62168c26886ad005a16d42d5844b0a661e7c4aa87f0906f42ac1fd47f18b6a168c22581290f0e18cc2188c5b04461bd448a479f8b56168c35685330b6213441168ce9086204a23ccc01d0b7e1e7c10b85b10b46134435685b50cb61fc40f1822308a625543568799012a10e441b47f1803a16d42d585a3061e099c29b840708a61e861118011033d085e2d885a309a225542d585a30d5a14cc3858079061e085c37a8bd48f3f16c42d184d1005a0e3c1c58cef045a1bd43cc89350d3a073c1628cf48f331ab4387870d0e1616ac2d18bdb17ba1ac43578b6d17a21dce18785368ec700dc65c8933099625a2397c0370e221c3c2da85a3089634b45e382f312791376420862c8647173c538407d80aa1c44386807c841325bc3b9409f80aa23fc32187f080fb2d9c3588bba805b00b404f80bd02ee00742da85a3041216fc330832312ce114c03e88e709b90c8e0bb837d071600b400e85bf0cc20ae432c82090e1e16d42d1844b064634b46868d411a920bcc154869d16690c8e2da85a3089605dc0168209003a16fc33084570cb20c8a38cc5bb0fe61fe441c87e30f5a1f14252c3a5223210241fb432382ee0df41c582b90e1e1c2c37a88ff006e0aa46858cff0d3a22f204fc4a5064605dc316837d07160ae4016801d0e221c3c2df865903c6083c04f87190bfe34346a482a90d3a00dc3148b4e8e3305dc2dd87f310721dac4a78182894b00b4161c01d056319842df40998a720b0a016c5b10b4613440bb870d071e0e2c1be8099005a0ae415880e903c6083c1138069129e255401b8183163e2d0c3b883490d620c843f182f50e821e644228763094a2fd465286f702860342252c177129e0df41c582b90b62168c26889550e221c62158c17706fa0e2c15c85b10b4613442d583850c5a14dc22b81e3041e07841588d0d0f42333448e8219123e101415480ef094a26a2158c5a30b5618b429b817706fa0e2c15c80790e5e03e2016c01d0b7e1c3c38585ab0b46042432d802d0a6e20ec158402d821202642d885a309a205dc1c7838b06fa02ec0f1822700fa0afc4aa802d02ee02640f1837d071e089c05d807d11ce1e7a446c0bb0226020c001483b82ee026408481e3041e168c2d58537111a101c216883b043201ba41dc0990212168c2d585370b62134441d488d8b4616ac29b85b109a21e8441dc95500f102662d885a309a205dc388838b06fa026415c8323062a115c41d820f129e255438cc9e10e3120ee0bb8323062a16c42d184d106fa0e2c15c883b0c661ee241dc17708ae16c42d184d110762554482483b82ee0df41c582b90b62168c2688711085a253c4aa87190feb00dc3188b3e813300742df870f0e1616ac2d18109061e196c29b8099056334646918cc11a2a347c37a869d0a1e2f9a04cc5a30b5604241878537003a16fc13585b501320ac420381df00a6114a158c7110e1a02643108109061e00742df826104ce09ac32d82eb02ee0e3c1be87a1111a085c107822700fa05bc2ff85bb0fe61fd441c88210ed620ec0bf86bb216a336c36a80df11ae265204cc5a30b5604241878537003a16fc133826b02ee16d40ec82b110721eb44468407085a02641d283a900fa0f24488821911ea22ea158c5a30b56042429b85b109a205dc2da87f3111a101c216809900fa26746a082190f720ac448b488d8b4616c426885b508961ee43198912911342843c4487b862a1b3243ccce70e1a1c2c2d885a309a233ac11683a90f5a20e43c487cf090611fc281887904aa0bac46d86cd19f121e624f870f0e1a09dc3448cf50d3a21be3368bda90831c34385831511be1b32397c4c311ed1c664a7895511f51c5600e911e892300742df409f9a82027c68243bda2b6060a0c7c7e30e5d063626583a882131c34385865f0e2901be47d83bd04bd00ce2878482805b350412f8916803b0424016838b0b8a01bc1c785c103aa003c0e78003017a00744a7837d006601a411381e321a60bac1918cf3169a338a016c02d00de06240c7810903c60524019802d00de063c00e85bd0e1a1c2c1c2837d062e1b2446c87870006168c2da803300d200b4229806f031a0624084849103d22412016c01d021200cc03485b50b460e3c1be8453044e078c016878711f2259c191402d806601a41be85a30b6a114c08483910b8e210405e815100590c9e3b983fb0f3a1f1a016c37d003a0e2c15c803300d20e3c11388c90e221c3c385802d0e320c9c3468bc6805b) (q (ReplayFast.packedGroup 6 0xdf44b38317042e0782161c06f07160df415d82c285e718041fb42c98bfe243a161c5a30b6a07a422985b109b2235c0a041e9825200741c5837d0f420aec0948011226e014a094c053003a04a415884568253014c2da85a3071e0e141be81e900de04a4229822712ce0b22094c5b10b46136403782c3129e0df41c582b9025200da161c37d00de07a40298385058614b418b81e3010e232400142c38b62168c26c81e900a61014037802d003a1c44387838506fa0b0c18b80bd092e0e542f742c380de0df41c582b9129e03e4686876319f1097e10781e2845b0a6c0ba42198cb216fa0f4c5b50b46112c2d8806f09b20df41c582b9129e050401b84310dea34b206fc94f006d01be16180538b6a168c06f8d1500a601bc2298403080e105c2818d1d0bf216ec3fc87e30faa2554241406f8432014e029806f01be042467e85b10b4613442da844b113e1f1462c40df8b6a168c0f4822d08a6101c28180df087218ac4938c5c81bf07a402985a30b6a08b422984070a0600b40378403082e04242d884d104be0a8c179834b05d642442fc80df0e290d2e00e87110e1e0d2c0f14715803a1c443878905069706142f842f3a226340212fc22d0b4616d422985b109a20502116c1e90433014c016806f003a088c0d381df04321b1c2df421990220e3c1c28405082e085e20c820c83d301bc029810911f101be2d885a309a2014c08485b507160df415c806f19fa339c154862d006e210422581298282441c317868b12ad01be037805302120df41c582b90b62168c268871112aa253c01b8b3f0252140c46f8ceb0c5e444a094c1090e1a1c2c36682eb062a18b46718629212101be02981090d5a00b400e87110e1e07a42f785f1079206844aa894f0315014e0298d230e160e442da85b10b460df426886f500620154094821700de114c62c8403082e3474304895502a22acc5d98a4314ea01b444a406f803a01ba10bc12900a6348c37a8d150e1616d42d585a30896344429988bd0a1631645db8223115d04a60298d230dea0e2c1be82bf069600da029c5b50b460e2c1be805308a604a410b8219057608b46868c6708722432116c5a30b6a114c2d884d107160df415d89551176233c21c8c551146313210cc5a30b6a114c2d884d111ed085e01681291022168c2da805308a60e442d5838f070a0df410b8403080e14dc89c830f03c2105c106805b02a2042a10bc5a3072216ac1be8533042e1fc418780bb02a2044a094c053005a04a449b8941087208b410a87148253014c1be838f044e168c2da84530b5604a4203877303c504a6029837d071e089c2d185b508a616c426882170432235c4824053803a014c037c0110f42069c44f82650005014e2d885a309a21c441c5837d00a60ae40378cf91a1a0864154803712d22cfa037c05306fa0e2c15c894f13bd014e09485a3005a0074388870f0b560e2c1c2837d00a6101c29b9139061e078415f85f10b7e09b432d853e80a716c42d184d1085a014c179821919f21c441c5837d057e097c3fa806e80a70c3c05d805303c50bce2ff8955214904a62da85a3089604a40d38823113e0e442d1837d10f104a62d585a30a6616d4225838b06fa0bcc15c812919f23434154872e82530df41c582b90f3e04a4218880f19fd04a62d885a309a2255409442f38b56168c29985b5089616c42688217043234b43f882f3061e2234482462b8c6a18ac02a47c58e1a1c2c68887870c0205042dd82a30ff242443f182eb0f8a1b3428183fa805b00b464048f3882e100a45ecd231a2a1c2c2d585a31a2214cc3c3850b176d21e6187814c907702f409f482384460044049448b8bfe10e485240998a06101a04ac50b222101f626290a4805b1c343858099012a00b432e8822805b0254483809900fa00b42da85a3070a0df42458cf88fa710e48894095813221e4485807d0fa620ec2d885a309a20074388870f11e610e462e84c3117a18bc5eb918b012923ce483887911e51f4e03e802d0fa633e2485c90700fa00b4485889f0fa7026443c84070a0616c42d184d1005a0074388870f0e1633bc1168ceb09061f4c40587f70b7e195c67a869d0b762f5c3148bdc9217227c67c4879920e168c2da8453085a227c483802d19de21e46714907803a0ac4016807d021233e42da85a3120e114c41dcc67087220ea483c01d11cf088c3d081e304ca04fa04cc07d005a00742da85a3089607a404c8907113e235c3cc8d2d0c0224a44734907813200b403e81e911f316d42d1844b0b62134444f88f791ae239a47ac601215d23ce2d185b109a2239e1c5837d0576050241dc5b10b461344388870f1a8208640a08baf120a2eb42e6818515111fc62da85a3089634b4179883a813300b403e81e90b6a168c22585b1021234b43f882f30cc202fc04c827509b232e448384cb15ba06144a847f180fa042401681e90b6a168c22585b109a21fc446b8219120a20ec0a08185061e254241dc5a30b5614d42d884d11a5a34e410c88f319991fc62d885a309a216d4225822322be34b410c82f312091e6632e85be83d316d42d1844b0e1a1c2c2d8838b06fa33a467c86010862042415c814109a219743648503215d05060f4895c80fb16d42d1838506fa1ab43cc807d02821fc4245c83b062e078c1118453080e232400e85b50b62000c00685bf07d6) (ReplayFast.packedGroup 6 0x121c1148b0d167218c45634b298dea34e2593c6f51a912c8e18781e2963f18043e64b1d8dea325258cc6290b752c4e2d885a307160df415d866109a917668a2879f0bb12c3e218860110850fde89683f6961b199c6a44b07836a2bca580c6330e221c3c3858af70c5e2bfa57dc41f08052bce006819a8eb334f43ac8d4095e3155429c4aef847e1942575c015033d2b9e1b2814e95cb13dc27783be95c70f541ce4ae18c8625743094add8cba14bc05e849a95b71a742ea4ad78126023456ac23d01712b4e2638482959f10c41fb4ac989860ea2562ccaf195a0e4a55dc6390d312ae636f859312012ade263847e92ab05cc151895494a707241ef8a5302e20f0c1228946956b0aa40c0460d83ca05d413b84090c1a2ab61cf849f0ce12aae29780bd12ad2a960f28bbe954705bc550c381070e0a6a54ec33b05352a6e1558256953305340494a97866e08e41c94a95836a05c2549c69d0bb105f6154817c95230aa412946558caa09241cd846f22b92a3e1ec81d4951b13ec0714a8b848a1942543c27702e52a1686d90cb228a425c53ec2a90302068453e4a83a13a16ec3e0913509492a060e4817294ff0eec3b7480b8986202a53ec95502e529c62e18a70922b131c48a4a7b89860e9a53cc55d085529de23483c294e306dc0cd4a6f85ba0752535d09d0b761f0444d83f708fe10b425d83c094c70a4413847fd8a1a42742dd87c111361ff252dc4bb078d195632a8249048a05c252bc1c7052605ca52ac4710ed5294e0e483df0be528b605f8274942710c40c64a038976425249cc433127127fe32e849b0932133429149fb8d9e1b2c1b1877293cb1b4436483350de127860e0803e85b70b6c353480f817e09ca252c43309490b0624a84bb101d0af616083770579274e1559090937f12cc1ce49a9835206024cec4af073d2076257881c932b001c6bf496f85ca1a9a291c5190a4616e24b4c3d70735259636786f106ea1bfa4aec8010fb12566259839e92af197424e495584ee094a4a8c4310f99252e2378650928f11a432849418fa2120249ec6f30d3124de52786cc926b001c6c149338c86175a3fac50d0fe924a615588ce924f0fa41ce491f800e373248ec0151209245615780d09227127c488c3d90739243e1e983c2921b17041eb83c292170ed484a49058b822412483c2af03050a0615782808f370eec3c047658eca1e6a482c3d70789202e1da880b11f30e7424f888c91ef0ed41d348df873a0e6c277855d0b71235e27986a6919f09fc12948c98792127c1ce48bd8346451a45dc6f30d9520e61e48839073922be28183f891470f341d3489f89022256204849f073d223e34e866e911b1f942dd4879886642b41fb484587360e7c1e4849f074e2106863847e9073127c23f483585ae0aea417c50d2165159e1808566905b0a4c0d98172905710b43e6482988161f32410c471016d159e18683928683159c1a0812a903b109c1cf481b86c2054240ac0051c21203e1ce880b87920e9a404c49f100709dc34247ff8986131c7b347fd8f960fec3fcc4bb085a0f1a3fbc50d07860f1421684bb0feb0fec3e887ca8fe70cfc37847f18d3a1fbe8a2881f0d2d1fb632f83130fd302ec13947e5913611fa3f1c3c9146d1f861ec800f00751f5620583f68f8f095c3c787c68f97143424147c988660ea23c0c69909061bcc28186d0850f1184415423582b208d20abc157050d0d0e382878082f705ec1a147c589ce20ba3dec95700a91cc63828730897b1c1c25e40fb8e1e03ea3ddc2dd23251b7638791ac8d431c1c350412182ae0482091c1570245056e38286dc814f056c05340a382b6028a325c7090c95036e0ac80da81af056406b40d582b2035206cc15901b11b7e38286de8dc71c1437146db8e0a1b6a370c7050dc11e763f687ba8ecb1fb43b2478f8f3a1e3a3a1c79d0e851d563f187548e831f8c3a047b7902a1f2a3d6c82d0f6d1ea642287e08f4f21143e447a5901620723a9c80b0ea51e8e41088028f3f20e43ff4793906a206a3c5c8350ff916ee3fc85ba8b371fbc2cd47878fd2166a3bbc7e50b350dce3d283728eeb1e8c1b9414382aa050a052c15b01491dce38587bc8e771c3439d476b82c620a23a6c1630e9901ee0b0807a88bf056c22f47638e121e4a065c2dd01951cbe386917e8e2b0b748ce40b982c602e2059c163016502c60b180b0816f058c05b40b582c602d20a8c15d02a105360ae814c8ca71c4432946518e221942327c7110c9d1936388864c81c3058407040e382c2038a378c70d0de11aae38786aa8dff1c2c37f46a98e1e1aa2353c70f0d4d1a9638786a4829705740a5414f82ba053a37ec70b0df91bee38586fa8df31c2c37c46ef8e1a1bba376c70d0dd91bae38686ea8dd31c34374462b905a1dda268c3730b36476c3d344578a1a0fea22ac3c90749113e15481ee87230dcc3d487a68697069448c42c380260f1a10bc0a900c107be2dd87f30fee20e4405876b0f1606040b48252812b130c04a41e98b764264404412988aa168422740538f5a20e44e9402d80a600743cc802c80df18042fc8d28805b014c01687110e1a1c2c1c885b50b460e3c09481e908a601bc62c8d230dea00c43ba80b70452347c36a8d1d0c3e43fc214878703de223a037c02d02520b0c02985a30b6a07a42298403071e204420b838500de)))) (q (q (ReplayFast.packedGroup 6 0x1abc51445d18bfa1f32050c0a10005173e261888c87471a2c1d140df81be00b20bcc0150789037e06f8c9502f219b42fc871b0ba20f242da85a30646173c22880130e221c3c321801d0b56168c84e914512a61e7c47885d5041e0684563819b0c5a14d465e8ceb0a1a2f820bcc66d0bf217441e4801d0b6a168c32183230b9e114400983c5097642748a289530f3e207c47885d50d2e083c0d08179033633a23dcc5c905061fea336c3c9003a19b400a87b907851fbe15587ee8f73021400e85b50b4604245308451034e34240cf806f05d624b2336c5d10792021400e870f0e1a1c2c1c5837d19e618b42df8109062a195c32e8ac71a12239415c86cd03c2350c699820f222e2d5448d850302fa1c543b88b05113619b424045d181be25342fc87b90a06172c02a8a5901be17e45368cf90b960154477912b0ba21a340c04a59803a1c3438585bf0d9a042432b82eb14b12536042801d12992a1e10a914694db00b41e4801d002a0f0c1e28a61033e2c4c2df4a618b6a168c111845092bb00344ae4a598d3a1a348488d0a92bb06d401f47b981be021400e87b9129b351c2df80850cae1a746a14283803a0e3c1c582828f7317e41e48a3721661ee2141c3c3001e0a0a3dcc3c9073a127c34e8d2b0452436c3dc8d2491b72f8c46d8b7c912f013c44b46958016052206fca5901be0f242e5802d0c0600742da85a30b9e114400983c509761a4e8a2881f0c2b1bd434945cf803a2a1c34a4323803a10b45438b008533257430a40fd8f261f6206fc0850c8634a2042c7110e1a037c87f8085079229b454f8d27053234b431081d901fa1e142e7894d0d620c8a14cc01d0b7e43fc54f810919fe434c66a8a6d1a4e0214387838b070a195c69582990d3a09fc07e909314c12af615488fa8993003c2644a9f810a0f241cd84090c0200b44158abc91d706940bf45cf87921c3c38688eb0b9e172c54f4abd810a0f2406f801d150f24ec1e14a6d810a0f2400e87110e1e17ba042c0851397025c0164085810a322a3dcd109090103f6869802d21fe037c00e85b50b460e3c1c581cf03ae088c0c383d901f915ae21688fa810b02143dc810901be11e486989cb044615aa4e5c0df005a24ec87f801d0b6a16c42d1845109aa0f1a2b5c38b06fa0ae42e4838f039e11e42d885a309aa253c48b84c718d5021604290d30ad6337c1008009188d1ee604289cb1a721ee41148d488f7302144e58d39003a0ac48698cdf0d3a19942e4870f071e0e2c1c2837d1a1a0a6413f8a8719f21ee40e782b9034a29b2543c70f0e222c543858b1b21fe037c2da85a3044611443178b1093971724387838f07160e1438d89cb1a6a1a7401690d30212335c14c8d0104fe2c2c1ec8c1d03ae06ac53049cb81be1c3438586570ad60764365471b8cba12421a7c31511b10d160d08a86860b19841518a2c810b037c01680851276000a042c0df0e221c344e590ff0d5a0d14000802d0b92037c46c834f060a1bd4042871b15790c161c5837d125e0c1411182b9129e03e238dc70b021e084c38d8cca957f07a41644abd8e1e1c2c5f388db17012a3e2d885a3017e135252ec841075120f632e883c92c700c43368bca928704bc03b493b871e0df40098015044d23fe10a817e91a3003c1e240df81be124245fc20103bd221e0098148902700d405b47df8b261dda243c4870d311a5658087110e1e1c2c4b146338a16120a314c695090f0eec86d40df805a025c3868711003a037c00a819b15d618841c7838b03f6075c1ec8b130789098686a825281bf1c34388861f082e037c32f82610c0217fc69642618e1a1c4430f8429082e18a4388870d0c4230ec0fd800919a9037e38687110c3e00b404b8417090e0984387838b06fa0ae406f86310c6633fc6748d27055218de34e8b4e8c671c34388861f0812098406f86330c6e1f32314c70d0e22187c1308633117d037e1c5837d0572037a243c4870cb618a444386590cae0984388870d0c3e105c06f85ab0b4614cc388870d0b6218c459487df16a22d1c35784d51972131c3de47df8dea1ee2314c01d005a2bac32d82cc890f0984319870d0e22187c2048417163e34aa130c7110e1a188430f802d003a1c3c3858261002a2bac0cd8097085218a402a803115fe02142438d3d0fbe250a314c6291026197c32d8b26902700b400e8261059a2baa3efc70d0e22187c2148c43005a0f643ef4629963a199438687110c3e00b420b801d04c22bac15180150336188432e865f0e2a025c388870f0e1a204c57c8afd158218a4345869d0cd616ec3f28d2e9027025c204870f1026234434e86691a4e34bc55e8601072a29aa468c70f102600743888af715d218a41ca90db078a0eec25d86969027199c3368abe890f19943348ac304ba1c52130c93b0e1e1c2c2438aff00aa1c34388861f005a0e3c1c58417012e098447f85cd0b9629745478ad884c31c2c2d585a30cb619842998af504c2204c69a42618e1e1c2c57f80310cd21a745618d4104c22342243c48712771c34388861f005a025c20b8657081224ec5658cf492772b2c677893b19d12b2e3168ac7862a078a243c70d0e22187c204802d090e196c37a8d49082e025c6968d411277180434e8b010f99121e1c5837d056e121a3dcc93b19f1121e388870f0e1a16c42d1894f15962b3437a87b909aa) (q (ReplayFast.packedGroup 6 0x34e484e85bb15c2254c44d81e503be083c478842d006f101c1e38503162d00be635806f01be01fc01b802f0e221c3c526813d005e00b406f801d0e221c3c2d8838b078a2f5c1ec80c522e625aa09ec5b10b461c6c26a40378b460df401b814c80df00b404b806f0c86322a09dd1450f3e24ca090c987018622c2017c229005e1c6c64a402f81be00b400182b900de17f4114801d0b62168c1c5837d09aa0f1c216802f057602ec0848ccd07ee34e2017c02d01be00742d185b109aa0f1c216802f057201bc2fe82290e1a048469c84c70d1a2d0c3de86070f99048601680df003a168c2d884d5078e0484017870d07160e1408485bf129e195c14d868b168615a4581412181be0074530819e822b271451880eb16bd041605e852f021903964ba89f501de27ca050c0a9007501fe1148c9480af0c540f04055898e223201bc0030e1a1c2c08281030d9900be2d1837d00620e6401b8151029a00bc1968056805f02142da85ab00de00bc21580690086015401886090452037c15c870d0e161c0403f805b116a000c3cb815909da041408180bd08c6039422f89db0d9a152c3938d390a12166a03fc70b0142267a02bc0850b6a16ac037802f085603a4034804300620154114802d01be007408a855302421d7430587231096117c36f86650cce04ec02c807f14b6015a09dc70b0b6216ac4488149097100de04285b50b5601bc017842b00860154018860904521c2c38083b9006e18b446a88b511fa05541968553024201643ae860b22ae2154391884b046e118c22f86df027604f41b9869f0eed18b601b83b9010a16d42d5806f005e10ac021805500621824114870b0e02056416984ed0c5a1e1409d813d0f2a1e5c19685530242182c8ab83730c921dda3cbc99f00b221723cac13d09da05642da85ab010a01bc017842b008600c402a870b0e0208dc23180e50a961e1c3918017014d152e2a9854b13860e544e74785808627dc4c88059065a154c438812101ca182c517884b072a1b7c3338a3e8c5b00dc1dc80850b6a16ac037802f0856010c02a80310c121c2c31689f713220164196855310e2048422f87230eb918b603782b90bfa030c062848680af16d42d5808500de00bc215804300aa00c4304822901be1c2c2d8899f15660cb42a981210c16212c36f86650cce2ac40018489097100de2da85ab010a01bc017842b008601540188609005a037c387870d0e16016c02b89f711fa21d406180c501ca00dc5598aa916260eac1ca8681155e0234558806d0cce318a1dcc06f00aa0ee4321802d012e08a400e87991a810ee615c806f0bfa00b406f801d0b62168c26a83c7085a0ee41fbc4c70fe90ee6016806f012e01543218d2e80df021400e82291a8e01bc3cc8d3280df02141148d4705721c3438583b900de16ec44d87cb19920c5449b43b9810a131c6594229805a025c114402f943e00ba114c3b904521bd445280df000508a652f822887e706a40bf4229810a34ec11487951a7908a611483b987e634bc15c850b0c060ee469743f385720fcc2858c8887e71ab404283f31a66190c594805487e70ae430183b9805a037c15c801d21b6427488691090f82120c25d83c7085a22541f9428387f610b458b83c6828310c41fb40df805a18b400a801318a616d41c7800f016e168c1be8151003a1c44387838b057e05041dc83b30bde0a0c67780df0f721e1448d868d11090506316801507160df415f801318a60ae43d98435028118b64e5862c8e43132c157818a8c5b00b40bb82b90b6a16c42d1838f07160df4007801322e6054405b81d50c5a0f241d783b3057e1c843cb8c4d180206a415789e914ce031446e479787160df40bb82bf0f2e245c43981a9055e3022439c9ef151201b4439479787160df40bb82bf010a1e5c1578cb3181217f40d4868f0bb11e5e388870f086a2ccc53285cd16691c861c5837d02ee0afc2d181510e1e0e3c1c28c5f158a050415780370e421a2c43e462d871e0e2c0bb800f03aa16d400980b705720df415f862d07721e5c06f87b90f0a246c2d1837d02a21c3c157868d110a31323cbc085071e0e2c1c2837d18be34ec56285fd0e3f0abc4a6462d8026168c00e85b508a20efa162c2a704a50ae601682b9010a00742da85ab0b46005416283d90e960f0c215845101521c7a162c0971a4e037c0428d290bf20ae400a801d18320b1467f90db0fb2432c3c58933034206ac0ce895519a90b1660c87971a5608a404b8d2701be021469485f90cb60b1466a81ab0c5a17623cbc0851a52025c693864301be17e43ec878b0d3a174a316cd250e1e1c3434e8d2b0d02127c44684c7194d07a62fc81e911e10ae6674801d0e1e1c34385838b06fa1e5c67f89df1a5a16fc31686570cba0c5456382b91a563494366820f0552140c0c180370ee21dbc44d90cb09061204129868b21c1277e3cb8cff19d20e2c1be8ca7056e0a9c4ef4af584ae1e2484b90d88f2f33a41c5837d021234b437a8797194d2ba65bb80eb13b12b6632d85be959b02ec0894acb834a2b0e2fe914695831444859406f810a01ba452c085017e229254fc015033929b60f084050d770bac28186ba94b310b44784a29825a083c0494a1f80aa181c018494da1f64362496c4c71245239603b818f0b75207e0c780768ff714b4202466d943e282c06388c08bab) (ReplayFast.packedGroup 6 0x22c61af91aa914b0d9c3ac48918d9a221636886570de121fe19a81e090eb21d4201487d8af2021427884ef073921ee07f8581073a13bc0424875873e10141cd84f70af61554233808490e7100c20383c3078e04262bc81088c27190c309487183f61892409c1f909c21ee4409817490df1f7c36f483d83c2077c0b881750fa20cbc41e4813865e204a42ec315022121560f081df107b0d64409c23b00dd20462b2812a8ff3158409547d182ea0b740b847bd838a05c23ddc1c502e51ee60fc84e105ba05d22cbc0150b2d1ece23986528f2f06d43cb47ab8f561e2c499479782e20cdc0b94795836e05c23c2c015078d1dfe0fb81e08ec3119422847598b0e1bfa3a3c00d037a065a392c5c515d51c6e285870c8e2b130c3fa471183c60cc40ef470f83822bca084c4f102110fee21a83fa8e1b0fec3e884828e1707fc080c2ff03c1018e10088d900c60ccc08084c08e0310541ea80848dbb171400a81e30336077c1ab86c785ae193235ec1e30c9a077a34fc3610d1f16140a8466b87f61cac03b464d84820cc403746498a221af2323d1ab032d18b6008862c8c83058c0b0800d0c8119160ae815f061e042a320c1b5007118de0b1815d0c5b088c04545d38fae11fa2dcc4c5222116d60b1815d02c2256c429806d119516c633084988b571884311833b0ac61bb22d1c469047e194a2cbc5c5078515a631285678c42152e23786528a4716140a5450981a20ea426fc7430f69137627784bf8b020212251c65f04e5041e1ad857f020e0532250c29104dd124e054821700be124619e84c088f702e41fbc23d03bd0e6627986a8872713bc392438f8b1e16542cb86b106922ae20f5c2e50db9033606681ea8717078c0ef8331048608321c2c33f0c3a1bba1bec52b08090c8e214839a859b077c1ac81e0853f155c2ae849a853b019402f8243016d09ee89191bb00ee1fe4068401d803a2a5a133c01d11bd08a600e89fe82b300742914155803a159a084c01d0efd03fe00e847a813f00744a24097803a1eea042c01d0b7101be00e8392806f0a7c1bf829c8063194c326823f005f07d40ef402d803a077c0cd819f03ea0b5c1c9401d805e00c441e802d006e0e64016802f0062137441e803719d600540428d330bf200742df86571a6a01bc34e91450f3e201c56d85d303420f240cd8323013d00de018801d0b7e195c01686ad010a00dc6a180ff0d8e07840f181e5041e042404b8758821317e40178ae1228a10244038a59080503fe018801d005e16fc32b80851a8617e42038405085a10244e58d3d15c245140f2880703be027e10788f0806f00dc04f8c7c806f03fc175822902b2128c250870d00621c2c3668503005a078c49d820f03c2042400e85bf0e1e1c042d1838f06fa17e41189145219644244038483006e12ec25f814f044e0f1c133842d063609ec887866b0c7e190452886450c8e0d240aa84d084cf00c432b809f003a1c3c385825305461a44347819d0e2a2c6a114c70d00621c2c07f82eb0d9a140c133848081ff00c400e802f0b7e195c41e80850b6216ac11486c7080e12e407f8c8f0e1e1c2c2fc82312122432c348868f12c6095207fc5b10b5600bc018883d003a16fc32b84b9005a03fc1d5839c81ff021407f8231191d0ae6348864084d704bc1558a0e84531c34018870b0d9a140c01681e31276007411483c70976120c133d10904620562114c70d00621c2c366850303c6083c21681590bf245142dd9091100e226c320869109050426018802f0e1a1c2c298887a81ff1c3c38690cb2212095423f866b10dd027e084803080df02143218d32806300bc248838f06fa00c4016809f044e16ac03786610b462c8c29b81e304d6101c8ac85b10cb643f204fc06f005e00b422280130e8e101a01bc02d005e00742228013006d01be016803100de021437a8097013d00c6248803103c600b400a801d033e099c16640f988321012018c02d002a000c2d885a3057211e426a8159005a005403785ff092200741c5837d078a0f24018826b057606740d08508806300b400a801d078a0f1c11482b908f2088c03780850bfe00bc248870f0e1a16ac2d1838b06fa0784018866301f2140c29b83fd01fe0aec0ce856910fe05b4344849f221903e60ac82b9005e07841148223125e01bc042870d071e0e1420283f714ea137c249810f041a20443b0850f00f32ba4524403180621244037913904d201e434880f884530ae40ac849100de1b542a5865b227209ac5478229196915a62da838f1025152e15c8159005a005400e838b06fa0aec0ce81a1003a11e42d185b109aa0f141e4837d07160aec03785ff0a13025c09d89088927452401743f78e221c3446d42b982b20ae401643b981da26f215cc06f14be1bd401886d505720e6604b8d2e85731244037838b070a0df432c8661092602f46858cb505760c5c15580f88453131c03c4159810a323a09ec5d7154a184a06fc4190ef101fe0d0817280df272c6a0802d005e01bc2048403088a319c21680851a8e17e400e85bf11de42743c7895311e2083c10a81e319f20bac00a819f0546099c12b8d0c80df00b403780971a8101be0428d47005a17e403f806f12762b840f281de80ff32e40428d470c8600742df87110e1e0e2c1be86610cb2343415d8d49055618da037c0851a8e00bc01685f9003a))) (q (ReplayFast.packedGroup 6 0x195c5ab8133064a0ca408b8b09154e238c00c802514e605b4065919503ad04ce0998463046e13441b98119024a234c22f812f01ad04ce11b8132827308dc27682d3065a21bc099c13902660dcc46980d690df0cb42a98463046e13b416984d1026208d2021c7c50dae058449f815f02c622040ae8a2114d216cc1c48b3300860b3c1658a7316122cbc59c8b730426118c2bb86a702c224fc0af89b702ba28840a986650cfa19ec5b48ae90a9a139c43747c58dae16dc1c687090c1319445b940438dae2d5c59989d902c224fc0af89b702c622040ae8a2114d216cc1c48153070616b41c68373120207b409288d31696164c3158b5b168629cc01287c516d2291c37886ab15d217242f385530e6206bc5b9816508c618240538aa7008608325a1c6d716ae2ccc4ec8163110229a45978b4308c62dca5abc15d1442057c5a6c35516a52cce0af86d7136e057451083830b5a0c941968b0916662ba25a1c161127e057c4db81631102057451085b302a60dcc48088d30b262d2c5ad81eb148e2da42a684e7168613425a5c8d309d62d2a523c6650cf22ba42a986de93b3058c4408233046e29cc5978b728daf29a40b1815d02a6233436b80eb063e21b44ec85950b1e139c27584ed147a28ac5238a3f167e2d441c88233046e27c45a68a4496a316cc0ae82cf059627c4504867d03d52cfe2d9838902ba213435386650cf22d4251fc15d02be2d5a4ecc15d0dae03ac0af8a3f13e22d4c46682cf02c60574075886d063e054c381834913b128fe0ae86d701d623345348b3f147e0b1c16982cb1422291c5048b2f0dee2912599c67b0de11bde0ae815f01d62ce4109816310da118c18f85b302a61ce416d8b331492199436f884b0dee1faa51fc15d02be28fc5abc34916a72ce41094a3f8dae03ac0b1815d10da16dc1c68a3f046e19445224b518dbe292251fc1530dae03ac59f831f03da0f2c4668a3f01b52d3e00d80da969b16dc1c685eb22b92d2e01380da967f05743848707148a2cbc5234a3f8dae057407588cd02c6006c43649d9804a08cc51f80da8daf2ce40af86d713b216b41c18885910a1bba4ebc6570da11b5e0ae815f13120d1c4668321167e275c36982d309da1b5c59c86cc968704cc06b46d782be057453485a50b6e0e341bd8d450dfa084c36b85c922ba2d0a36bc15d02be26242bb870502c6216c0a98b4713aa08dc231839109a220cc36b86a0968f16dc1c68650967f1b4c0af88cd14d216dc1c68b390d9a351459f915d1a7e2d0e32189d4968319f44e64b3f94d2057c0b1885b02ba262459d8c27004e00944e085ed132d2cee0b1816116762cfc2f68038967f058c0b0803a9677002c632812f196d2ce62d2837b0dfd29a62d2837b0d5a1bf45344b3782c605744318237144523060ae815f144a03b44dd43b982ba057c1dc48ab82ba057c0b088ab01da230259ac9d701d6291a599c0eb0aa62922466c15d02be058446680eb11652cbe2db838d0bd24572534c15d02be29a2596c15d02be1ad43588078965705740af86af07730ee45134b298832217c20289bd013e0e6a593c2d5057d20fe30082f10a22271c37a883e963b273c0424b1b86ce1bfa58bc23904192c562ad84c093eb27d476744918ab61242589c22303352c4602d8810961b0b8433e86aa9617090c05c44b7896a12dc0424b05882e1012335c435042a19aa581c3c508ce0f1a580c40508ca101a57fc6570dca1b3a57ec55708552be6234865291a30f644684af7861e0782579c58b0df92bae148865b0d0d2b86112821d00dd2b3e05d8ab984e60b5413a46c78832100226ec35702ea1b1c0b9429f88ca197414f865d12ae137424d4ab389560e72558c5f90fb12abe479857b08092aa632b86e50ecb1b3c36583670ee50bd61ba830b119622420a1c34705ea1d940a14aa58b820f5c2f94a9788aa0e6a547c16302be017a544c5ff228d29de148817294eb0bac12a4a658bf22b82530c15d02c2231c0638a3294bf131415390f494b7058c0ae913294b3058c0b0803894a7058c0ae8013088a0232528c3c90075191605d8644949b1b5414c4a3f879607b2517c32d0dbd287e2d985a50b8a1362507c2dd05aa06724ffc10b0ab604aa4fbc3df001e0f0a33ac5f10be613f417086750d4d27d672f812f1dc5214e43580c310a527ce01f803909e211d404248e18c022b3a26dc2d309da036447080a489af136c2cf84d68d3f0b5c11d818503a9053e05f8661029e45c413a414f8cc202fc1b0869f029e15fc24e49df8a1e12024edc4190735273e27b84ef0789098e131817493970d8c2c186fe93870cec39d49bd888a100a4cfc3ab10f60e6c2ae839c93231ecc53b865292eb08fc2d187b30b2d25ae262847e92c7090c0b8495d88ea02da4adc57b08a525560da800d0b8629c40b98a95103f06741af82d50039203640f880c8e9b00343a682df02e5253e0fc81e08e9b00e43a6895c928b1bac378859d0ab21bfc3684909921210d421c905292770da42c5814e926f1bbc343419983e20662497c1d90f29246e0f081e303ee07c448bc22100dd242675284311d4d23f60db82e102e506660fb85c3036e07640cc835702e60b5403748d583f2235246fc1fb0c45236e2e081c9001e05c40fd8a5291ab077c0f082cd10251b162be86c50df9232e1b3835d03c522d627e84f90739) (q (ReplayFast.packedGroup 6 0xb4c16589a716122ce41098577024619ec33e807916d2154c27386e302ae212c025804d0fd62a9c08a84630c362dca091c161127e0b4c4d382c7130a16cc16d40d782c224fc2d9866501ae0b1c169898505b6269a06bc1631102048c553822f022e18f40a980d70b2a163c152860b16ae0dca06bc1631102048c5538161127e18f40ae815f050e2d6c06b85510a9a04541ca8b6881af058c4408161127e048c553828716b6012c1178665022e0574510863d0b66054c152832b0eb6182c01283cb14e6035c0f58131134e1c1c1b941238cca058c44085b307120e0c091807905ee08cc11b8a7316e603ec4d386690a7e2c2217bc12300f2154c0b1888102ba288402186050b4a16dc1948b730c362d7c22e804d05ee1c8c3db80a3081a01a4036832485ef058c4408043024601e41948b730c362d7c08b875d05ed0ca62a9870502c622040b0893f02ba288431e80430c0a16cc1c4815302be04e423189a70d562d5c2e48763102e20643be8125143e29cc0f58b3916b6084c27585770f0d048e08b81631102010c30c861d16e62d7c026855106521d74091432982c6220423180430c0a16942db87230f6e117c2068069086a0c961f6845116c9045e31e804306d60db41948117064a0cb45538b0916ee18645b9884902c622042318161127e010c30285b3014e238c09284e709da205c5b489a70c961724586484982c622040b0801b127d1f7e371845d0fbd139611b846309c91f760af816310b626dc31e8043045e08dc4cd861913a91e9e32d8c7a8db7185c595451388ba01343bb87a7081902760ae815f0c7a010c57f89d9094e03b436c82130ade1c0c0b188630a8e22ac33281530cf219ec50e809d140d129e31e89d91156010c57f86650c0a058c0ae815302be21644be86d90ae2084c38186db0cf219ec4da89a30a82027627382cb192614442878c83094e1cec3ee91c3185a144c3bb809d01b51b6e0af816310b222ac2d9838902c20ee459585450db621243be86a90b921d8c4dc85e90bce27ac4c949d980862bfc31e815d02be1b6410986b519250a160ae815f0c7a010c57f86d9042626241a388cd0cca054c1778b2d05e219ec4d282cb1202458c14249d582ba057c4ea80eb1489220e0ae815f0c7a16941bd86fd042616cc1c486a9119a058c0b085e90bce01044f889d9004a00a444149f182ba057c4cb80eb13e1287e01282cf014e045c1c849f98b660e2435481631102058449f85e90bce29cc4f5c041004a276637a8c26934f18f44d38b7480f318f40ae815f00f107760fd81dc934f05740af8b34930b18f40ae815f1642282c07689a692f31f643c986708eb31d64366488b8bfe2afa442cb190c7d21be0b1815d146a222c0358ade906302fc2df8a1f09391f1637a86988e77107c20246df817e203c39d849a8db316941bd86fc8d67058c0af805c8c7b05740af810f18d918be403863c8087057c0ae810f008631b2315c2a904c1181e28590b28bab17ec52644e389862af21c7c6fd010f021c35986b11495021e2ea8a20808716941bd86ff0c0e19941c7862b02be010c04380f102c605740778857168e262c23182370e1205844508a6902a60e0c2d6821311220d243778d45131e190c2a283210dbe34fc425884d0b8617043f5839119ee348427184eb059e0b1c0c546078c56057c021808701e2058c0ae80ef10ae2d1c4c58463046e1c240b088a10b660e241c185ad0de22ce44c782130a8a0c841a4862f09da1a9c4c6438f8c56057c021808701e2058c0ae80ef10ae2d1c4c58463046e1c240b088a114d20e0c2d6838f0de2263c2a283211672084c36683491a8a181c4c0862f09ce13ac4c2839512fd18be0ae816102be22842d9815309a20b1c169897b05b626321c7c62b02be010c04380f102c605740778857168e262c23182370e1205844508a6902a61994317898f0a8a0c8436f884b0fd6139c2768985131a19f459c897904260b2c1c7462f8b5a0e0c8c586ee8c57010c0af815d0c5d182637f8212810f058c0ae85b7071a1824431808708c619445114087808622ac04388c109da054c0ae815f0c1225f42a3862b1672084c2b7859b05a6058c431801b0c63144c06d40878c560574304804302be20c404386d90c5f15bc5a9462b82ba057c3818b52810f0574304815f008622ac53485b30712139c2758a1d142e2ce4109886f0d521f1459b815d14462ce4418816310c60e0c2d6838d06f605842e485ed13d6009416780a70e6a18ac0d681770c6218bc4fc8a1b044e021c4488039184d21be0ae816310c6057c4be804d072a28623e2c5b7071a1f12418c15d02c6218c2db838d08c611845118a170f8b179c8ae46d9808605740af860912fa151c0a987eb0b36212c289804302ba057c304897d0a8e22ac53485b307121b6433286a68db305740b1886302be25f41c185ad145e289c378867b140e0b2c5a74609967216b41c1888502c6057c02180ed10b22d1c4dc8463046e057459c82130e0618242b888ab14d2054c1dc86cd0a8a35143218d3f0f8a230416984ed09a21fac36c88310d411f160b1815f10b22cec6138027004a26c42f689928daf006c052460982be05745a640438dae16dc1c6860902c21b5c49f804316ea13b416987c502be26dc0b1888102ba28841c48153070616b41c6823708c604e457486ef0de2) (ReplayFast.packedGroup 6 0x29439a83cb01b503360bb815d02be0e341bd8069042a089c4bb408782be058c0ae885708c2058445084eb0b4a16dc092879d014a0f3c03483a10872114c4c1407982ba05840af863d009a03c4450816310ae009411982cf008618142318763102e20640928757014e00240d7406b8c7a013403683890b66129c35585c90086181403581eb010e058c0af88ab10b226e403c89b0810f0e242d9804d094e1aac2e4863d008618140b1815d02be058407888571142262c4bf807988c61d8c2758027102e1e741e8406d82ba057c46080f1131901ae02685b30712057c03589bb094e03ea035c04d0c7a16cc1c4815d02be03c44c689d901f5013631e85b30712058c0af804d136e216c0358233046e265c4ea806d134e17a4354406d809a01ac31e815f136e058c42d823713aa01b41198997045626841b7815d13120584459838906f613b403c80d9018626ac0c282be80f3013403587dd00f2057c0b1885b045e266c021863d136e08dc4ea861b138a153c1b686050e8a164c04386e0814704bc09b88c501b101b60af816310b608cc4cb8161116616dc1c6802702322702035c15d02be01344c481611166058c42d89b70c7a0e241c1838d00da03ac09780d706d60c74176831b1336269406689a709da01ac06c8019004a009c4cb89c102da075c15087a70bc901ae021815f009a01b4075806902ba26240b1885b00d6268409189b701ae0c6c4d280cd134e18f418e899b0c32275410980a30c0a1d243be81150c9617344f840d782ba057c31e804d00da03ac4c4816310b601ac4d0812304261c0c09789b7068e058445985b30712054c08b8133134e035c0f683cb01b2139c3538679139904ce27682d30e2d048e2d28b1a822f057c026816310b6058400d88b2822b057c1c6837b0d1a1d3c4d540eb80da028c0af804d136e18f40ae8989068e0584459816310b6054c1c185ad01d61ab417786ed0db2084c3818285134e0b4c3ba87230dad03ae0af804d02c222cc0b1885b003601b4051815f009a26dc0ae8989068e058c42d80430b660e240a980a5024a03ac4d386a701ae1ce457f89a517f60c6c1b940eb82be058c026885b0146029409289b702ba26241a38161116616cc2d2838902a60dec38382d309b60dcc06180c5063626ac4e889a505760afc26a825d1061035e0b0815f009a22cc16580cd134901b6051815f009a058c42d806d01d6035c05240eb82c2057c45981630036216a06bc08702be01344db807906421c140ae8989068e058445980430c0a16cc1c481530e6604942c9837302b60b4c33286a7134d01b60ae815f0c7a035c02680790a9e04544c4816310b6010c2d285b700d201b44e4841708a1035e03c80d7010f1ab42d2837b02ba057c31e8079009a021c4db40d782be01344db83210e0a028c0ae8989068e0584459863d008618142d9838902a61b84425884d07220b4c16589a7134a2ce410985770fd6139c5a086a68147057c02689b702ba26241a381611166058c42d863d008618140a9838d0b32164422e846308b204544ea89c90c36185c03c809b01461b844268391059e0b4c4cb89a70bd22be2051c63d0b4a05740af837b0d5a021e35880678dfa084a026c63d01ae021c0268a3f014501360b1815d0c7a035c075886d0086057c384870513aa292430b86191462019c0268bf2810f16941bd86ff02c6057431e80d701d621b411b89d50086057c11780e50c3628c4026861900f21b3404388d91889028e0ae863d01ae03ac18f88cd02a6057c1c185ad0146163c27384ed09d628f44d38a2b16722d441098391167e1ab459686790dd9028e0ae863d01ae03ac466815f01460b1c16982cb1422269c5048b39042603343668b2d11061bdc4ea40cd8b661ce2051c16302ba18f406b80eb10da0c7c466815302be24041b98b4b14560334051811709a215442a68115072a28f208bc63d01ae03ac0ae8117145504662f58652822f01a40ae863d01ae03ac2d2815f0b6e0dec21d8a3508a60eac52085730c11028e0a980d7063e24040668391109a1dd4391816302ba18f4075886d008618142d2815f06f60464051858d0096013407281150c3a01e437086ad071d03360b1815d0c7a035c075886d063e010c302815f08ba118c08a89d50c36039402580cc81af18f4021816302ba054c0af85b7071a0584510893f1102045c06b812302ae269c38384ed026a2bfc36c821306aa04cc1438b7282331dd426887230232028a09ac161127e055c4d384ed0e0e048c08b816311020574510863d02a6057c1c185ad05b62dcc09c823708c604cc5bb8355026a04c41a8834d0dda084c26d8ad1130a1afc00c8025004e29cc5ad85e50d3d0b6e0ae8a210c7a16940af837b05b60d5430442db82c224fc0ab89a709da048c06b811702c6220402181530b6e0e34143c287054b172432942878e0e18141a186a116ee20cc30c8391045e2a9a0abc12301ae045c0b1888102c224fc31e80430c0a16cc1c4815316ae055c5fc86ab0b9213945b980fb0bce29cc02080251845055e31e8b570246035c08b81631102058449f815d1442010c302815302be2bfc36c82130e06055c5b9823702660e442c784e7109a2da4371867916ed055e0ae815f0c7a010c57f86d913f2084a091c0d7022e058c4408161127e0574510863d008618140a9815f06e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a74759434d8bf217fc76542d985b2038a1a4c431107d0d1e2fc8ebe86870d940a8433d8bf216ea105c23d016d0816105820500dd0cb62bd806308d6114a195c1e505d60782194c3c901f50c9628683f8864302fc138431f8622236218ec5550aba101218dc1a5055e060453f897085ef09fc54842ef87520bb62168a4f080d0b8e18880d885b710b408b429f8a560df414f840685a745ac23f42cf801e0f7c1e242c584fe0b12165c30f0fd10b1e18a86d0854b08dc12b4287841e23aa142c2850c0617ec75f42859d8617f4765425f8a16180c8864237830608d6175825e813310b404c423383fa0402117c109080d08ae2cf8536842717fc349408785ae021a0f6c6010cd507ae2de8674827717e409d41d3836a1d320e8c359102506be1e98700813b119404e41ad882e2aba0c2c2210c8d05e6585847a82db1b74392415b80222c4a0abc6610e6d054e0e9838703a104e61f28ab2826f07ec41e41358af20e4a099c65b094104c61878acc824b003c3ed4123867a2c4208cc5c50f09045e2e089f6822b0da457940fb8b8a05e2077c64112a903b605f85b081d70d7436240e58ac60e1206dc66114590366330880e81af29ec261884081ab07ec0ba40cd833a067c0d981b1122d029e01d80a585c6038a051c33f0abe1bba04ec4670735026e21c821511f5021e1af82be80f314f42ce853a80d7132c1d3404f92a61db2026c5590dd9012e19a86c10dd9010e75984311d79009e208839b08ce100a012c63d02be05745a9806b0c7a013401280ef02ba05840af80f111420b4c276816310ae1c1c021860502a61ad42b78349004e263c2a283210dc2212c42687eb07221174231822f1302262c30d80e4804f18f4026802501de03c4379806b02ba057c1c4838306f61a34345897b130e009c2d985a509a9009e15d86610da21b7a012c06b0e0e013431e804302c605740a9815f115613b4169802515fe012c076854710c61b64109856f004e01340ae815f0c7a010c0128aff009603b436c82130ade058c431854700d622ac27687070c0a054c50b804f0a26144428683ef07e234dc50d8659074616fc1d68d20809f013431e804b01da05740af8043004a2bfc36c82130ade151c332806b11560b4c27687070c0a16dc1c68a19009e01e430b83b9054a0d0a03cc15d02c6218c0a98a2308c6021a033c0db0952470c3a2404f82ba058c00d8862809718f402688ab02c6057c42c801b02ba057c31e8043004a2bfc36c8213009a25f42b8816310b2199403588ab05a613b4383860502a6012c02789b900ce0db411789990c3618644d987df0771019e0af81531156058c42c815d12fa15c402789b906aa033422e809d0db626ca027c23708c60332025c63d0086009457f804d0a0e324a012c06b0c7a013445582d309da1c1c021816302a6057c025857101da216401289b9046e118c027899900ce03342a28543077218744d9406782be013431e804b01da058c42c801b1155013e026863d009603b44558079008618f4026804f009603b40af8543136615044da816310b200944dc8463046e01ac45582d309da1814033812f01b21d243918047014d01e60af816300362162033c16302be21642318237014a049440b87630b960e544d8404f82c6057c026863d009603b442c80251372118c11b857100d622ac16984ed0e0e054c2cd87270036028c052402582be013431e804b01da15c403588ab09da1c1c02186050b4a05740a9837b01ae00944c980790f0e1fac3db884b01aa266402789b30c2e026c03383b881ab035c0af860507120e0c30c83b9097a14fc4d1404f82c6057c42c804f081d026e06b860502be186c30b809b0dc20ee203cc04d0c7a012c076815f004a264c0b1885908c226c42f58078804b010c31e804d01da035c0b1815f10b215c403588ab05a613b438385a502ba054c1bd80d508ba26cc30b83b9004a019e35686af00cd0096076815f02c621640a988ab0ae2035c06a845d1366185c1dc861b013600941198605013a1b8409888470796036206bc15f0a8a150c1dc8617136503560128233019b028c2cd8727014902760b1815f10b218140a9859108ba26cc30d861701360ee41c8884d0dc1012e31e804d0086058c0ae815f10c625f459c8213019a027422e84631432288c30d861701ca1b3402584291889033631e804d02ba057c109809d0ade25f42a3806b115613b438380430c0a16cc2d2838902a60e0c2d6837b02c21fac425873107721bb4368865f0cba08d415d84d50cd902761c185ad0d5a1bb45954027804e1184043c6310b3501e62db838d0ca501b62f4865280d7013431e806b01da05740778a250086057c0368aff0db202741098b2b192501b631e804d00d603bc0ae80ed144a16cc1c486a680d7013431e80430c0a16cc1c4816302be01b425386ab00d601e44558859019a021c23184611372179c4d8408782c6057c42c8993004a08cc04380a4819b058c0af885913260094167815d12fa0e242d986ab0b92181409780cd13721d8c40b88d301a903360b181610bce0104603408782c6057c42c8993004a08cc1c485b30d56172439a81250f5a205c32589b90bce26c427583d080f30e242d9804d094e1aac2e4863d02c605740af816101e2215c4508973059e08cc01280791316179c4bf84eb08c2021c3bd81ad019a) (ReplayFast.packedGroup 6 0x12624bcc5bd080a126c24e855d06e713bc1b949778aaa13bc2bc808492ab25541ce49739602046c20341098212105407f840692ab0e7c084849a924708e449142c7858e163249fc47516151c5e32e8716915b003445640cd8b7a0332043c193010d1fae1f687ea83a70e1c0e942cf8b820b3a491c11306ca089a48bc503022512f621984bc8ec700542e2876292170a9c480c1fb106305d44188170906b1e840ad81a706ae20d2478c2a7046d1d1600a874486e31b9436441c18b8607041b846378b8618da471c5f920e123560fd81e10c46188420d804a8587111416146c580261b12469c6e50c491f763ee8f748e6f1cdc7c248cd91e228041d248c583f61b9431048c18f621ed486588bba25629f203fc4c300fd18de31b8223034e056c0ef830b037e193245cc4c30c2f0aa430b8542915b1e5c32081b5152a07c445c43cf8bf23cda127c8ad0d2d01fe1e7847f0f9e1f5c84b878f152209dc127807e879f130c1e790dc9173061403748b387921182455c5f504921942454c4c308fd22963008ec2914320fc46c873b0ab2012a345c50f0d1520fe100883e8ebb170c3ae432d865a1cea2e9c4c70ba5220e262850b08624442440c431012921b6287907490c7232c3b9485b898600ca42cc5ff200d0b1e1638ac6909b131c3c3484b8bfe406235bc6f50d6d210e26388429093180402a41ff83fe0bf40f048478b061be2421c2af103121065a4847e8ad316f43728aff0d9615a41bc87728dbf1b7c0f0483f883e1892361c20111b21cec20f86c30c4920ce46c88bf05d6083c890483184ee0684872436986d21bfa412caa903c5208615584c7114d1e1e2ff87868d0f1b94343481f8552436213dc12f04f5206628587c50db6120a360c6c10c49205e1788ba513bd204e2ff904e845b04dc0fd8383071208b2407c12f01e9203630085ff210d200e286894106491fae30085ff1fb51fa62ff8dae8fcb143482247df8bfe18047ce47dd81763d4a3edcfbd017640ba3d3c7a71e111ede77780bb1e3d1eb613f82608f570bc454d42d3920e131c169413d8bf204f23d3c0bb1dc91e7634d88028f0f436c3c2c3bb0f891df626383cf15351d8e3208762827b190c09e422f94a6111411789bc8ef73d8405d8f8e8eeb3c9405d8ef48d07131c3f2423791de4244895823681471a1405186828ec71e5c58381b5152a06740b9823906be283c037475d94e206dc0b9881f02e101fe03f81808eb7283c00e4399a1f60e623abc51105e204bc8a9474f86ba1bfa3a6c8d50e9307e4359429583ee0a540ba47458c6e088c0b64399854e09841a2818084d31a1c340826385c20e62066c00104d2098c0fb80cc8e7309dc343473781763d5a39acf5901763e1a399cf5101763d9203bc21500ed1cc6197829a8dbb22fc36e88d88e5f17fc84747278c82300a027c5f9009d1c8e30088ee8e2f02140ac84b1092911262248441010916562ca8256814f029c01e47098c021c1e21a90ae8e0b18042dd47038a621012163c8a50a620b1a380c6431d651bde10a86f68dfb1b4c45d46e18dc23ba237bc5f90ded1bce3798ef88def203447846f381763b8a371c5f911191b8605d8f188dbf077c36ec2eb12bd1b6e44d88248db31a7426387ee8daf43ec35f46c5888a294c43946bf854e43621fec40708060ff42cb810902311ad615587c48d63048c08746af9e4202fc79f46ab9e3602fc79946a18bfa223234fced9017e3b4a349c0bb1d991a2e26289228cf70d6c0a6460b8c1602f405f8f548cf310cc41b87c8809f190c02746759ed602f47a844e79f6202f480d42798bfa23ba033c4e704f2019a338cf0f017a3b92336c0c900ed19ae06880f104ad19a62b88eee8c973ccc05e8eea8c8f02f477f463f9d9a18f605e8ed88c6304bc8b74619a26a118230bd12b0f1e0a922c7c12f0b1d182e7ad80bb1f11182671080bf1c3917a62c4814c8bcf002470445cd88c2431c4b545cb854e16c63b8878d0549166e78e80bb1dd9166616290e90a89165607a87550f19028627b84fb0141164e29584068b23132c155850884a30a9c128458f899603422c6c531080d15ce10780e68ae302f479e426b899609aa2b7c4ad092915962fd88a880e7128409780728aa717ec2dd4551841e2b1a2a2c1a50a89153e0cf82d7033515364838547a2822452039d16700e5151615381808a871ed43eb82ee8a7f0694499453d8336067c16b81d68a7717e42ff90288a2717e478945078f560e9227fc2ab117113b617890d689d70bc42fd90d689cb001c6c344db800e3612052c0a900020292268c31103c112fe1e68842897b13142869110814b0284052803c88bf117c01c404f8c7e013c47544a98e5e1b3a253c0a908f615fc046447b800211ea250c4c5075111ee05490c9011a118e1b2814c88c313141d34287850e457a22fd18f01c613fc01e405d80ba01842b284c088bb15ec5784459879212ec07d443b880e100c2bc85570a6d103e02e882100c91036300890a865b107c1968afa87e31e9433843ef8daa17ec4bc432d8af60cb42d4845287bf0cdc19781e087a32a441e7d0f308fd0f2e1af801c87730d5c03743a3833e20d40cd4393801a27821c8c69d0fdd0e3e19984c0870b0aac1304373880e2c0425f4371801a06721b7c00d037a06721b6c57f02950dae73f84311cf90d56006814886a3)) (q (ReplayFast.packedGroup 6 0x1f8463f8c690b66169464384d3098a0114028c1d50016026c624404598d2058c0ae815f02c20324090804510a5007e24f85cc8037014400d8c2d1806058c0b087e10076002c63f8c49087216942db845302c605740af8983008a21a200dc15d02c2094400d801f1185014643080f3185a31a42d9816302ba057c2db800500a20e5407a84df0e4e0fac3208c7b107231da393c16302c2219226fc38906f61c9c15b40f5897631a40b1816101da300c64387e1098a31fa028c16302ba057c028885700922602028c16302ba0144022886681e70f244308c690b6616940b1815d02c230b4002884f09be300c3f084d318fe02fc33083a70f5e1ec43a8913f01a20a8c13a82eb0c8a31b407a80f30a060144022849b072a219a26fc00502c6058426f88658fc2300a26fc3c918d216cc2db83eb0c8231ec63f8c77054e0e9c26f80d090c331c40048c2c909f058c0ae815f10d601144c34839854e25ec0228860820b05740af8105144d0ab62d2815d02be16b401282ad02151c6e301871a8e431bd45a2471d881225621c1c83914f50c9e1c4838d225d09460b1815d02c22194010884e81cf058c0b083270016296c0738251075a00ea128c16302ba0c9c005808b0b6e0e345238653041e296c216862d0712058452c89310342073c01d83c904a20e0c38e8d3119e2346c658911d09411c760fd84170c450e0e390817f0ee21da489a878b074a24cc68b4251948e0c9c0b1800b02c205743168389071a29640e7803b0792429c498808b041e296c216837d0a5602fc20b802505d607640ba827704a233ec681871d1a0d09461c18cf104a232c21c1c38907060e341bd88cd19461c7456248cd84a21c866728ced0e3b17e446640e78f32058c19381610fc21c840b1815d064e002c04585b7071a291c329820f14b610b4316838914b224c40e7918b0b7e23540738ced03d233c2073c32702c6002c0b0815d0c5a00ec1e48931049a022c1078a5b085a23b451f85cb054e076444d80e70e3a0092390c3270016058c0ae862d02c2292452c81a100760f2487b8c9f0e423382524c32702c605843f04a47864e002c5114a3f849a28fc4764a2382c605841f4803a91db328c51188ed11f528fe15786de917b180445e4a2b83f605c23eac5fd0fa90c9e52383269447326c1548c9e92bf0c4406d48ed8986132c654471d8a06328c2958ad31a250c9e0b1815d0c5a303438e88ed0622457c0128a490a0614ac60b832712be304a476cc0702ba1c740b1862d181a16942db8c11054e23b4281852b182e0c9c6098a3f12bf058c0ae862d181a083c0c187710c0210c485c49318b4a058c0ae85b714450c9e0b1815d00260234045842d041e1804193818291db301c0b1815d0c5a303460882a70e3a009417582570f12428484b88ed1826004c4af808a91db058c0ae8183041e022c0488001085a23b44ab471d980e058c0ae862d181a0e241bd816118361c7401282eb06220c5415b8c1118160a9c12b878f1262305c5298c13098a150a498c2570f1a226c28687cb0b2a0314498471d82c605743168c0d180e140c38e86450a62304460b8a27000228ac30090b90b951c762818c1b02c605743168c0d180e16942d6853514a6304c38e82eb0622297c608471d980e294c60984c502c605743168c0d0a06078c107871d14930abc603416b834a05aa523c005000e058c0af8c2d229631c2522c43508af180422b4a4188a6101a51fc44b012128965128c02947b300c0038c70946b105c1cd49ad886626b485786031a8905063008140946306a409d4a2f87ae0e720c5c16302c200e401d81a10792062a0eac16302c200e401d83e903a916d62d285b7089a057451685b51662030c51947218e4233ea0eac38902c60e340b081a103aa29440c54a2d887228b4687487782ba2984506486f82c6057443b886e945b10c421a8c569457058c0ae842d086a02345ff4a278b4a05740af85ad021a042c18a8532944b00146164a2388960232510c08b0122004c2254283913642dc0008282943f09040ea4a1d8cb6298a50dc6f50c7528662ae84b8942f06cc14481729423160426a4a09916a1aa24b1c1c312c601024fcc9f901c5157e2be81568a331bac37885190abe26e2503c19d0476067a3b9c6ff0ee6160c0ab4a0185be0c824fcc4f509f612624fbc4fb05b127c612380b889470cec37642fb85f6128a436c7a91fa221b483647a98eee41ec2888fd28eef14342858fd88a2b1ddc3d4851493d70b5c0b949e183f2076a4ecc1f1038605c226ec65b052213724eac5610971274619c812a87730b541dc43cb85aa13441e5915e939b17042df49c99d023aec2888ec4938b1e0c7db8faf0a163eb23c1c7830a22143c80849c1963a114a4ddc30323651f963f2904d1f7a144481e47e58fca143c2858fba8fcb1f947e149b98cc202fc24d4373863a0dca4dbc46915dd269e4d38078936b186c54549b381b62c9c06c422b8aaa08ac25c49b1924a14da4d5c0bb0299269e29b89a58aae100a4d1c0db04ea197c03c49a18b4e13624cdc1f7051a05d24c6c1b1131917a604585e9011d0c863308320933300440cb499788ee194a260c5610981264e1c084c0931f0c3c0ed498d83e205c226ec4dd04e5262e32c800112aa12624c4c6590935261627e86a492ff188c30f833f0abe1bb24bec6590966) (q (ReplayFast.packedGroup 6 0x72481c60112060fea4fcd135216e12924d2c57f13f214dc03c808913490fee30083fa93f315fc57349f78cbe267a0a8c99902a10ee619783b893e715ec232808493df07c4465806e93c713f435349c184760e1c1bc844c89df16041334117859e249c3a5811709de15742c0874901090d5e1ab817502e60b5c1c9416387d2058c49349ad93f213ec16c8a00934710a43bc499f8622262e139825d04e922260c688891535261e29684190822105425580851302260e2c489669303044c08683331021082e29686410006082c1ca83b3092d082e2088415073a12ac04284cf08860efa040c081041525ee39d8afb0af6107c51a809d073e13dc49280848bb31a742ec425d85aa078c0f088b10039096612c825d13f525e601f8a8d07391ace0c881930d6525de2e28a9e92e705d43e8823b11a9137e2cb80fb08ca137a4aec1e514d90b9e08682e702211cbe2fc872e90bb14c442e45d188661742337c0fd0cdd0dce0ab837313711ad60c684cb0f620eec35a49558816175249ec0bb04e62b3c00e49338cbe0c641e582ca926308f44ae492b85ae01ba036c24900d921ce27883ab10e5246e18b835903bd21fe15482ab1da11bae375833f10fd23b628889e2866b0cd403748e98afa14ca00dc01b14390cc619888dd861601ba2f5c2490bd61eca45bc3e507391406351808485cf0d6c0a8415f88e2057a062c50105ce1a9a061c8b7018623a406488dc8187030c0628a66916f27bc45b80c713d12356197835900dd233600a85c503362a7c0b981710d670d7c35948c391e62c1404f8a3490fb12ac042487b8b1a14c418a875890ef263403783090b5921d61bd81f7131a26ec50b806e875f0ebc439c46707d521be04f840490d7106415b4869855e132c067464589661912433c46b13e121961c08375044e076a430c08903c61c4418b44ff89fe2a6a42bcdc11b9209fc6d848559dee06a47804853834a35fa428cf7709863dea427c51d080920f62e28119160615ec0424839920e20be097915a8f1b16f424c476b8afe16140ab475d854e060c8a080d086d3162c1b4462f8bfe25320f9c1f30436076a1c1c6430c5e45120dec4c30f121e34850889b070506e60dc81bd00dd1d6e6c0827f1b191d2623283e10735117624c845d09391c9e32c84b30d791c961cd842304cd1c5e28590ae8d7b1af424c44dd8002023a0bfd12902fd006e00d84dc8d7b006c4aa46b380361d6a1b9c01b06e5193600d89728c8b006c4c54641803625e21e5c01b0795186e00d89768773006c1dc4109803604222e6c01b1381033600d80cc8b6f006c3ae43fd80360ff22dac01b0e2d112600d8448853f006c14f42058036081225bc01b096d16ce00d8b288b5b006c48d4137803604da2d2c01b13e515ce00d8ae089bf006c4cf419980360662226c01b0d790fde00d88548727006c326438d803621f20e8c01b03a10e2600d887a86f7006c41e41af803606ba193c01b10e505b600d816c856f006c43a402d803600b200ec01b0039099e00d82668453006c1144159803605620aac01b02a903fe00d80fe813f006c04f411b8036046a04bc01b012d021600d808480df006c03742ad87a610441cd42518036004c1e08977080d080e20b800111e645641cd41d5882e0e7a0e0c2450f65062e22288f282f72454514890682c707044fb839282c324f4368415f80b22c2a0aec17102e60e6c1ce861b0bee13e433e82e10d4d0486101824902e1041605a876b07ed03d6300882e81e717048a640e78cba1252028c8c908f9011621889c68073142c1fc4025891a0e7a00dc01b06f600941c482ba8037039c0b1803902ba006c0af91490c5a31242d985a502c21f8426c8a2d0b4a16dc2288c6902c221dc2da80c90241009601c815f02c6006c8a485a502ba16dc32280f3004a18b418886b3189207640288725089a0112028c64501e6009401c826500a103ce01c801b02be058c8a485a50b5a14d405f805192c2039a01cc15f02c6006c8a485a5071216b41c6837b00a201a401c82b70c8a03d40128539044e457a01cc0e7007200040af816300364524079864501ea268c01240f58c8a057c0b1801b2292014403485a50b6e058407387e1089a1acc2d681d9062214e4022c04510dd03ce07380390002057c0b1801b22920144634815d01e604bc636810d020a140c07a4121818a24aa07ac0f502c2058c07387e100a2006c5478429135a31fa079c0f502be058c00d914900a201a42d285b702c2039c3f0844d18d2057463b8c7f01e631ea07ac15f02c6006c8a48c8281e710cc1538a0c808b057c0b1801b2292320c6368511192500e6022838902c60e340b080391446073a073c0451479014600d815f02c645242d285ad18921acc073805103b20094156853880a316940b1815d0b6e2882022c7490037006c4308a2502c605841f481c90081006e634816302c2218400d8c2d000a300c3f0864118fe31dc07980450976014462480f50186026a028cc7702c2058c3f08c7f18d2002c090818b017e0a9c63d4045800a300c3208c7702c2058c3f08c7f18d205740228051018a03d4005803b07920234045842d0ae50486005832714b103d663f85a502c605742db838d06f60584624822708a610e40bd885080a30014601864118ee05840b187e100a231fa079c0051806190463b816102c6) (ReplayFast.packedGroup 6 0x2956290851710fa03b24fac0071abd272e17c802f00dd146632f827513961b3217dc0bf0a320cec17d40958866025249fc4c30a85245610a8ad091d304bc26280d0893b1274138433586b20cd2431c035127d19d60fe88648c3b016452a42dd867e187458b42d785ae0b74190462990be10fc33a461786f22b7a122c24504e1156e1758503101d139e34e8628837b045408581130ab623a206bcae91df6035c24f839f082a185c1e4802709ce06f478085c307ca021476784610f6244fc07491030a06101c2238ef713ea245206bc6170792139c57480d71df5185e2738ae9073a28d424f861710c63bec261843914b92106097884090c73a344318e948c2f0e7424f861690c717e42e746178c2e139c5748efb0002130c2a18a5d0e8644ac216817b1d9d139e2738863017e3be2431c4e70fff45847ff4675a1de276c42f831d09ee18d6223808489cf139c30bcf010b863bda273cae91df6139c1548183041e16c40f1913505d63b3c2658af3031912368778419091a1012273cecf0ede0aa41dd8771226a44ac265818d0d3218d447741bd837a139c05e8ee2837b2ba430b8fab1f62170c7d384c30a8606f489586f3054b0aa415246179e0202ec77c8ae91df6170c77b8ae90ffe185a273c5bd15d219d4273900b1f5e170c05d84d71fea3ffc15e84cb055e0b1c81086b50dea10b45a28863080d2bce31c84fe95df041c0d3842d05d62222371c4c70dc52ba62698f0095cf0f5426683c4935343ec4d44ae1800e35ba56fc2470bd1162600380091aa9052e291814b0b120f1a1c1c5f907052b5e56b90690a22417256bc50d0a1e419215dc19f0a9e14f41bc82ba95a7131c3e5424f8d3a131c155824f1251109e213839695a320bc35f4aaf9e8202f47794a079ebe02f47cf462b84fe18aa1b7c19f140e0dbc1198aae95670aa45594acd898e0aac0684ac58f12094a55fc38f0b5202da55ec2a9046d2ace87188ce955f088403748e5800202a4531835b0115200e2048802915704bc4724107880e208c08381a68bdf22ac2f74aa9870e0dfc106891b03c1299e28b8084893b127413a4a2186c205324f9c5570ada14e241ec555139e20f24f7c0150b8a13be46883d913de13bc1e149ef813a243a3a7c2ab0e9d020e2978082906f180441b49ad85aa28824c3c1f713dd25d633089ac920710d448146078c06181a128c44504a1189e31381748d6f17fc35b420b817a082a46fc0bd130d20f600a883c848b0b7412248d38176299a08fc0bb023d18de008863690ab155c4f9470f8b861c3a343c9750fe5189e0b8839f0736270c2f586268c3f237c1cd44d38002119e2e0861e859b0004049808d059a215456a43a789a6186a014d0a100520e9a166c00108ce2b5a014d0972376033c0148180847b08f41668226816702cc01d45a589e211d404240b3810a13d405a80b3048e169212dc68720b2096c7fd485588e20e6a428c851098e132c81a485385523e223a7c2a91ea51a1e77d827f1e5d19461f184210735176e0ac89568b070d9c1ac86ca8afb160c3a7457b8d9e15f436545698a4e101a122c241230507d606090a68357214c0d5885480db0914329401d8cae1b94343868105c201b419b81f500de0c2c36581e306ce0072280c5010ca503ae310846f0ca101b632b85bf0dca188432b86810bb601b436780eb0d9501b6188806c852f155c2bd91bc80db1a1c32b86e50d020cbc170829711a6195c37286810c4211bc036817081d703ac2b4451d8af6147421e8084954f126c29280848c2717e4309493d87ce0e361ce84fb00750e2615b8411082a0e341c48406906f10c441b90948cff15e426c85a70a710f2e4af83cb05c50a3e1878b23127a0782145c28b051e01ba1b1c52f15ba1fb418983190cfe1b341b187729073085441c49e7882e279c51a4a9f800213bc1e24a8f8bf217fc7a649b588de26d253ec3c902751c4e2fc8ab10c861c4a2e6c6c504060ab458281ad11e607542aa85cc94e71de449383e90a922a040e4805914e30104536c2df1519074646c81d1117d29a627c88b694cf0c3c1364a63801602a42f448df945617ac46f4a6182be27c452fc47507351fce00a85c5033505760e483e902b91d262e083d70bde13e4517409b89960abc04d468f83c21b342b187f28c3f0f5c3a441c18dca0e6c46981c10c3d118e0468463011d020e18a8ac70006044c04183650d1d06ae0d181ab1e21265e76a84c31db1092e125899694b700247014a5985523b4a429cd8910a635f2328c2490ca511de23b824b0ca1283e507827089a716842d784d294a703fc1cd4a51949a0cf2527c44100260f4c1e04a4d886244d485b88e11493102454b498588220212352c98515661a92343c6570d0d291e10a81e886e3195c1b84a0f893a036a4c4c4b3131123560d684b7087e23ca24eca07033e283c46a449b893a126c248c4cf095e021207ec0fd111d017e02f849100c11a162de868488cf119c23a808c92930cf421c8948947f0abc48c4a3d887e100a3a4c3c507861d242774a11878a28441e143438b1202241a14a2d88de099a38bc6030e2d21062638841122928a6238874a944f1574042408188d602024b8c97101a21d0c41346b38b7a06760ce817303361acc0b84a258af214e2511c0bf0035288615d83750535287646a8174941b10d40f449fb8512)))) (q (q (ReplayFast.packedGroup 6 0x131c3194a99953221525bac007101636925b9c01508cd1eb615587ac805b004411187a10e2222c4016495f8986103238bc4350e2d0b8e7f689291ec1096617d82e304b2257a5b8c3b514252dbe886849f218a0e7a5b5c6431f952d9e1ce84b5014920864108ee2969f001c6d24b438546246259fc4f7014d141e2188506954b001c6d148f98026119a422c43100f9068e1e488f8818b3a1c8538dae80a33b940d180c51dc63bac3f58977108a142c0284a258c0e225412f4051a1b6442477484c300a223da4bbc3d11041229e5b38926908b202c7ec4821800e35ea062cee30346031477587eb228a425c2fa90cd1ddd17d61578ecc818b3bac41088a7018a3f847ef8fc70c0618aa062ceeb018a0fa442240c59dea26cc89588450ef204e477382a9030206842fa80c50d4e00fc020837706fe002c30e8317030625be10781da914f08647764845967e35ec3018b430fe520861588eec8e930aa44d446c1954a44043a4896e85ef12cc4be8989162228920d1c1a31dc63bac8c586c11dc6068c8c585bf0cbe0bdc41081a516ea2acc5b54821801238b2360d0f70d8220840d28ab31dcd20867f188451f911b067f28fe912ee3f32277c0071b510f4600784ee85ef10a436041a39dc63bac5a78821114e462c0d18927093e43dc5b783d10bfa2d1c86582f710163f121e8cfd51f96130c1e84b6f9fae3fa426186a0914f045c0d1d18b21ee068c0038dab108a368a0d1cfe91b5a3f342fe81a29043462c87b8b7116de249c4d1849f16e60aa45ba827f114e20842618f5696eb00247174b7393462daa5b8c11716df2da40038da3055209fc5b6c60104c12dae0048e2896d3001c6d64b4f9dd61e640038da7169e3f748c58fdf168e432c87b82f71f8d2d3e1f48323001238aa114c965045121565a7885496cf127c12f4b6591023ba25b1c6030bfa3faa5b0d14521422d748488b1d16bf284c31f4b5d9f8a284c7aa4b4385520abc7aa42d185a21db21e2c01316860f121e8c27f07a12d6e6d190a71cf521161548845168d2d6625d8b02936f17f448c4977855217f41a546c184021b0446c4845a196233a0d1c1a3055224623f9c1a31231137e26f839a8f0b131421488448a031e143d8423f802a243448e858107ae17143f98aa50bea08fc4db84690a0212dc21283968c33186419e479183421fcc4bb820f05461e42556c5d50daa10245564a7b898a23e2341c49f0d0523062d7842a80ff230403f88c9919229ea4e5c30313952d5e21c821502fd29ce25d82ce94db2a044938a6d03921de41f4815d14e615b443e847100812d4e322913696a3171415848558c8a2c644ac8ae710aa0f1a5a7c4cf099a12cc588896501092d0e5a183c2969b11241e04a0f8cc2283a5a5c0150b6d0d5e190835701b12d2626187f0951308545444b478bfa436a1f1c3e707c5289e2598959073a10241e4814089ef13ec27b803a8c9b197421584b3095619344f2446588ca289a021c043087210d48374a59855e29625a1c4cd08912d066e682a71b292cfe0038dae9677161c37c4b398a1614447e34b378852124a1f9c3cd22360fca59ac4c7000242848dd9097075210b40bd47e394ca1f8c09d4b3383f60782313c1fb0c4d297e1c0822688e711cc51a4a5385e20952026d0f9160a013431146c7895e294c3638b2714be017a363c4af0d8d294e29686c782ae294c3634635866e0a841c3820c8a8310fc31a433f89ee0faa026c33f00990ffe2a083fe8c9f28d4327478d8f1a066a598c4f709e203b2597c59d0b3e12e2553c86f0805117620d8404877f12bc24885db154e11741df454189560f541cb43ff855a0ffc221854090fb157443e493782b2039a342c5bd06761aa41bf82e1126d0cee2de868506761a02596c01307812cae33080bf13152ca600783c0964f12ac20d4b218e5215fc16690b0933b03944ce86ee963b3cc477482f11e312c6e7968f310daa3cba19dc33b0ddd2c662598659092929a65348ad48e6305d43e887309303106405e8980889b11340ef871106f20832589d1a704d1190626784cd0a3a19041e9839a8c83133c266851d09220e7a1ffc2ad08360ffa1c9c6610725169605e864087270e4c4c543f78026118c2d283c287270b5c17c830307260fda588c65904d2158c4ac4b0d88460e6a213c4af084d1c961eb87248d9f16a42d784b912c91b26367857d0d9125961e9839c91af0b8446b457993ca15f44b2422f855a004c3948445045e09442bc853110be24444c24ad58b820f5c2f743e387c6021254cc3d7137d280658b81e28213256408489be930b118c05c8ad506f22a6230dc5c12315147620a898485b3100c28e840481c70b6450080e28757075420b82ad0c360ffc1d58a34933b0cec0ba4541933a021228ac5410a292c2e4de85570e512c26259801c960f10944ce4b0391c242ac84a43db8b822c0c1ed83c48c8314b43204a67801200146be4271854209c220dc52114cd104e20d8413010929fe0048e068d330abc8548a7f0d310f6e1ed8084836306c40d9806e91ab105c4f38b05073e249446a84b888b3176422c87f094330e7450c839a95f30c0c0374af3855216c2574c0bf053d203626187c88ed717e4406467b8ed619ea56fc06f0ae6002c056c0ad0bd12b4637a8382907b005441e49b38c0623ba139c27304ea26cc16a83750541) (q (ReplayFast.packedGroup 6 0x46a2b4c5bd062213448af83b7047226f4113845b06ea22c4500826f104a0a82277c5b3018912a656f8573236111962218568876f0c44268915f05ba1d9208dcf29012f025c08d837d0a5616f42038b01076e110c43e849486d716f4295836b080e2c041db84430b690dae266856e823714ac08d810982122c6208dc11b02ee171a1aec6ff06ea0d74254411b8a5616f41be840716022c1409c84150236279213ac46509b224da04bd18b0f3216fc87b827520f2415413f82a904c217e483b88a1012d0a2e0038dd084eb16cc003800907a2356a062c0091c1d025e0048e4e806b00d41458eeb04a6220477a40359dd6094c0c084ef006a025c7ec87a90b8e081c38482eb034e0daa04bceeb0c020a2c01a809704a606042e287e5125a3d4a04bc28b1dd6060412984ef006a18dc0bb85c70c021c640d29145212e42a404b80070bea09343bd87051b21025e0d28601228a425c47f909d229e05dc2e385bd018a3bd428586b70da6097c24f90b1012e0aa455982610e723a12062c1a50c02451484b88ff000e09d417580c50a16081a13ac1a50b7a2d0c13a47199fce210c7ae463785163bac300818104a613bc01a85bd1f623edc4e28fab0c6e3ea43a48d9f0e0b244c12f46379f6e093442187331f6e081c1758fb704ea0a8c40c84c71ea10a2e0c08eec850316f40c98221051609ba129c2531dd60a044af8705226a2d7a140c6371dd618041408181006a1e6c39190db0f1e1f747e287191da91f7601a86371dd61c8c3c7860121b606043cd82810b8a3ee476887198556131c54d82eb0e311e6e7de85c51fa518de77582811dc621e4391912b034a18042facee721be08d40be459b83ca102453242539dd61804129863710f1094e01a85c51dca094c1408eeb10f21c8c89581a511fe001c55a8b5a84a700d42e28eeb0c020a042778fb11f4e3ea43a48d9f0e4644ac40f82528503060477582810bea0934300859a85030a041268181006a3bac2e28fa71f7a18042fa87dd000e01544898da0838310a40e04777855e241c38c876e8b371b84405859a850f180442242819dd618041408879228a425c14347198b7a44243cd4281849a3bac30085f50e66457c10782808beb1c6401a4253a14e39e20c0ceeb006a060412985f50eee1fac8a290a108f224e45b08b5d055618fa49cceeb006a060443c8ee304a61ddc3f59145214242743e0899f003224e45a745f59dd606043f585f5017e21e477586379dd224e48a290a1213a1f0431b499f8c6e3ba22fac2530eee00d2129cee310f206047758ef5136644ac2fa90cc83033bac01a88790302094c23c8705226a2d7c49c8705216e44d4300863692730f3458742538eee3ba20c0c8791dd63b8c1e581a51dce0aa448c81810bfa1dbc865825304fe3bc45848ef290f313bc77747778b8a3b9231bc6371af51c7625989108e3316f44cf4637a14e129472e4633842a0b22277ceeb006a17041718ee885ef25f45c0898885c710c43008718849f03b45c089b8812f39ec7e78b390e1101462cb8a110b0216bc2284035806a025c12780511dd60bdc17187eb0b7639744fc8ee886d7283c73e42f7806a025c12780511dd60bdc1e882e31cba001c6d787171b4d0bde028824f012e00d477582e3138a1c2473c42e3856218da01ac097006a093412780511dd6286c41a86331dd61fac17b914521b6428486582e309de1ddc1b586b51ce50bde23c8eeb05ee24e431f46339f6e3eac73c8f510c060aac26586330e3a21e250dc097006a093c7758a9914362a6477587eb1de6436c86589291d99286e7db8fb11f6a180c7a882ab0dea139a507ce8711023a023bbc433031a3b32277cf5712523f5a04bc051049e3b8c277809702c63bac3f59145213a42843e08b4f094a2dfa277c097049e3bac27786379dda2d9477a44ef80a21e840088097049e000c23c82a316f218fa04bcb7300a100d612780511dd6025c27780351f9e3f147e48603228a427485088070f822df4301802d16d610c450d403589de025c12780511dd618dc01a87eb228a427485087c1170612947ab87771fa500d6008815b005a1e8411182b50c2e17a429e803501522086057839b14f20e7231bc051049e13bc05f8821001a283c1518b7a8c673eac7a88fb11f6a132c3f844ef89de3ea41e88aa489df0f4412784ef1dc63bac3f586331dd913be5a88050856300540ad822307a2185c29e409780a22dcc04b8ee700a2058c1278eeb056213bc5a787eb228a42842189095031a130c7ad44ef9f6e3eac73c80951f5d025e028824f16e6058c775815b0f42088c0df81bb012e13bc31b8fcf1f8a22047e346378446004415a806f0bd20be40ed81fd14c113be0b18aa506df004489b40979f6e3ea47d582b5110201bc7d782f901b2025c0ed424f92ee3b8c8c580511dd62d243cc863706de00342778b69000e36441278da686df3bac3008eeb1692462c779827f04c2002400382a3055638641b78d7a8c6f18dc3008b7497073a044058e7c96eb058c5bf85bb16ea27e47e94b7f800e35a25a4d18b0f3243dc7e28fcd1f8e2dfc7e48601228a2d2485082a3101a1e8473d497792ee3b8a10bc429042d2e0625d8503106d2dfe0b18aa496fb129473d47778eee24b25bdcb791d9924e677489391cb92de67748ef516ef132c3c346338b76226c0038daf1b22) (ReplayFast.packedGroup 6 0x23ac79b8771226a0e941e480090e6518c67338215000e00247938f35034a451c2fc8f371c1a1e646c245478a8e42a215cc11b000200ec0bb8631017e20cc4228009000e1cac15c8df71aca04e41f4839b043a029a395c3a11212398c7698d8107d20e6c10a840912861cac47048459066046c31880bf108a217449b84d31cc9217600084671da9211600084671e3120ce08d863108f200ec1df8e671dae21743554631823600ec4198631108a228473444578862115a422ce670c6303a4060824d000e211421987a91b0e3b643bc82150c02102431848458d563b5c21c8844906720cc49cc00710f3359408b8e6485e710d41794833823600ec1df84d30f523ca21dfc00108ce3c9a08dc00710f20efc08d803b001235947338df71066398c2ed872708dd176e3bc81390812108c5ac85da90670934419431b89960c6a43cc00710f1221672d8e630a8a39aa43cc3bf1aca0efc43c446f9cde39ac2cc8e5a877f0efc1d0888502ee45b21dfc03b023622140038d83045236241e58d81000619146bc85991b1908a62e0865d07ae08a425984ab0d820efc2378968854b44ac3c782a492071b7448c85fd1db92216481888512720ae621982a9042a180487583bd057203c43df83fa9273244c49bc4351229244e0388ed49207221401d8071109e3c9a442c03b110a240c78d84331da604bc28449038796046a284c4cb055e142247dc4cb055e25c2442c11b00e20f2c78c411b8236221473448b9854e26da442c11b110a22e2464c4c3100e1f2a45cc0071ac9221608d803b110a399c450c50d01ed1e1673687851cb5221608d887980e23992419c9f71cc5046e003811b1066361a437c2a90dba24642fe8de8906720cc08d803b10f221ba43dc12f0b2121e67998433122a3b62437c0711e5120ce08d89f71e39046e3d4811b106600ec427485d88722452427c439122a3b5a419c03b1065211610a894322ce1282419c9f71e35209600380091aba353c2cc8d6089031434493849f0902201e3eb878f0f9e425c55a816915211b2e36585590de1200e2fe81ee8dc7390c7288e530b32387a08dc9f70f5200ec004800702361b8c4018007042a01c46f08de3034a0372401c8031b9e20cc6ac480387b21cce1918e0c8dc705dc83785c720a606948c58ab320e5046e01d87a9000e002440187330236045c517849f0dc6365a08dc11b20a5200e4018969022e10a46ac48039c9a268c6ec47a98a1a291410a84350c021efc85b8903100e22123ccc3d906451cce83881171bc50ae610a84332142425c40387c905724362326c74b1222127c40140f98c022a1a01dc03b0a5603e401d80ff8cba14ac1be84070c9a105424a80ff073900f61e68a30807700ec77f873300b61ccc0bb803d0a560df42038b010e52111c3cc85c7027209d202dc5310e06163402d81f4807b1ccc01e803b001218a47154733841207d401e8a5a81132b8c167405b862a2b1c02b808900b6043a385c70310ba016c02b403b807618a4385409f813e276a385c20900750d761758112807707d41ae803b1dc51bde15384c511f50d7601d8a5b03eb1c0c20b841503e90b761ae89e483eb14c43818ac700ae0bd40fa42d9801239020fac2dd10f500ee01d862908f200ec074803d05b209340fa86c4805f1c2c0378573005d12e627c84b8807700ec45c82d88077082401e81771df60ab408282cf0d8a0f5408b800f00750b3e23282ce85b300f416c8ef88d8b299c702456b8b7615a644d913509860bba16cc2d90ad6197c1d0817707c7171c2df42d987c600f416c822f1ff50b661f1862902ee0b642b486c48c131704362456b807a172432f856b13ed0f8e10483e28b6b10e437b4583885a01f22b5c0d70b7d0f8e01e81770b063be216cc03d1df5087602c82d8807b00f4314803d01d2106442f809d080a213c02f83e3016f0a744c980b6807b00f4004821d0f521ccc004821d108a182401e856b104a391432f83b7004e16d2412c52b06fa04e4412456b874205dc15784cb0b8e15ac3cc8e448ad7197c8af83b7041e15ac2014845853e27dc7224825882a150420348198bf2068c09d421d807a1f7410e43df8bf2384a10ec0091c1211e4399803d043a44ac49f421d8cbe0c44268915f041e087446a8183041a0a8c1ef826e8fd717e440547e5960a23cc281842d22251cce01e81770b0600243998df7118638443bd8e128e6700243f287330f530aa42d891350f52383a399ce450e6616223f2c0091c121f76579913511361ce23d4c52b0cba0df432682c08f3700246fb477b8872291a3b2c7d70f6a1ce646488a88e671de4493864d8822157420b852b0c991c6624f8926807b00f42d9871885b308f40ef403d807a002404bc0071a9900f638c809708f205dc074803d0d8a15a406090b0807b1c64232803d059f147416c40dd8bf2451a01ec71902ee003c2d783dd020a0b3c01dc03b007a03744e081ce859f0f7400782cf09ea00ea117c7290a4e11144de8013045e06bc1e0471980121c143148e0a8e0b082437243e388321014427852707c6276a2c1c65f0b051b960048e0a8c6f42a409785468beb0f2454945b5880a213c1cd852707ca02122c1c31109a2457c11c822706ea0ddc4588583140209bc37282a08adf001c6b844ef898e1dda104c9db083221bc42f411b8412207a04bc09709de))) (q (ReplayFast.packedGroup 6 0x13bc1e841cb898e42a48b587ca82d70344017803b0286094c563820f1db60694300914682871cac068c1cb0076037476b82a700d21ab406881a50a8a172c36f87690ede226c0f28767219605ac12b827d098e1a642a384830aee03c40a141ef8402085a0e5c03b01a2069400484db1dae072c2628f1b0622383446c88191e6d072e76b90a907c21dc43418910834713140d1861882f70dc40e581ef034a05ea0f7c37101ba429c08d802f0012001c6ae8d99054e1b744018dee83970dc406e90a70236093400480070006004c6ab8b410dba07bc2fe8ddc82f700ec30080f7228e14341078ac704a503e68538d8881a300bc01d8f348143002470082a90dba200c76e403f89a63ca2017c03f005e0284052c2a70c0207ba050c007001203e406e80011c0235e4054892707d20284053406b8142029201fc0d101f2037403580d1007e3c72035c1390012001c704806b1b01034606e80f9007e000405f8009000e383c6c380a9124e0fa427b80a480d70fa4052403f805e03e401d80d1007e1314035825301762b1c10783f5124e127c2188a5c807f034407c802f01ba00fc26986e081a303e4017895f10b901ae26280598a1a20da01fc0010c02131c3e587f50f9e10b48dd909702f500be07c80dd00760efc2be80010552134c79385b10dbe44d43a0848109960634035886901a210b41e480d3025a0e6c1ce8093011a11c40af855d044a016401f842b039600ba240c2a91f3618ac0048e0d0dba0f3a1f0d0531f2243dc188915f098e138a1dfc5db00760efc2be8657055216c489a864b090212cc09c839d05820f840ac464b924e12cc79945db8076186c793457d807603e435583bf80760efc26d44e3841e1dda1dfc927093e0efc07c80dd007622a43e78b351dad0efe07c803b077d03e607c8ac70076138c2be85db041e24cc26d864b14b2060c3b8876f226a432c4678a131dbd192e07c80dd00ae15f4041803b0bb624d4318c0130b820f5c3608a11136a273c1cb45db8106186c26d84e512be24d22bed0a701b9138e07c80dd126600ec78d90a7158e083c49983f5917a360207cc0dd00760fd400389f709c6429c0018645069e03e43ad82a916d9138e4fb80070012429c6ad8ddf1ba20aa436e8de90bfa1ea44374481800e377a1fac03b04a6037408d8371119223e400384811b2a201c5694371800e00ec1a780dc84f3170413c43638bf2378a1a7d0a71b0909e61eb87f68237037400380f993ee429c6c040dd8076046c129836301ba03e473380bb001237dc442834f225609e473640f981ba00ec08d825306c602f400480071bee39a472d8e671aca21e449384c50f0a127c35040dd8076046c129836306e20fd427180dd069e03e42be45d1898e1e022becedb1e8a0a9c2fe894c81bb3cd4563834f034a083c06e8f3689c702ec3db8f1b158e0d3c0d2820f15863c821fac3710076046c1298363017a000400383f50c96361c233877913463ca420485d11e7d0fd605d800707ea00042338007100e1ce476a8d830e322ada1fac0011e363604233877913461b8420485d11e410dc601d857d0076046c1298363017a03141b1800108ce00ec08d825306e200242718e0a86e302ec2f3436380760dc4003836307ea000c1268e671aca1b9c72d85db110a11bc89586451cd209e43c245db87d2268c2ed8e6d1cd217f453d43f58f360d8e01d811b04a60dc41b186f707ea18c43f680831e7a3b641a785451e7e1dc42fe89f88fdb00240418e0e8def0dc41b1803b0236094c1fa857d0fda10cc563820f0dee0d3c76d877b1db91fb62be834f1e6a1dec79b457d801238340048e1101f3069407c43f586e20d8c003803b0236094c1fa80030afa2b1c1a7820f000e05dc3f6800f1af206ac45c8d8a8fdb3cac5658f2c87eb001c0048e0b00e235321b1c3710076046c12983630e7218c404183f48e73201c39c91350fd9138e7068ac70866083c2714363901a001c01d811b04a60d8c41982291b0d20ce0418dda86c700ec08d825302ee045c1b18f28901b0dc40038807101a360c517849f156e35e2406c927093e2adc48943f58aa210cc1548183077a1dc409690b7062a044c28183f50812001c3bc8d868fdb0aa43ccc7710aa2060a373ce6500e23592318c0831e6515f66c280711e4d146609689168107020c55543638a5e0d8a1b8c3711cc600ec08d825306e2001c0048f1b1c123604563834f00e2083c7908f190bfa27e43b88a5903050dc601d811b1266094a1b1c315158e248c02b431995fe15f41b84313876a203217dcaab0a5e0d8c3f683190626146416a82a10dce0bea15cc0071b9d046e01d811b057218c423c865d017e20cc3cc884f108a22142378771161225642599135216e39b420482c10bfa22ba427c84f1ccd20ce31882b9007622540048007114220cc6b28e650e3a11ba419c9371065228676b8f271e6a36142cc871d1e71225608d8631017e11e415c803b0f331aac73187991e3d211642281a50c0223fc4fc8770908b24dc76d47338852080431146318e6639a401d82b90e5618c2399c11b01d21ccc12680c090673b6c70081a50552240a417c8031e891ea60b482608e6700ec08d82b90c621ccc79e87998d3e069421a8215105e23fa399c03b05721ea4318472b8c0203d6286910d112a03d2318c6311cce10e410a8f35009e) (q (ReplayFast.packedGroup 6 0x246a541c39ad600146fc419b84963b4c0cd874d0336184c00781c28c27066c35786c10552184a360c6af0496066c1f681d101e607040e884691da2233426f81a107923b6c2ec8ede8d5f092c353cd790d070014700424b83361d34125800f0336070e38e83d912221d2c25580a708e202d430e81c31545092e1258f2503361a0c3538603055e24640d084e08d4f092c350d1691b011a0e301824b03360fb434181d101e6070478f8f09119a137c0d083c90bb23c8a341c5951696233426f81a107921a0c2e288550bb237540028e488d07374c0028e468b2b37040028e368497066c1258595001e0a9c1ec89110e9612ac053861d10611656125819b0b2a19d415386128ceb363c327c0051c2d1656125819b0c060e62125c19b07da165400788db0e3a0f643b189110e9612bc25580a70496187423881750e621ef4042829b0b5619d42b645958336165430b81d101e63c5c2e288cd10aa068430084599e9211647a746178c2e17145a588cd09be21540d083c90c02154230bcdcb000a38fa2cac19b0c06185c0e8881d01e616542e28015119a137c573814903420f241e98085099e046421687570c973bc409d8eee8b2b0af415585950c433b9440e81d1029219147888f130dd21a9478a86d50d3a2d52079c4670c8a03ca30bc60305a217145a588cd09be21540d083c90aa315446c485d91b1915460028e1508b23842194cda1000a389a168ce07000a35fa140c0150291066e0cd8ed305023b3c1f687df089d0a061408f631ee6171400a860308ce3db442a8f7121b61f641dd878b06510a06770800707da35e4007814903020bc428882068337066c2a88281200e10d410a82d1120d0a062a880070c020abc6c0811706960a022a8c6010dad066e1f686170c0218847f790070b8a05fc21a85512002222c802820f0335188630b8f2507da185c0038d81001e18aa30bc6170c423c1a315c1490e1214440c0462187da0aac2ca81810292187e00a8ef68c2f185c30c89ef1e2d18660038d8e8c2f001c30183ed055616540c08149002a003c322885704c1165609782f10a22165222cc2ab08b1070632c8959096615440e0842315c609a424a89250d09184e0fc88308bb70fb4301828512163aba2e5ceab055e26a22ccc173143e05d2075c1fb0c3e03ac515458ba2ca436203bc43500ed15f61578603069515de330827c89c70fb4271455183822152140c28120d5138e30188a488d317f43018fa2850310d410a888a81e70a0424884e301e611a416943db8b4e167c26683da81b32634037828d05f203622a3c30f0262266c4ff442188420e5a0cfc4351cc5066e00a85c5033e066c15181a108b1151613f80fc8a37083c5064329a13a254c34e86f504261e4425d83291525012e4c680150b8a07ec2df89910c42188c2b1804b0efe1bb2283c3c90342176222ec7ab20a10b9e255845c8503190417341ef8b3a07ba10dc21b050113de553839a89c716bc53444a9882e25fa253c4b31621013620b804c892708ec30b422989a608a2248c5c10d811216208839e890312ac248447b8f66193a211c56313390fd6296898087c302fc4ba42fb81760bea1dfc4170c490e4e05f8392874f10541cf43718b8a20f21a7c485074d082e10587fa805f0594017433785e21f1c4e342e78b82070436084cf05cd070632281c085cf0f5c516896885a717043608ad5128e0e1c35342c185561592147c2a1066e219213ec11f051e0d7c59142179036042a0f7c0bf0a3607bc4dc417f802a17140bf41ef8ac20b9a0e5c511215d0706482890d0966133c4b2845082ff247448684cf0ec2114423489590d810376052802f01ba05fc7ff90b11d223dac21a8215005e1afc3b8818f00ea005c0388db881bb00bc80580a502fe3ffc30080dd1b72429c74889f9214e3a443b886bf1ed5037621881a9079a00141f9850701ba38ca0bfc0a513ed05ee0e0842906460e7c1f389d504020192052c0a5007600bc77e40dd841e22fc80e40a5814a00bc01d80dd02b21804154817b1222193424f82531d9e1544169417b8b9205dc0b5c1ab123105660178efe81bb00bc06e82e31ecd037606e802f1ed600bc80580a5049a0a9c0608a4d0f31046e220890e814b00bc767811b005e029437986010c9a17240bb81ab0395046e0178ecf014a0376143802f1df5029601787fe814317e40d1406b800201aa046c6010c9900be01d802f01423cd40508007011a029401780dd01f23cf40038009017a3b6c7088d89054e20742498429105d028600380a501ba00ec0508f33023602f41a7411b8076037401780a5011a001c050834f0012001c799865d1dae228470684db0b32151440e8f390ee2124c2598b67226a108c16083e702b10286046811b0141050e52688050c25046e046854522561c8a041c0bd010503468538d82811b029401780dd0236023400480071e3e3c7405e8e091b0208cc40e80a9095207bc249805d06ee1abc20481e514c6083c47587691002184a046c11b0002029401780dd0cbe02ec05f8009000e3cf48a18d8701520c448af831f041e1abc027842d08f6129c046858b0da102960b58143014a03420a1c16b01a205ec017803b0286131410b8253158e083c3db81a5086205fa10bc16b0286131402c80d0828705ac0bd803b000e050c12986e101760c545638d81041e) (ReplayFast.packedGroup 6 0x1d1476880490e8a070478682ab022909a6024801307b2429c48884af095612245a641158c0201243a2865d2122427413082eb0f4609dc0f081e303ca083c78881151e260354584846e822b190c1c186fd0c21020e2e08a990092004c1ed85c101060f5c482890d09020e5c08a83c48337211c59d83c681db01240098445055a03b439485b30a42261208dc0490e3a215408d827b137e0eb41d889591632249429c819b0afe10a4166420b892629ba0e0c049088a164a08dc1c10235079e37a86488383012400984450e522c2c201836b0a42118c238841b099a12b41e083dd09fa261457d833a8237196402484450586133c1fb8517096210042b18268822b109416940838026046a024c08303ce0122041c08300920ffc076841907a503ce37a84fe8107020c02483ff0c82046410581c101e63ee40cf8f5481e7070404180490c820ffc20c811901da082c3a7862f0651020e024808301da0dec0fb81e50c820ffc20c80ff082e03cc20a819b0232102410581c1022a085435082f12241045615e8281022a1652140cf810baa3dfa08ac12f0dea04541559171062e232c50a411585e204bc15586f51416045459241c1809203b41ff841902ff03fc33a404b83be07841ac8a5f123501260248e670096012476b40e382763e62025c083009602fc33086bd06ae0a3415f849f04ee2d4c024817f13860704075876b0e3e038a0e0c661139905fe1e5804a81c7410c07e903e80970a04041804903820aec02582af01c64194831817f20bd038e071839880970aec0e0804901060ae4816906320be233426f804b0a0d0ae615d82ab05710aee041813701e50ae60e0804905724114821817f207d0ae60e080830092005402590911e760bc40a48eea8383020c09b81c085030124041865d22ee3c341578f1b04e324041e78398835f3e742fd8f9881c724043b5404b80961daa041c08301c60ffc07684190385038e0248e670107020c07181af07fe079c20b803b04e23d941648f7284e300ec29d871e835f012477e80e3810600bc07183ff03ce106420b841501da03cc0cd88250b1103b61ff8641055a0f64594839d088621f2071c1af0cc227340248083035e00bc05f827b017e19840bb827306060be413882d701c603b41f0828081c713340718281824a136a0d7c049035e045c26d41af810601240d7427b90aa12cc4be84a7099a133c1d8808508421a120d7c3a1000e228478d4083810606bc0f3c2ad0c8229540ab41af80923c345a88083810606bc32083ff02323bda0d7c08300923fcc00a836d08ce404c2e28855202e40647fe8f69055605fe37a85ff09cd020e041820b0c820ffc2048419082e105407f811901e6066c0d790cb02fe40c471b903303ce29920bfc17f1f063d4c7bf84eb1f0106be118881321b5066e42a84b3137e0f54342417f925211747e0411981f6046422181ae810705fc0418049050240b48228f790556066a0bfc04902fe3c340c085c5153209ea0bfc04902fd09ee02485c5002a27bc15d820f05723b5c13d827f000e3792291c5c507a2136a24ec0091ca905fe08b817f08b3001c6e14427908e157c37c43f98a5a0dca1d9c2eb0a06081a0b0c2eb02c10e3e0048e4a85930aa4317429d8976125a114c9e30be1067e157862e833718bc78640759ed200bc7bc40498336067c05f8661053a0d5c146807107a61a9c11482bf05a20abc21a90d9042a1dc43b6818f216e254c03a82f30592005c0248d62857f171400a849d119a0ad40d8429d833e116404b419f833615dc14e819b06ae0a3405f86610d7a067c26081f909c2452c123840e853b066c2bb829c84e30afc138429d833e0fb40cd824b0a462d4c11481810766055c07685030aaa2bc42d0827305d60e3c14e840908521dac1fc87c30ea6203c44c8ee084e702fc33082728767133c266819b017e000c1d98427161a0212291cb510335126e097851103d908a61e5819a833f066c0079136833708a40cd84590d41066e1148ed30336197411491770936067c77344e39b02001c77c419f9cc63c240cf8838845308a427184590d4d138e3a6819b04520db4767802f1da108a60cd865d045211648bb809705a218041cc4459801e0f6448884ab014e28a41a2c0b5070e091c5468124812f1b14533809684531d340cd8459057a138c1f682290cba0d1424dc65d017a2b742978aab029212ac24d83b316190d16155824b02a60fb4129812f03560d144f444e38336116415e83ed0cba003c38e8149006e0d1412982ab09c639840178e5e89c704bc502893708df3bdc13f8f1488b3066c1b6c65d22ed09ee00a85c5055609ec562434592760db48b886d083a3148c1b68956839724641a282608337066c72d819b0396003c1ec89110e9612ac20484e3014e11c4240882b0781072e237819b0396176c1e981d101e611642e58d6e88b3176c1cc43d39bee00146b241cb88de066c1f6855103a2207414280f30382184c2e28015119a137c573814903420f241e98085099e0464216864b1cc6072c22c461388de15440e880f303360af47518e9b1d3e0aac2b286208aa311bc0cd86131cc6137c1e488cd034217145a588550c2e180c2a846139ada00146fd446f8336184c38e811713de1abc72f846f1cc51abe7518e891d363a8430187ac8c27066c125cd65000e397a0e1c1c3000e))))) (q (q (q (ReplayFast.packedGroup 6 0x9f42ec865b203d054e0a98efc847f085421c88aa82a73bdc0a98ffb20163eac11f8e8d0076403c7b3909d0c5e1d4415180db0ab60dca11fc0bf214e36d411880051c6108c620c86c721dd054e77f8ef702a63be210ec439200208541f98db30ef6400c0ffc4170ca20b9c1cf41c58832101451e8b27073d054e05f8153000506ee2a084130805054e3228153118600ec0dd8fb1204e3a4c8118439042a154c0c789431ed906ee01d81bb037f3a647db8f73205204bc2da41bb837639d43bd8f6e837706fc21c82150ef606ec7d941bf9d2e07fc74a41538016054c00581c50c8a00ec0df9027204a408c0ffc2310daa049c59586bb06e506fe00581c50c8a00ec0df8dbf1b7a05f46dd41c591e6279c1d78a34837f0f340e281bf03520f34595867b13da451448c90a10192228a0e2c1a9027606fc51a8f6e837f002c59883eb082228f20ddcb2b06e60bac281912482fb190c36a871321b6427420481270f4625743084067800e019a0aac4d3047e06fc0dd81550222044c1a083690d99019e3008066810700c4311406780f60fb41268083228a16ec86d91bb1136432c5b785051af20aac2638929156e098403380ce82c300246ad407b80923bfc00383ed049a020c03d413585fa076a03dc0491b0d01d6007807b009204d40b0905d00ea3ff40be802f20ca01c439a811720be069437a84c70d3105f609a816113de40b20b0c00f00f6012403a813502c2045c03882811ffe182c8338601034a28fa0b0c3d9026a01d40248071073a27bc24f8f7510921f6a09ac00f00d601ee1ec839d073615740be406b81060584035804920220f647b4839d093e0a942e9406b82c205dc08b83d900ea020c775800f0092000c1cd839d038a157459f8f3300d6041421581ff0ff204d403d406b80d608720b0c08302c1073e0048e0c8107020c1ec839d07361574007817d826e1d3413440838502020a09ac00f07b20e7424f839b038a157425a84b7089205141e084bb026a11fc08787d705d61e3c86e408387b2003c0be817700ea00d41ce874b0aba01240418601039e429c0e2806b0856180484882eb001e0f641ce90a700d61d2c0e284090f9a42cc21685030782099c0a2810f03fe1fe20e7c0490106045c1e8874b21220bac0f181e10472116c30e81cf0991029e1ec800f096a029c2388344811b0f64007804911a202341e1417d82fa0a061ec839d093e0e6c0078601081229aa134c42b038b16bc23880a682fb01244f78f0e82d7029400140dd8816181a059c57303c502362c08a110b5e13d42d380b280eb023478d816b0092023406e811701d201d405790a707b20e7424f817d005e205c79d417da026205c052901880f70024371407582d6045c1ec808d01ba05f41ce849f038a01d4138876b01aa270c0754075811a037407483d902d605f41e8839d093e07143a5855d0b7a003c03a874d00f604dc024856d0ec214d42bc83c080eb127c0bb8e8f108201d20e2c02f0ed60c8c0e241cb834a2a220e2c02f102e12720bec08d02d60f6406e839d093e05f406e81cb02d501ee08b874b13b2152c3a683d9073a157400788c50856027423883c109921f840e2807a83970f641ce849f07a216f43a5800f111a443425d850307821d842c386d105d6437a0bec8ef221a44ac287881f1d8505ae046816193de3c3206ec08d009241744f7903d055203742ff85f92106420401789012021037602489ef207a0aa406e81cb2021037601790df05e2420a046c08d07b203a402481610c0203741cd8409015e227475440dd822e01240b0860113de1d2c817840901ba2b5c859416181d205f40b080af87b20e741cd855d001e04dc3a6842b0ada1104057846282c301241ec860107361024074816b00920f6426f839b081209a41e885bd07b20e6c204800f21b642cc3e683bb0a0610b41e082a921be12ec0b042699d3a082e21a8b1e82fb27bc08b83d9001e01241058601073610243e6889921b645142169021211641341dd909707820694154817d09762aea105c11707b2003c02480dd0c023fd4823839b073a0f44204849f0b7a1f348598545085a140c82583c10d920c6436987132091037606e802f203505ae84e87c105e6272485940fb87b203ec2cb8581013a114208dc78f1175020e15588531ef501260248013226e020a076c2af0f0d020e08d80490e8a004c041846704d203b4350411b810609a427140ed829207e40b8820b02e9020e04180ec822b180482040ed822a03b40b5811b150a0a04024411b82d6012408a811b05030a043ef416b81da0aa40b586dd05721b7a138c601109505ae076811502d60afc1cc416b8092045415d811b81da0aa402482c304d205aa076c04905863b4407681370235070615582610f3a1fba08dc0ed00921d14155811504e2046c0e0818b0bfe4112169c5f910250b265328e3a8587171441a40ed8556012408a8271057e221c0768eeb21220bc479d42bf80920aee3b58281888a259c07642718556045402482710e8a180408d8137038109c61f6811500921dac13882690e8a09ee3a682d084e3045415580490e8a070408dc11b017a09ea0e0c46f04c1045608a827103823b5c1548281120200bc76742819dba17f455e427185521b7c152828104e21b7415cc1fb04d2025a138c96d038200bc13890148503180455e41158092) (ReplayFast.packedGroup 6 0x40647f980a103020bc41a98348814320ec00b408b80b23fe40458fa705e20d4c7b1408b92ce3d8c21686b480b300440d38223106a077c38885a50b860c5c1bb8379030a0d6c0eb820d015218b2010c73b0402107c45f823d00c5005e0108017011602ec76780a1006a035c067805920223a4430082fd1286083c8af8783099619e202cc0cf098a128402c87af0f623a3c3969109128600cc107915f2031035e04591610116028476780bb006a131402c80d702620c448af90f7041e13bc7f94131898a1e0c889848308621f3c59a8ff281af131401a83a10446457c26b878300f22bb48898639085a2f541b488228143022c8b0821d1d9e022c05084f708320b5c32f83b6814308741f680bb00020e84314808f02a600f42e480d721ee2b6429d85830c52101c11589a5124e0b32045cfff01163ff42188f6509421ebc3e084570de5022e7ff821d1d9e028480140178042022c00b89f71ffd005e010808b13ee0084045801706323ff200bc03b075a3fbc7d489611b663d9409880171d1504c601d813f1fdd03c626582af0a020632045c08b1ffe03c40988e9102a2026c7fa415193763a4421c90210742135c37d84cb0dea0d0410781e3164645c47d7812f148504c6078808b204204fc7fa812d899603b2078cf6b0117054404580f104ae09c477e843111061c548898ff9006a140c284812d0261095e80388831ff90546078808b02a204fc1d084d7098a0a1c09480cf0752406428189c50dea04c41b48bb281e3022c0784151a00e22047fe408f834e088c008830f02a5022e1d7897b082e0e841f6808b007a1de404b408b875e25ec14e40238cb609f2010c02100460b8c808402380463b3a02dc9d70d1d008e1438efc8043008410e82570076022c02d84f7083207d404780231d9d023e10e880b0bf23c0a02dc62900b5022e01d821d1fea1fac7fb405b80b6000411181a703be0e2c388808b011e0c2c1068447138228840a84257843a3b3c12b82d720423a44194c4390d690b5e29d880a84af0e8476784d7043a093431481bd05560f0c12682bd055613142a1912b0f1e095c17581e3041e08940c186fb0e423fe2025c04b162e08340f18379062d06f60008223034e0e2c04584dd02060d6c4304029885a10e4201840711e63a6474b84090a0600a474a41918c022a0a0c3c4290646080445f893100c103c67b988811ed1034e47981ad009a11cc229407386ea0e041138710805327f419585d480433b3c010807300524044061c60116e100a626286ad0556030c2188437085e033c6698cd1214e04fc6db8ff3054a00a43da87d7104e1e2423082d712d6120c34b8a9b09d21d740788514818716e42c8888901e20bac0618034819f10c421c8e8e818716e428c859080e701cc810901108621ad2039c3a109ae093426282ab00e60af406189c500f22cf2061c24d057a131406190191ff210c42dc85091112140c096835c81870aac1d084d70dea0d4c5a282eb037901ce039813f065101ce21c86b5050e4062010cecf076200ec1d6802100473fd47d78aef1d2210e443d4021875a00ec26285430e861e3c01182ab1f4e033c2c7866b1d12440c85380211b61005e21c801700e5008e4b084c50a861e3c3a183a109ae0aac3f28569159a2a6c57780cf025a0bac06981e306d6000c2c7866b030e06446b591030046030a1b5c3ad06d50ec676783bf05560ec41e1d0211fea0f0626587c5054a209a1dfc3b120421ad457784391d210ec63f283af8ad214ec2dd43ad8e1607d21d4c7d306510db620c885f080a02744ad432986523a3a0bcc43f02f10dae19e8fb2857f46542e182bf0cc50d261a48f6886a7132c079434f8996122a1a2ce751d321ad4745434189960d4a086c34f09b21614086432991023a6218cc2871ec90bf639691230f5e1efc25242f9882e0df2012c1a9082e23cc58281ad009a0094239841b08a62c9c008839707ca21cc2f585a30f190b5e2618abb07510afe2d783e50d4617ba15dc4c30f8901b6582804d0a3e11cc23d806d07021bb41df42b9817a14b44c4401f93b643bc1e4801e853b258404b4281887208541a94269887218ca133c4391591087646a88c28353105c4ac403d83523ff401e82710cbe0f8a0d4c1a9007906fe0028e3483533bdc01d88590a7606fc32d81a904fa105c58281ad0a6e0c741cf41bf8076068c29d41a98cc20f8a0d1c04d08e600c204fc52d12ce1fec21688df053a0ea2023c12f11f500f677e803d1dee027c023900d0076409c7d8868b1ed9011e77d8ef7013e00f423c804711aa3c0c0d18ece82a7078c1c583030bd1011e01d8479118606fc0a9842d087210ec42f84031cea3a546fc8409082213143218a65020a00c4023889282a7054c3bd807d1ce9054e7b78fb30a1e16e204fcef7007a027c7fd900108f23d940a988d50346400a0a9ce8b11861dec801409f813e403401d902715ee2c8c13e81e50472130c107865b08f60d4c812804d085a408c20184090ba9027e05d803b013e429c57b8b2304fa08e4107865b08f601348a381a91b7e2b446dd409f80762bdc591827d0472196c113847b06ea0d940268b170262027c42f403d9dfa054c77b826707f23fec800821d1d1602f429690a7160a36cc01e900284cf402c7ff90112036099c74888c30ef64072133d01b0176429c6dc83cd0352)) (q (ReplayFast.packedGroup 6 0x23e21887d4805b1d1409f80c3011e02ec1118011005a170c0d381df0e220c0c13285e9133206e40af8a6107360e7c055833e805b02ec1118011005a1e840ad854f04ca0ad424981db0bd201bc0fe80c710c62082061c745033603ec0798035040604fc0d38103104610b410b905520ba030c30542178c7a1ad479442039e8603ce07985c5027e00444f784d30446056c158853d048e0904316810303b506f64f784e2831f001c6eb40f3811e04fc07980bb031e06f40f6c86d125a2dbc7c841bd811e04fc079880b031f088c05d80110ed6069c0ef88bf13960c0c13285e913321d1c53040f3811e063c0799053144a416a079c18f1e623b540d382eb098e03ca0c7c18f033703a4060813e831f023c0c7819b037717fc405419b8eea04fa0c7c18f144a0a1c770418f9e763b5c0d382eb06a505ae24f88b30739023e04780fa829b002470c414b8012396207dc13f11aa03ea082c0091c2d03ee31481bc818f088c00885e910ce27c40a68822814b088c008816b11ce16f42e181a703be1c4418185e9048601bc1598747048a065a03ec4c521b601f488482ec813f08a42f9407b8986185203cc4c11371004e00980490319004e77f807b031a004c32f89cd00f6004c03c865f062227dc0f180a5041e16fc2778f6c80f301ec009865f031a45dc77b406d8b8a43da009c0fb0026027c01a827100f201b40c6864d02ee031c78340fb9dfa027e036818d055a027c00783d90b66041459f839c80f301e41f6806d031a052c07d8a251ff1052e03c806d1e0e092c7678435098e1c6a092d0b705e503262d085af09aa293a03cc06d002606340648125006a01e44e28e8f1fe6171400a819b0dea3da40a5812f149504960c6806d0b663bdc2e2808d013d03267fc90190b8a005410b812480db0324009818d00da063c783406d80da3bf20c4c2af098e062401940c9831a1d1477b406d821206fa009c07b040606ec0c6801307a23c1c036850b04963b3c21a81ed07f61c6c064858a80db06340dd801300f606340bb806d1df9080e2de827c837706ec77b406d861e01cc0368af703c616cc58b41bb80f602ec8bd818c80db0ab410183ab03aa06b4482806c8027004c3af807a83131b6c3e2416b84462c8a047c629043a023a0a6c5a1029901ee00b822b00f5054e31480fe80f7054c03d818d00ea003c1ec8109055a16cc1678105071901ee271818d031205ac0a9807b037608bc3008ef7042a08fa117c6011d123a4c3a48d6a8377186c36783d7011628bc50c84f915a901ee0c6818902a605ac03d8e5f01163c04781851b02d9055600a85c50d0e09244c8407b802a01ec30083ed123a243413c84bb0b021c94216803508a21c34367850302a905ae2718153031a08bc3008745037608f477b801302d63c0211fc1ab228d08f600985c10c3609e44bb863100ad08be1178efc837706ec01d8ff482a7005c0a9822b80923bea0a8c04902a1085e193843d0b8a0f6454f8960837f111439489bd0876269c596839521de2c820ddc07b2021027e00b809e82a7054c0c6807780ea042403b4153831206342718f0700f6142c76781bb1dee054c12583fb22ca1afa0ddc189031a138c03d8f070a1618042e280150586000c0458283067a3c0a0c7c8431d9d054e03d860111f2054c0c78db11086364a0c7cef70c02210c15489a91ed9054e7fc8dbf02a626a4813418d802e3bea0c4cefd10d6025a092d0191b7e16cc0df410987b224441568250813f025c2d98efa80ef003c15683d90b660e741cd8b3f014e02d450c824709f60492036c4b700d900f61d58b0506e2075200bc01700520f2c00b803d005202fc17b83a102120fb4094824f0cc20f8404f80d3029e060403b80450f86049c288827305d62772063c24b1dee126c767407788623a647708ff9025e085403b88c7077a1cb406387af2129027e00b803d005202fc0848961013d00f600b8029017e27dc01e405f8aa6063c317866d091500f608480170052198412683a116a6017c01e813901a604c41388ff31ed23a3c11f818082630dcc290851d09ed017e0148017021202fc1d0805f20323da41a78e8e8213005c0148109086202fc09f89f71dee3b3c0788f068213005c01480bf214e3bf4118809681af149410b40d3861e0b2c567828e80bf258409f815100bd033e28880f68053005c01482e303463bf2014c2e30051027e0c8824a8117061c04b4029811600a480c8ffd019e1ad47b44029802e0e8404280d3005214ec0a88345013e3d9480180b78996252204fc085005202dc000848d09ee017c5548411020a117c22680d7157a027a06bc1890b7e16ec247913508aa0e7205bc08500522af402f8961013f06347b1405f812e106442f840500be11ac28b80b68117027c04590191ffa0bc41a98f688117005c084853b01162af4803812d1ec9027e00b809f0302406441d81311fe5027e00b81090a76022c04f900701ae3ea204fc059013e1d3c11b41a3853e123407f4085835202120c6c6b51ff1054e7fc82a71ee5034e0d480d2821306a458281ad082e068c28b81bb09560f941cb40858966196408483a7073a12142df8521010a13f419d41518a5a259c3fd8b0108a6260c1fa41319ffa0aa45bb8f6881af259c7b2842d01e10286279833a813f02f41da809e8117005c0458ffd00b23fba045c0170116) (q (ReplayFast.packedGroup 6 0x30e0248129099600f405f82fb060e074401a8773025e163c51d8a3305461a341908a3904c6235c2e1918a811b00f4028866104fa014401e80d7084e012404680c3025201b40a78035025e3cec21c86f51475035e04680c3007a0144045831f039d030e036803d00a22ba42658231016e122c0a540b78352105c1cf897f08e60b9a046c0b700d9022e05f872704b101b6028803d012a01b41f6805103021804045808d00923e5c2888706811b014401e808d012b198405f830f023e0b2c0f78acf056a025406b8110812b0ce403781f313a10236028808b007a109c024806d07da04a40a78181025e012421a8a3b0dea3cc2045c03d07960142036c03d00a201b405f8049000e25846ec406d817e0124004800712c208c46ab405180a2022c0368e6900a2022c0368f330c020732036c06d12be399a036c06d011a058c06181f5001202540dd40c380da058c046817b007a24cc10b408d811a1dac405408d807a24cc0cd8034811701440368009011600341d0803d06da450c001408b80a20024461808b011a0e841b6807d1c010236104820c80db1394125808d0186001c0aa800709860c4c03640c3811a001c00483a1037a15aa046c007011600f449980350186061c0ad880a8117022c01e406d8916379a028c0511e521c1401e8935001a1d7c01a8f270a1a1c24732405180da0144272406d802a00f42e28007001201b43af8051011a00d40aa87fd09b502362d98d4c8117022c10e819280a300542e2808d07b223442d980508327197c87b831110d6457c2688635032609ba045d0f70622086c8af403d807a022c00b41b9819e39c2045c03d05c6022c3cd82091ccd022e01e808b0372086411483ed02c607d40f48a82845306e42f342198372002470482091e3506e60dc82e3007906e60458219037200f41aa8035087221ec76b421f81f63b5a04ac095020906ee0dd8e548433022c0b181b9007a086410f81f58ca207d210fc1cd03fb18041e7419b833607362dd8a83226a07f20cdc19b039a0f3a10cc1b9001200f40e7895f1c1d085e01a8009039e383c0e6c433039906e6045803d0372068c006814900120e84461836d031e08347018e1509da0412106c5f90bfe39620dcc1b9007a0e841b6800911860f7c4058e010652395a0dcc08b037200340608002841717fc45242038c020d1a0fec2671e65075e21987d48373075c0dc41f58852020a0f4c60103d1020e100808283d317e483041db916e14720ebc657058d03de206873d01ed06f62fc85ff1bea0cb46b141b983ea1b0c381841d0b1a14c4119831505ea1bc43ac418f83460212061c0070012030c6ac84bd1a9d05862fc807c815b10cc4e3408b807a001c04b808b1b16082452884da80d735cc5098d66807b004c01e8e65007a01ac056818f02c23c9c798800d0c55063e0c7803d00d63ca438b8f26831f02b401e8f3082d312cc8774161807a24d2079c2ab109901ae01e836d0dca00f60b0806b015a00f403a8ae0807b00f40798eaa82c301ac024816900ea0a2c035816102d201ac03a80070e2e373a0b4c5b313de16220b0c0ad00d6058403a818e82c316cc1c7403d802a171402483d7007a0afc50841558bfe18046f3406b82aa001c03580671b0905562d98155022e025a0aac0ad0b8a05841e885c502aa05a42d981b882d3105c0ea90f90cee25fa0b0c5c507a2001c00a85c502da0c9c107842d03d236220a9c4170e05040e0d085f4815b02b478c80ad037903ce00a85c502da0c9c2e6820f085a07a475640ad802602b40ed81d702a603cc7328ed51e4e082c30083850812256412d40f382c6075c0a980f30ca200c400487331c1503ce0b085bb21b642dc44d90cb07763b540b480f30cae3ca476a810304a60c5415585d082d30584836907120de0e1426381691031076e05681531269075e382815380ce17142918001055a0c9c16783d5153d02b6056917b1df502b68bd8961126900a62e18218804b00b40248029027e009400980bd000e1b946c1881d166e02b2012c2e3004902b601680bd0446078c38881df061602b208ec91f1ff5028616c8ffa805300b402480291e3200941f6802d027e02f40c0802900b3033c7924029805a04fc05e82230026004401481a70e220c5c1bb8379030a075c4728105005a04fc05e81a704461c4418b835b104610b401283ed11da0602014c02507da00b409f80bd0302088c00980110b86047438783a305460d84411842d066e1862012c059004a00a411188bf039d00a60168059004a01240144025805a054c016804903fe009202cc02d0092028402c81db027e00a40fe802c83b7028402c802d027e02f40c0804908f200a43b588ef0f1e1aac13f8a53070a3e7202cc66500b102860508f3900b300b402480590cba14ac1be84071602111c13a85a705b9028609f802d009202840ed802903fb02f411181df0e22069c18580ad09b500a6014900883b7054c01640a1805a016441a85c30cb212cc0508499092a0e7c05e85570a72167c34240a18966129c050868480b3016401641b9801227d2056c8e5015a08320cdc6010bf242020b5cf3d14ca3cfa016c02d04462b1c09f915f0181058630088e282b718041b140ad8022087c0564103864a143444f40fb898a16ec446913502d503ce4948f2e818f002470940c3800e0582055c4311051) (ReplayFast.packedGroup 6 0xa4432d80d5045605d40fb80a304661aa2023c59905ca028a015c1630411002e09b80d700162764115899b00de0c0c0f081e50e9a022c08f8573041e00ac05a8209008e1cbc1a681d3012604bc2a640938bfe0582023c2b70812451484b8047013a16ec44d9145212e428415b84110306024c24180af120e1a447c983831f2902be03e89968127140c287840701263cc204ec161035e06a2023c187013a3d0479e8e69008e3b6204ec9071eb5024e2168453074a167c10c400b8e9a035c005820900560274045800b012502761ec874b122228642ae88c0812700ac049809d01860a140cd8765055e1d0c4748b631dd5027640581ec8127024c0e881cf01860a140cd908d008e4222049cf290b763ccc4fc8e68801708ac4cd85730056022c0578121013a002c853809313560d6c0f1408b93b20c3c045899b164607841b289fb0f7601ba06bc0f501ba035c06d411f9336077c0f181f115f1035e06b874d041a17e410b40d781ae083c3a69145212e060c15786a681af0dec0f8899b0e9a078c181806f051205cc0d0811f02aa035c0e9820d069a001431b87e882ab079c0e984c500ca1dc4854411f86f607c44cd81e3060601bc144817303421d340aa811f0c9d0556114811f8dea055207ac74d1336022c57b8b2303e20d9403789fb13d6234a06ec0db0e9a00ac090823b02ea1dac108828d023e044406e409d813a112a06ec21b01ea037211dc02b024208440fb811f022208ec3b5821b800a086c706423b8056048410881f7023e044406e815b01eb03d46c240dd9dd636bc6d580dd1aa1055635382af098e121a06dc74d01b600ac15b840906f607941018154830f41ec83b85d520f105566f58de90baa37b206dc24302aa1d34015822520da41dc0cd8e4f030e43b40f2886d11de263c89580da82ab1d3401581550489061e836907720f2393c4aa907a82230c3c0884155805605dc0c3817114de08ec4c782031bbe356c6f48ded02aa369a088c0bb0221061e0158186848b061c0ba424380561d343b5909d0f82080c6ef8d5b011e37a20c3c1e50406061a11fcd83047b001470542338b4e13e43778aea816b003c15683d90212244450c893d09f6258c05a422f8a1e3baa115c2890f75071e14481c702e508a651f8d9c844b170447c83d7145e25a450c8b2f0ec22b9210dc0f51c05055e0ab8e0c84330f2450c4217800a362a108c9250a65055e0028d8482432cbc2b6839e823f1fe4408839e8057198413e83cb00560d5c13b8a23023e01240908661017e1af424f8210805700ac0ab81218cc202fc09086bc82af198405f80f71dd500ae1e5802a828300146c6402b8cc202fc35e802b02430dcc0138b2680f312a451a85bf024217743d9402b944600ac08f80791e9e3ce43018e151e96102c5604079823e0d5c13b802b00f23cec70b8f4d0816050458183c909760e6c4f98156823f0d5c511866103f616fc3138a2b0b5604842ef854a80f3198405f86bd093e0fbc79b8511086220dc02284bb0f7e055c85089f3152d00ae330802b061e266c3dc811f13c207341af806e805702fc1ab828d051201e40fc84e10006452c015824700de103c181822513c101e658a807881fb03f4764421386a219ba108cf2f1e4e3cb458d83f1168d082e1cf839d07ce1472104c1c90a922a041f48779124e1874538413d879204f2101c0051c1d07d6211857483e7167c2788539163107be20b82b683d3251c4a5840283cf17fc2fc907e83a717e42ff8fa283a317f42fd9082839f3f842fd8fdc839b07c44908170838716ac329854b0b52128c438412983c604a40ef41bf898a2d5a0dec60112a102ce19880b283771b2c368411b823624fa0bdc2a702f506e62fe880a80b70cc44c3852700b5066e0cd85fd0c0641fa0d7c5bb226a01f41338e72835339f40cf8f5682c33f647b081611fd5066e83885fb20e9064e8588210830f37a46ad8deb1bda25546ef417b8b621314032416383920fa4005897882ab102c44c414f8342052e0b9817104ee0794556412983e20c2403740db841e336206cc9a303e9035e02481be815f042405740c9839e3bf204ac0490191023650b80d8811702ec2a3406d8dca3bea033c16500cd01ae0e9803c804b009401e404d895e0e9a016c02d007900c615685cd009a17040184065913644d4177405188522364100839f00ca18942b083330dd900f6009803d00da396a01ec06b012a00f40288661011601b405f827d079646540c0820b011a42748a781b900923ae47598eb703ce1bd4175830509cd025601e805100d61984045806d017e035c26591951d7a0f2c76182130d3a09f40468ec081172ba405b406b80a200f404a80db0116001c03683ed00a2180401e80bf0b7644d44b0806a81170fb4028818100da180401e80bf00923ad40458eb9011a144475b909d0daa453c35b40db80da00f40288661017e035c09482031d7e022c2658ec30dea1e1c84e82a3229e036c08f82eb011a1ae436a8ec0825300f4028823100da00f402880bf12c2070a06bc0491d622ba41b98b2b07663ae2046c0490119030e23481ae811b262433f897c80db00f4028806d017e001c4b08d7880db01b40288049007a132c04683ed08661f2409487b1227e030c21385770996012401e814f006a04bc2c78a3b14660a8c346867f064228e44dc867d11ad)))) (q (q (ReplayFast.packedGroup 6 0x2ac0a3c6010bfe3cea08ac02d007a0dbc01240ab822a051c08a818b036628ac08a80ab001a066e2fc8d8a815704540c380aa831726340ad4187931a0dec0c183310b59060e0018875034606cc35982c70181055e0da8157115a05cc11182d50e8d0456055817b022a144a0bdc00b00750456055814102290556031818c8283230c0ff88d4822b02ac3618137028236c2055c155015604520adc15f0b5902ae0aa80ab02ae05ec0d98a2b02b505ee0aa80ab02ae26340af817b03ba056a0bdc98d02c708843bf806e82bf0bfc46e4157915a1d3403540ab82aa055c4c68223034e077c0fd80ab02b61d1c1dc87ba82af055408ac00b026e04520aac0a70c023c340a3c02d079600920a0c0091aa504562fc811481af002c053c02f002500c60a180d100623d240d280d71e9a190c0538f4f228a1e7c56d40a7828216cc05340d78062062c5438e708063051c79d8a8f01ae00c20a3c0d1028e0f6408d41478016051c1918040828f17f47a640d7855a035a0a1c1170283034408dc02f0c31043e0ec897302e103d62dd889b1eee214415587ef0db22adc130869b101240ea075cdc5000a38ea06dc02f1e663d0c79e857d1db1015e38185310b1a0c54563805706861ac2041c40512b6100a030c20108520c8c041847500c102a64358a7e810301d4040406382ca009478480a902ca00940318f0c8153180403180a900ce0594012807508b1035689a8a0312f902a60318165004a3c2c78685bb226a284c7684081800e3702031c06302ca0094784406382ca009403185b314fd018e0318165004a02a4040887f04c102a62b58f0a81030594237818f1e1d018e0b2802501b6035401082d3034603aa010c8bf107e107c39d8afb0ab2018c01080a90101035606d80d503460312075c5f92091036e0b280250a2611e410e40d7835a12dc0ea40d582ca009400485ff1c7d034600580128187034473240a381463612059c50b045d02be017818c811f00bc005818c80b7002c04b4041820a3c1a005c74d026e002c020808f01d6016a049c2ad01ad016e5478abd01b6002e02d808f008201fc0f2800b056e024c2048411015e05ac048814114ca046c796409181ea3c8202dc0c3011e002c020817700b60adc1bd80930812048c0f281f103ee299408781410122035452b806f0166022c3ee82a9163a2bd4732414182d61f74795410f8082023c0058f191e3e3c9478e809109860a0473140f594ca3c7a075c465055a03aa02dc37b03e20adc8c585c714ae016c06a40eb859e12dc57140db8016010404786a1014f1d2c4888109014d035e4e68a2f0ce62b5206ac411096e076a048c37b03ee07c452b806f056e10542088573015e078c0af835b0122111c2a084b7116d02d67558a651d5902ce29481470612043a049c0ff0109023e09b800b02861d3404740398c0600e2047c00b016601d4049808f018502ce02080b31e5a289c0b18f3e8167023c049c74d001602cc0498f188167002c7908041144e002c0dc8f1c815f15240e48a81124e0fa4545867d0bed02ae0fb80b2811f17f454240418e9a01040478049056e0dec05a81ef081226d40f28491018629940a0408f8e9a02ac020800b00ea05dc04780c281570104005807502ae0104055800b00ea17f41cc86a681570104005809380ea1a82047c1fb00ea012411280d5015e05c2020c74d0082024c04780ab00fe07943028041056e00ac2048a651e5502ae020823e812704dc79640418082023a03fc9d903be07843de8a1c80830adc1bd81ef081207940208f4b01ae00ac5328f46808307bc005804100fe3c840bd8edc80ff01040f782b706f60794204807f0056024c0bd8a651db5024e0f7802b001605fc78f407f808201fc06d4041856e10540f78389001602ac0208f3f1e4203d40758ef10b3e1484203842d0a8239b448a8edc80830dec0f282b70812002c2ea8155012500ae0e48a8107d200ac17082df0bee11dc020417f825e0ada0aac2a512d903ae208887d041502ae0f780c3056e0dec0f284090baa05fc04540939e3a03fc792408f8156023c793800b02aa03ac796408f812602ac0478137079e087a047c00b011e03ac0b1c2871db9023e2fe80fb011d024e049800b1e4e05541168f2c82ab002c78c85fd07323b52049c0ab0016024c0aa80eb1e6d05560058f1b0c0a0552049c0ab0016024c0b1818301d707ec06a815d01d61f4454e41838c020e6476e41638bfa0e64047c5bb1c0242dc047409380163c74049822d1e41024e00580ab14da3c7c704840b012610c432181e50fce1cc44b740ab8156002c073414382aa3c6a055c1fb0186002c055823f03f6050c0aac3cf07323b5a0a1c5fd073242743e08683028502ae78d8f191c1218040554143811e3532049cf1b1e3238240498f1e828320546c4412f8b360dea090c409056d03d605e852d11be125a073c73103c10376024839d073e15b42368afd0856268407340db80161a82057ca6f070e2a842cc400b801602bc1888b3281af050470a40c3842e384a057c00b0622266c057813322be0d7c0e6892b14ed02be005865f13360c440dd80af0dfe25142bd40af86ce457a051d0a71ccd02760d087e28127102c0a1408b8406361a005c1770016196c14885bf01aa011e148865b008e29dc0ba85e30145011e04582910cb629dc02381748117) (q (ReplayFast.packedGroup 6 0xadc1c481190e9a05bc0348029006e167c1f58a18806f26c45204029856e0e2408c81ef0e9a05bc4c681a3010a07a401480670e9a10e411e803680cf1d3401b8005047a077c708403786f6079415b840903de362c53281d31be21b546f940298b8600a40db85f111fa027a00ec08f126604dc0128153006e3c340408067003a3c2a040c08f126604dc0128153006e0074040902a811f04dc0094037826e029a00ec137074202bc4998137004a023c78a801d093e03a44998137004a00dc787408f811e24cc09b8025006e037481781c3219624a47bd40dd926604dc01281531e1a0a1c768408f926604dc01283a1033500de4998137004a054c047803701ae03d47864037810a04dc49980370cba16fc56e84ab160e2aac05e8049004a1a5406e84d901c2043415e8301061a168409584290646064c2f285dd0bc20ba4098408f8092023c7854113898a072207fc4cb03d903760248add1556044c25584d8810b2d4c04286ad0cb212cc322804901fe063c0be89bf12fa2c641cf80bd0aae018c0f9818d02d204dc21180dd13e61a042f684e082fb256407f8b53010a1ab432c84b3009208140be859d0b4226fc031818d026e108c2158b1309c1081627889be82fb012426c40ff809212cc0bb80dd124e2d4c005818d02fa138a06ec65900920f8a042c72701fe037432c84b30c8a012405f839d12b20214012816988da16dc41683eb152a03945048680810b12cc1ce80bd010a03742d381f2810b037404240ff81fe3c5c06ec0ff01ba1d345a981558092055207fc0ff0092023a07fc0491e62289c79d81690016010206ec4b301fe2c2406e41459d66299475a40b785f202da089c0bd0a4a051408940f583223982010c02101e9080e01088f0840300841c241ff80420d2a0e0c021038107f601089d283f3008451f41f580421fca0f6c0210721079e01087f083bf008425f41dd804226ba0edc021046d075601086d883a7008414c41d1804209820e7c0212219073601087ee8393008444641c38042436a0ddc021213906e6010860e836b008430841b180421ae20d7c0210c7500e62858941007101f6010807c835b00842b540fb804203ea0d4c02111dd05760ae802a80ab008402a413d873e0e74204813c834f018c0cdc0171fe105f6010844e82c7008447b415f804224620a3c021228d04c610286228207137c08188cc81fb00848a240e98042173a06ac0211015034e01087d8810700842dd40798572051a022c021008a399c218833d0f9a44d45244045808a39bc0748147002605a43cd4045808a004c021807909d6398a03cc0831ce101160418e710042010c3ec87930016398436a80d300f20bc44fe8e6b0a061c4c306804480f301e475540d3836e052a03cc02102f901162ea84090809010e041804901aa010c0778eb8808703541f68043008a01e4730800b01a6060444c84090ef1034e021804500f239840058b530cc2034a077c661017e03da06ace67008a010c49384ab026101e6077803c808b01e40228e6080f3010c3309194808b0124022800b0ade004a022c02100f2002c0098177000e42743e080d51ae6020c6bb8661008a034c0c040d5810635dc33080bf13160ecc1b940798042002c00980bf000e16ec0248d71031e03546b94043808639840058013009202fc3938e6f1cca39ac18d8e5a808700f41ab8277017e198435e849f02be39bc02480430042084a021c021007a0d5c05f86610d7a127c13b804902be39bc04180fd07de1f6403c816307923b1c1cd8a3508123af402187cc80f3008401e8357017e198435e849f04ee01240af8e6f010603f41f787d9228a42840b18ec700f2010c1d241638f26223a0afca230079051e0058e610cb2020c0248727000216dc0a384b312b20e7423683eb0b4e22d40f981ef03e9051e0058e61105a22b20a0c137007904060db8a2a8107020c0248e6481070b8c0d18e66804318040108147034e020c0cd8ff30e9a0502041c083022a07ec3a6898d034e00843e8816302be04020b1c98d02c607720d3c1ef0105066e010800701a105e611181de820300142ff8e54810707f45478057010605e40cd8115151e062c1bf898d0042006402ec1f9129e103c55f805c810707f40138a8f03fa066c08a818b06ee05e48c6802101060ff408080051c0504060fe819b151e04540c5882d10ea06cc0b989ad071205e40808df71c1238041358e0a8107066c08a81a7002a0dec0cd8115151e07f40c5882d02f20dfc0d180210032020c2298415052e167c2c38891143206641f541a7833607f45478187022905e60cd8115151e07f40c583770042006411180110e9a2b1c08381790bd1066e2898021000e002c0fe803b0a7505c62db802c828f001c0104141800a38e2080c005004102ae0ef81e102020d640d88170804302ac0108146811b1d3408a4021811a1d34010408d811a06a46bf81410352023405582d2811b0234055802d0292066c0b7c1b5115a05cc03582d5044626620a4c98d03f6077c0f0892f02920cd40d9816f0526070a0a4c1fb0ace21c2046c08d035202ac01081ad05a6066c0da800d0f2e22b40a4806b034e061418b41ad826e0082046c1a901562cac1c983030042023451582d28353002c01041a1863a12e209cc1390a3a1de2010c115034202ac2ff85f9002604140108f4c8343) (ReplayFast.packedGroup 6 0x92020c02508f200040b8403f80b2000401f846700620134020811c809b000401f8467008202540128031124e127c026805920563fec829802f04be416a026c025002e03ec435803f0002119c0208031014100fe01f80311e3d010600b8025012a002c0188001007e40c4233804c807f009423c80170062010401f802d026e016482b8ab1098e1e2c40081c9093e04f201fc041007e009400b8031009b03ec8154041807e009423c804d043a04dc0168040809b00fc0188053009a01d2020c0411e1901360298031007e40cc0488053009902460bf8f0c80b3005c07d802480a7009423c8090809b00fc020c0250e561e9a01fc00b002600c4026402580620094020803f0092002c0c685e710d60094005803f00920634012802f001600fc05e8181008201240188f1900b21aaa020c0250406005a01dc001033900960538001006200fc0208053004a16dc01d86690132005c07f8085155d00ee0538001006200942db8099015202cc7a48031004a005c155803a816700fc02080530132029c0548031004a005c15580ff007602147a7403b807609dc0e840a9807e010402980a90131029e04c803f0082014c33880a71e2e02a600b82f106a5029e0d182e31e1902660188f09012b00c40128157006202343504053809200c478c80bd0092005c7858ee91df604dc79682c104023cc413b803a807f02540298f0f00623c7400b82a703fe00fc01885710181025601880c100a63c3c0058646807f00fc0188f1d0132025400b81591e860a9c1e0409980a63c3a04ac05300163c3a029c017012a132c0168157012a361c00081370b6e3cf479f8053114502567948091805a00c406088cd036600d203ac0631fdd01ae09082c91c7901a6416818a807705d40b982410366056a00bc0171dae0b8c01d404d94b207fa01dc03b00163b443a681570d4d011e0fb81348077004c0188017000e3b5403a8d78803b007401880850181005e00b84790d3e011c00b81ef1dba013405e8ecd00d23e0c01d80d080d321fc2b2404d83de011c00b8479010a000476e8031004a16dc0dd8953009a3e347d28a071f421bd4178864303ba02640d7404d802e011c04281ef0062009400085b703861e943528edd009a1ba40348f8f1f16052c36a869d0c8619545f54069808e3b8400b81ef0386049c23c8edd0daa18fc17886f50361005e0f78edd0062030400b886b005a024401a806900d61a9a048c017005a00042db8095070e06cc3e8817303ca024415b81970812088c5328e76812b005c016803586f607dc43b4017802e002c7684017806a025400b804101aa00c442981da812b3b440188a5903de06a4895801321b207d476a8e5b1af216cc04a404782f6068c02080470002061c0bd8ed081130adc7bf812f1ef9011e0168f62808300c4031403b82f6021405e886b1d9a06a43c7804104fe00ec5298fa280830024711403b89d6041201aced30063022401d8031006a1cac76b4031807600c4044824d008206b439b4041806201040538047005e00ec041889b000e02240548f971b2a02be38c89de815306b404440a780763b6c044804702ca02fc054821d00c2032405340a9808e01040d28089007602a424f839d079202bc01a872b01c502be054849f073a0f240238041034a21ac09d80c68153011c0208089005e00ec057886b0152029a057c089008e0104017803b017600d40e7872b01663e72054c1cf0a1e002471240a780761a4a018c089008e0104017803b0176029c43580310106226c054849f13be0532054c03b0082029c05f80470002119c10e80d30f16001c1ce89110792366429f8d9a814f029c01ac04702ca02ec01a40a7814e1cac04440a780763b5a044c0bf00763b62023c0130016010601d80cd1da100ee023800b0026010401d80bf10d60312023c03b019a02ba020c0cd0076010400580ae80830334020803b015d010601d80bf00823ccc05f803b05c63ca2020c0bf0076004c26980da807700ec0668041008e3c32020c0cd00760104043c0a90025011e1f6804101761cac01a40418112196c06681370082011c2df404194ee43dc8af8311010e04ca01dc0d1005e00ec07080a70002037439580fb210a119c83a403b81c2002c01d886b008103860c480a7801602ec01a80bb001602fc10e803b014e00c40b040a7898e03b2044c0cd0112029c07080d51e15038606684d31e21029e07080a701ae1cac0c48f3a81931cac06440e1801621ac04480e11c22002478040e190d6002c000846701f601b2044c0a701d2038407d80cd03861cac1dd8f0d00aa131c34e8615093e3c5c0448f0a81d3033478a80e181a203760d281f8819b02fc000802d131a285c066899b00de0c0c15a8221030a1cfc13740a7814e02ec77940a781ba02ec07d8ee9017e093405380fd055e1e7c3d381030059037605d80011dde119c06a8ee8812b04243a5809514f22442057c0bf1e1d029e26381e6813f07ec0bc814081230ee412e408f931a04040f480370f2902060db85c3020226340c588fd03d217c2013c027031606cc0b9827710ea1d340b780678d420804353402786f607bc4c681e9004e00de2e181b70be2066447e85ac804f1d3443a816f03de0adc204837b03ca00a40138389023201a401b859f07d60e7424f8067105a16b4175816b01221df43534067804e))) (q (ReplayFast.packedGroup 6 0x3cec1348f26801b000402d80028003000c004800b0026001c0068001008e39aa000c049000e0004008877901be10240de8056802301240038001010a000c0058d8d0496070c0e290cb1af2361416280ef1b0100360038049001a24d443581911b0900360428003005e0144024800d00223cac796877901be154c20481251e4d0046017800d042a10e40088f4500be3b6a008c215010a1de406f840903223ce479b85d502ce051a006c0491e62026c77040098006002c009802f0b920024024800d007200140088f311ce210e410a80d9009e3d32008c00d0012000c00580130072000c0d281ff1512010c73182a71cb5003600480030016004c00381a50b92025c08d808500c236346c586d514fa28dc38940098006002c0098007034a00241d0805500820074544811a8013000c0058013000e002449a811b09ca220426d807d1af10026001800b002600bc01c80091cca39c47348e5b1102131404180651ccd0026001800b0026069401780091e863cc40df8ee08013000c00581cb00250016001800b012e004c01c80090f36384410a81a5028d000e00f8021000600343a680050366285c01b4005800a009400f40058042007c001800d0e9a0bac01381d9002200c400240118366285c0b9827703521e3c12a86a0800b006c00f8003004200343a68137002a00440c58005047d009e013801f004226340ba87d1065e01bc181829a804f007c001800d003600844c6882d004e00ac037830900ba0214014402b852a0082014c003003e003400a823f011603ec3534027803e008441680248037006c00f4005804e00143278e0d019e380a013c1bb0f82009c10b8d6503ae3612013cd511ab2358c0568d4a8043007c01e804d02aa00b200fc021003e3c3a010c02101f63b42010cf0b0006003c01089950c3d008601f8f0a803f007c0248f0a803f007c0428f14803f0044786801f004e00840c080cf008a3c5a010c6610cca0c3c16580210542004478684310672044428188f4804f01240d3801f803e197478b874d0cc2004478684310cca039c09b81e5004e255420684cb1c35009e81986b51efd007e00880531e190046008801f004e068c78b802900c600ac1fc83731656140c175808500720162015c011003e009c024802b034d016602c8e608057018c013807f03ca004400f81a31e2e00a404282b700563c52031c0670e9a019c01380130462018a033c011003e0b4202ccf15010627f43aa8f7f101e3efa013c011004d000600080c280af00040514055800242c2029c00101ed013600080a4808f000407c4045800227da020c0010dcd00ee000898a8073000485340358002042a014c011016e009e787801f822a027c08a808f003e0454046816f131a009c014801b034607a4058815100f21bac73780d3100200d401c8eb51bfa1c0475c86d5036a225c0dc4039807235d40028dfe8073034c3c581c30f4a01146b48e870c860f340a785d6806b3acc76380451d0500a60148114804f0454046816f0115006e000813e8023006c23c802d011a05bc43a8011004e00d40d9803782e609dc0334011800211e40168011029204fc00f82b7081226340f4837b006e07940d68144802311e4016801f10ea004441a8057004e06b4732401188f200b40c581b3010202340b7898d10ea16f41638027013e004405581a903ca1e3c15b81730306102413b8195016a29d40f1401186ee004411181070bd210fc05c401f800245ea00dc087007e00e400f801b205603ec01d401b800227dc78b801b03de3c541bd81e5056e00ae20485d51e25007e000837b03e207dc0f782b7005601040e3811f00de043c458898b136a007c06581ea808300e4784401b800200e400d8f08807f00043a6807105a100e623c803903de00fc1568a2f15aa024c0d0403f807e3c2a01cc039026e0004090803f00720dec3a681e5008201c403580eb000a29946e3404186f6079481b8a65207100fe000803900fa00fc8538209007500fe13d8038807707bc0444039802609340314031808e04a2012c5ad022900860008ab8803f0004136401d800201c2001c0010005005e4458235040d000600e8001003e009401f8017098e0aac0ea8f15039a00c402681d103921a6c175865704ee127c34481e101ca0e7a00ec053003900060128479000200840164001803e00047884021803a171401d81b302da043c2d6401d80b200740008f2a803b007c02c8025007e11e400b81d5008200740168f150cae008200ec03f004a005c0ea80590072007409b907c803b00e4020801f00b200740349038809b005c01284c7007e072424f81c0807300fc00b82ab03a209dc01c404180b23cc4012803f01e6005a01cc17502e6079404e4031807e07f400b401f803e00fc00b82a702bd007e018802508f2002c0bb8059000206ac06881a500ee3caa000c00108ce00e40208f0b004a005c01c8041003e0a1c786401f809a00e4020801e809b009400b80fb02ba00042338039008200c40318ff0803f0b44012801f002d00e601c800108ce002c02a804d1df501560128017098a058a026c04d093e249c00b800108ce00fc15381f51b0501360128055002d00e600583c9073a127c026800108ce00e44ed806c80730e7424f804d0002119c7938025073a127c026839b0812000423380d700723cc2026c0170226) (q (ReplayFast.packedGroup 4 0x1e1c5398e64801f000c0058013005e003400080091e923c7c0798eda8003003400480030016004c01780011e9206ec0e180fd229e442484b80071b12003c7778b23041e241c76d400f8a1e216c4ee80171e560bac216800f064e16f401d40018006002c009800d0002001c00880190386442400d8609003a3b340968ee8803b00cc0c489968037007400d8d65033e35e200ece5d033e3b3200dc1c3221202ba00cc003005e03f484b80071b1e3b8415790d9007239c200ace710c123cc2008c0030016004c01780fd212e008c57b8b23061e083c4838ee10472083c001800d01fa425c0e183bb221206ec8a7800102ee222c483842d0806101c0918503006a1adc1b282270c123b544cb8edf00f6199c23e400d8002000c0058013005e3d0c0048f3d0376001c4a98d87001a39a410a826911160b6c794400580020024001800b002600bc0088f3d1e860014794843101e23b62008c015000600240058013002222040038f2b114e360a00ac0030016004c00480110a1606ec3e083fb0742015449c8e6a8023000c0178f490286257c798400d80721392002c007022e361a000c001000601240058013005e0014006801900721de420480110006002c0bb815100e602dc09c852106e6012a008c02f03761f044a9801110f206f4733401185e6) (ReplayFast.packedGroup 2 0x60014000800b002600bc79d81bb12a6002479a80071b0a000c08b8f27007209a4733400180020034001800b0026003c001802f000e000c07e909703860eec0dd89530352004479287dd103e0052008c00300220a946c04011800600e400882a91cc60854134888b05b63c62008c2bb21b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39620 : (runProg 6 (evenMask 217) (s39620,get4 s39620 0) p39620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h55 h57 h59 h69 h74 h75 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u59 Z2999 59)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39620 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z3810,Z7516,(R u65 Z25 65)⟩,⟨(R u85 Z1131 85),Z5231,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5960,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R (R Z6901 u10 10) u74 74) u75 75),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z336,Z4854,Z7798,Z336⟩,⟨(R Z1328 u10 10),Z5379,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6200 u10 10) u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2993 u114 114),Z7075,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z654,Z4967,Z654,Z654⟩,⟨Z1502,Z5586,Z1502,Z1502⟩,⟨(R u112 Z2287 112),Z6508,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,(R (R Z7209 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5064,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5751,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R (R Z6753 u10 10) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3530,(R Z7329 u75 75),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3854,Z7551,(R u2 Z156 2)⟩,⟨(R u85 Z1185 85),Z5263,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u98 Z1962 98),Z6012,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6925 u75 75),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z375,Z4904,Z375,Z375⟩,⟨(R Z1359 u74 74),Z5416,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2139,(R Z6252 u75 75),Z2139,Z2139⟩,⟨Z3078,Z7104,Z3078,Z3078⟩⟩,⟨⟨Z695,Z4988,Z695,Z695⟩,⟨(R u32 Z1523 32),Z5658,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,Z6598,Z2332,Z2332⟩,⟨Z3333,(R (R Z7243 u10 10) u74 74),Z3333,Z3333⟩⟩,⟨⟨Z989,Z5110,Z989,Z989⟩,⟨Z1765,Z5810,Z1765,Z1765⟩,⟨(R u112 Z2474 112),Z6780,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3616,(R Z7385 u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3873,Z7607,(R Z193 u66 66)⟩,⟨(R u96 Z1238 96),Z5298,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2010,Z6084,Z2010,Z2010⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6983,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4926,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R (R Z1412 u75 75) u123 123),Z5519,(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,⟨Z2202,Z6316,Z2202,Z2202⟩,⟨Z3138,Z7149,Z3138,Z3138⟩⟩,⟨⟨Z747,Z5009,Z747,Z747⟩,⟨(R u96 Z1561 96),Z5695,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6672,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3428,(R (R Z7275 u10 10) u74 74),Z3428,Z3428⟩⟩,⟨⟨Z1025,Z5152,Z1025,Z1025⟩,⟨(R Z1813 u97 97),Z5836,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2604 113),Z6807,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3665,Z7420,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4772,Z7707,(R (R Z296 u66 66) u69 69)⟩,⟨Z1287,Z5349,Z1287,Z1287⟩,⟨(R u48 Z2048 48),Z6152,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2939 113),(R (R Z7040 u10 10) u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4942,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1452 96),Z5562,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z6406,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3182,(R (R (R Z7187 u10 10) u74 74) u75 75),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5034,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5724,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6728,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3460,(R Z7306 u75 75),Z3460,Z3460⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5192,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1856 98),Z5863,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2662,Z6857,Z2662,Z2662⟩,⟨Z3735,Z7473,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3821,Z7531,(R u2 (R u1 Z41 1) 2)⟩,⟨Z1140,Z5242,Z1140,Z1140⟩,⟨Z1924,(R Z5968 u75 75),Z1924,Z1924⟩,⟨Z2749,(R (R Z6906 u10 10) u74 74),Z2749,Z2749⟩⟩,⟨⟨Z346,Z4877,Z7818,Z346⟩,⟨Z1335,Z5391,Z1335,Z1335⟩,⟨Z2113,(R (R Z6208 u10 10) u74 74),Z2113,Z2113⟩,⟨(R Z2998 u114 114),Z7082,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z663,Z4971,Z663,Z663⟩,⟨(R u85 Z1506 85),Z5603,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2306,Z6516,Z2306,Z2306⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7216 u10 10) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z969,Z5068,Z969,Z969⟩,⟨(R u96 Z1653 96),Z5765,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R (R Z6758 u10 10) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3555,(R Z7346 u75 75),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z161,Z3859,Z7560,Z161⟩,⟨(R u32 Z1203 32),Z5267,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u98 Z1969 98),Z6028,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u55 Z2789 55),Z6935,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z380,Z4909,Z380,Z380⟩,⟨(R u59 Z1375 59),Z5472,(R u59 Z1375 59),(R u59 Z1375 59)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z6266 u75 75),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R Z3103 u123 123),Z7121,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z721,Z4993,Z721,Z721⟩,⟨(R u32 Z1533 32),Z5669,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,Z6612,Z2336,Z2336⟩,⟨Z3341,(R (R Z7258 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z999,Z5132,Z999,Z999⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5816,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6787,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3620,Z7400,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3877,Z7613,(R u2 Z260 2)⟩,⟨(R u96 Z1245 96),Z5305,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,(R (R Z6102 u10 10) u74 74),Z2021,Z2021⟩,⟨Z2856,Z6989,Z2856,Z2856⟩⟩,⟨⟨Z531,Z4930,Z531,Z531⟩,⟨(R u32 Z1420 32),Z5526,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u59 Z2208 59),Z6332,(R u59 Z2208 59),(R u59 Z2208 59)⟩,⟨(R Z3152 u117 117),Z7162,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z771 u75 75),Z5014,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1576 32),Z5699,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z6708,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3436,(R (R Z7282 u10 10) u74 74),Z3436,Z3436⟩⟩,⟨⟨Z1031,Z5167,Z1031,Z1031⟩,⟨Z1818,Z5849,Z1818,Z1818⟩,⟨Z2628,Z6815,Z2628,Z2628⟩,⟨Z3672,Z7438,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z300,Z4776,Z7717,Z300⟩,⟨Z1296,Z5358,Z1296,Z1296⟩,⟨(R u112 Z2064 112),(R (R (R Z6170 u10 10) u74 74) u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,(R (R Z7046 u10 10) u74 74),Z2959,Z2959⟩⟩,⟨⟨Z618,Z4946,Z618,Z618⟩,⟨Z1463,Z5569,Z1463,Z1463⟩,⟨(R u48 Z2259 48),Z6420,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3205,(R (R Z7193 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨(R u2 Z897 2),Z5046,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u96 Z1608 96),Z5733,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨Z3498,(R Z7312 u75 75),Z3498,Z3498⟩⟩,⟨⟨(R Z1116 u21 21),Z5196,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u98 Z1860 98),Z5868,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2672,Z6864,Z2672,Z2672⟩,⟨Z3761,Z7480,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3828,Z7539,(R u65 Z126 65)⟩,⟨(R u55 Z1155 55),Z5253,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u98 Z1951 98),Z5986,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2756 u50 50),(R (R Z6911 u10 10) u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z350 u69 69),Z4888,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1342,Z5404,Z1342,Z1342⟩,⟨Z2122,(R (R Z6224 u10 10) u74 74),Z2122,Z2122⟩,⟨(R u59 Z3018 59),Z7088,(R u59 Z3018 59),(R u59 Z3018 59)⟩⟩,⟨⟨(R Z669 u69 69),Z4976,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1510 85),Z5629,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2315,Z6572,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7221 u10 10) u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z979,Z5072,Z979,Z979⟩,⟨(R u96 Z1657 96),Z5782,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R Z6764 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3564,(R Z7362 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z177,Z3863,Z7582,Z177⟩,⟨(R u32 Z1216 32),Z5280,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u55 Z1989 55),(R (R Z6036 u10 10) u74 74),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2796 55),Z6950,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z400,Z4915,Z400,Z400⟩,⟨Z1381,Z5493,Z1381,Z1381⟩,⟨Z2168,(R Z6274 u75 75),Z2168,Z2168⟩,⟨Z3109,Z7137,Z3109,Z3109⟩⟩,⟨⟨Z736,Z4997,Z736,Z736⟩,⟨(R u96 Z1547 96),Z5681,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,Z6634,Z2341,Z2341⟩,⟨Z3392,(R (R Z7264 u10 10) u74 74),Z3392,Z3392⟩⟩,⟨⟨Z1016,Z5138,Z1016,Z1016⟩,⟨Z1799,Z5826,Z1799,Z1799⟩,⟨(R u112 Z2482 112),Z6793,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3647,Z7405,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4743,Z7631,(R u2 Z265 2)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5310,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2027 u119 119),Z6116,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2890 u119 119),Z7010,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4934,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5537,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2236 u123 123),Z6369,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3157 u117 117),(R (R (R Z7175 u10 10) u74 74) u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z775 u75 75),Z5018,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1580 32),Z5703,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),Z6716,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3445,(R Z7293 u75 75),Z3445,Z3445⟩⟩,⟨⟨Z1038,Z5178,Z1038,Z1038⟩,⟨(R Z1844 u34 34),Z5854,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2648,Z6832,Z2648,Z2648⟩,⟨Z3701,Z7453,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z320,Z4783,Z7771,Z320⟩,⟨(R Z1304 u81 81),Z5363,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u112 Z2071 112),(R (R Z6178 u10 10) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7052 u10 10) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z634,Z4950,Z634,Z634⟩,⟨Z1485,Z5574,Z1485,Z1485⟩,⟨(R u112 Z2273 112),Z6430,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3210,(R (R Z7197 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5056,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1638 32),Z5742,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2405 48),Z6739,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,(R Z7317 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R u85 Z1122 85),Z5203,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1879,Z5872,Z1879,Z1879⟩,⟨(R Z2676 u114 114),Z6871,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3765,Z7492,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3832,Z7545,Z141⟩,⟨(R Z1169 u21 21),Z5259,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u98 Z1957 98),Z6000,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2775,(R Z6917 u75 75),Z2775,Z2775⟩⟩,⟨⟨Z359,Z4900,Z359,Z359⟩,⟨Z1355,Z5411,Z1355,Z1355⟩,⟨(R Z2133 u97 97),(R Z6240 u75 75),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u59 (R (R Z3025 u51 51) u57 57) 59),Z7094,(R u59 (R (R Z3025 u51 51) u57 57) 59),(R u59 (R (R Z3025 u51 51) u57 57) 59)⟩⟩,⟨⟨Z680,Z4981,Z680,Z680⟩,⟨Z1519,Z5649,Z1519,Z1519⟩,⟨Z2327,Z6580,Z2327,Z2327⟩,⟨Z3324,(R (R Z7239 u10 10) u74 74),Z3324,Z3324⟩⟩,⟨⟨(R Z984 u81 81),Z5091,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5788,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2468 48),(R Z6773 u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3591,(R Z7372 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3868,Z7600,(R Z188 u66 66)⟩,⟨(R u96 Z1229 96),Z5289,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u55 Z1996 55),Z6068,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2807 55),Z6963,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z405,Z4922,Z405,Z405⟩,⟨(R Z1408 u123 123),Z5507,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R Z2185 u74 74),(R Z6292 u75 75),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3127 u57 57),Z7144,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z740,Z5002,Z740,Z740⟩,⟨(R u96 Z1557 96),Z5689,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,Z6652,Z2345,Z2345⟩,⟨Z3397,(R (R Z7269 u10 10) u74 74),Z3397,Z3397⟩⟩,⟨⟨Z1021,Z5144,Z1021,Z1021⟩,⟨Z1809,Z5832,Z1809,Z1809⟩,⟨(R u112 Z2487 112),Z6799,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3656,Z7412,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z289,Z4757,Z7702,Z289⟩,⟨Z1281,Z5336,Z1281,Z1281⟩,⟨(R u48 Z2039 48),Z6136,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),Z7030,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z590,Z4938,Z590,Z590⟩,⟨(R u96 Z1445 96),Z5550,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2240 u75 75) u123 123),Z6384,(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3176,(R (R (R Z7181 u10 10) u74 74) u75 75),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5029,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5707,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z6723,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3452,(R Z7299 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R u85 Z1070 85),Z5185,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z1848 98),Z5859,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6848,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3708,Z7460,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z332,Z4822,Z7779,Z332⟩,⟨Z1309,Z5372,Z1309,Z1309⟩,⟨Z2083,(R (R Z6184 u10 10) u74 74),Z2083,Z2083⟩,⟨Z2984,Z7068,Z2984,Z2984⟩⟩,⟨⟨Z647,Z4958,Z647,Z647⟩,⟨(R u85 Z1497 85),Z5582,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2280 112),Z6448,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3258 u119 119) u123 123),(R (R Z7204 u10 10) u74 74),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z941,Z5060,Z941,Z941⟩,⟨(R u96 Z1645 96),Z5746,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z6748 u10 10) u74 74) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3512,(R Z7324 u75 75),Z3512,Z3512⟩⟩,⟨⟨(R u85 Z1127 85),Z5224,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5943,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u55 (R u49 Z2682 49) 55),Z6887,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3773,Z7500,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3813,Z7517,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1134,Z5234,Z1134,Z1134⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z5962 u10 10) u74 74),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2698 49),(R (R Z6902 u10 10) u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z343,Z4863,Z7802,Z343⟩,⟨Z1329,Z5380,Z1329,Z1329⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6202 u10 10) u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2994 u114 114),Z7076,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z656,Z4968,Z656,Z656⟩,⟨(R u85 Z1503 85),Z5592,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2295,Z6510,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7210 u10 10) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5065,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5752,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R (R Z6755 u10 10) u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3531,(R Z7331 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3855,Z7552,(R u2 Z157 2)⟩,⟨(R u85 Z1186 85),Z5264,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u98 Z1963 98),Z6018,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6929 u75 75),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z377,Z4905,Z377,Z377⟩,⟨Z1360,Z5417,Z1360,Z1360⟩,⟨Z2142,(R Z6258 u75 75),Z2142,Z2142⟩,⟨Z3092,Z7106,Z3092,Z3092⟩⟩,⟨⟨(R Z697 u10 10),Z4990,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1530 32),Z5661,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z6600,Z2333,Z2333⟩,⟨Z3335,(R (R Z7245 u10 10) u74 74),Z3335,Z3335⟩⟩,⟨⟨Z992,Z5116,Z992,Z992⟩,⟨(R (R Z1786 u33 33) u51 51),Z5813,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6782,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3617,(R Z7391 u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z247,Z3874,Z7609,Z247⟩,⟨(R u96 Z1241 96),Z5302,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,Z6092,Z2014,Z2014⟩,⟨(R u55 Z2841 55),Z6984,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z518,Z4927,Z518,Z518⟩,⟨Z1413,Z5520,Z1413,Z1413⟩,⟨(R u59 Z2203 59),Z6320,(R u59 Z2203 59),(R u59 Z2203 59)⟩,⟨Z3141,Z7151,Z3141,Z3141⟩⟩,⟨⟨Z748,Z5010,Z748,Z748⟩,⟨Z1572,Z5696,Z1572,Z1572⟩,⟨(R u48 Z2350 48),Z6680,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3430,(R (R Z7277 u10 10) u74 74),Z3430,Z3430⟩⟩,⟨⟨Z1027,Z5156,Z1027,Z1027⟩,⟨(R Z1814 u97 97),Z5837,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2605 113),Z6810,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3666,Z7422,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4773,Z7709,(R Z297 u69 69)⟩,⟨Z1290,Z5353,Z1290,Z1290⟩,⟨(R u48 Z2050 48),Z6160,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2942 u123 123),(R (R Z7042 u10 10) u74 74),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4943,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1456 96),Z5563,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),Z6408,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3184,(R (R Z7188 u10 10) u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5035,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5726,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z6730,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3462,(R Z7307 u75 75),Z3462,Z3462⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5193,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1857 98),Z5864,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2663,Z6858,Z2663,Z2663⟩,⟨Z3756,Z7474,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3823,Z7532,(R u65 Z115 65)⟩,⟨Z1141,Z5247,Z1141,Z1141⟩,⟨Z1934,Z5970,Z1934,Z1934⟩,⟨Z2750,(R (R Z6908 u10 10) u74 74),Z2750,Z2750⟩⟩,⟨⟨(R Z347 u69 69),Z4878,Z7822,(R Z347 u69 69)⟩,⟨Z1337,Z5393,Z1337,Z1337⟩,⟨Z2115,(R (R Z6212 u10 10) u74 74),Z2115,Z2115⟩,⟨(R u59 Z3005 59),Z7084,(R u59 Z3005 59),(R u59 Z3005 59)⟩⟩,⟨⟨(R Z665 u69 69),Z4972,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1507 85),Z5614,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2312,Z6524,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7218 u10 10) u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z970,Z5069,Z970,Z970⟩,⟨(R u96 Z1654 96),Z5775,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R (R Z6759 u10 10) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3559,(R Z7347 u75 75),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z173,Z3860,Z7579,Z173⟩,⟨(R u32 Z1209 32),Z5272,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1974,Z6032,Z1974,Z1974⟩,⟨(R u55 Z2790 55),Z6939,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z383,Z4910,Z383,Z383⟩,⟨(R u59 Z1376 59),Z5480,(R u59 Z1376 59),(R u59 Z1376 59)⟩,⟨(R u98 Z2164 98),(R Z6268 u75 75),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3104,Z7122,Z3104,Z3104⟩⟩,⟨⟨(R Z723 u74 74),Z4994,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1534 32),Z5671,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,Z6620,Z2338,Z2338⟩,⟨Z3384,(R (R Z7259 u10 10) u74 74),Z3384,Z3384⟩⟩,⟨⟨Z1005,Z5133,Z1005,Z1005⟩,⟨Z1796,Z5823,Z1796,Z1796⟩,⟨(R u112 Z2479 112),Z6788,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3642,Z7402,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z261,Z3878,Z7615,Z261⟩,⟨(R u96 Z1247 96),Z5306,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2024 u119 119),(R (R Z6104 u10 10) u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2866,Z6991,Z2866,Z2866⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4931,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5529,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u59 Z2209 59),Z6340,(R u59 Z2209 59),(R u59 Z2209 59)⟩,⟨(R Z3153 u117 117),Z7166,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z772 u75 75),Z5015,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1577 32),Z5700,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),Z6713,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,(R (R Z7284 u10 10) u74 74),Z3437,Z3437⟩⟩,⟨⟨Z1035,Z5171,Z1035,Z1035⟩,⟨Z1824,Z5851,Z1824,Z1824⟩,⟨Z2645,Z6817,Z2645,Z2645⟩,⟨Z3675,Z7439,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z308,Z4778,Z7722,Z308⟩,⟨Z1299,Z5359,Z1299,Z1299⟩,⟨(R u112 Z2065 112),(R (R (R Z6172 u10 10) u74 74) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,(R (R Z7047 u10 10) u74 74),Z2962,Z2962⟩⟩,⟨⟨Z621,Z4947,Z621,Z621⟩,⟨Z1466,Z5571,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6424,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3206,(R (R Z7194 u10 10) u74 74),Z3206,Z3206⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5051,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1632 32),Z5738,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),Z6734,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3500,(R Z7313 u75 75),Z3500,Z3500⟩⟩,⟨⟨(R Z1119 u21 21),Z5197,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1869,Z5869,Z1869,Z1869⟩,⟨Z2673,Z6866,Z2673,Z2673⟩,⟨Z3762,Z7482,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3829,Z7540,(R u65 Z127 65)⟩,⟨(R u55 Z1166 55),Z5255,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z1953,Z5994,Z1953,Z1953⟩,⟨(R Z2757 u50 50),(R (R Z6912 u10 10) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z352 u69 69),Z4890,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1348,Z5405,Z1348,Z1348⟩,⟨Z2128,(R (R Z6230 u10 10) u74 74),Z2128,Z2128⟩,⟨(R u59 (R (R Z3020 u51 51) u57 57) 59),Z7089,(R u59 (R (R Z3020 u51 51) u57 57) 59),(R u59 (R (R Z3020 u51 51) u57 57) 59)⟩⟩,⟨⟨(R Z670 u69 69),Z4977,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1511,Z5642,Z1511,Z1511⟩,⟨Z2318,Z6574,Z2318,Z2318⟩,⟨Z3318,(R (R Z7222 u10 10) u74 74),Z3318,Z3318⟩⟩,⟨⟨Z980,Z5077,Z980,Z980⟩,⟨(R u96 Z1658 96),Z5784,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2463 48),(R Z6765 u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3566,(R Z7364 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z185,Z3864,Z7583,Z185⟩,⟨(R u32 Z1218 32),Z5286,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1990,Z6044,Z1990,Z1990⟩,⟨(R u55 Z2797 55),Z6952,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z401,Z4916,Z401,Z401⟩,⟨Z1388,Z5498,Z1388,Z1388⟩,⟨(R u98 Z2170 98),(R Z6276 u75 75),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3115,Z7139,Z3115,Z3115⟩⟩,⟨⟨Z737,Z4999,Z737,Z737⟩,⟨(R u96 Z1548 96),Z5683,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,Z6636,Z2342,Z2342⟩,⟨Z3393,(R (R Z7265 u10 10) u74 74),Z3393,Z3393⟩⟩,⟨⟨Z1017,Z5139,Z1017,Z1017⟩,⟨Z1800,Z5827,Z1800,Z1800⟩,⟨(R u112 Z2483 112),Z6795,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3649,Z7406,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z267,Z4745,Z7697,Z267⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5312,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2028 u119 119),Z6120,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2891 u119 119),Z7013,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z565,Z4935,Z565,Z565⟩,⟨(R u32 Z1432 32),Z5541,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2237 u75 75),Z6371,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3158,(R (R (R Z7177 u10 10) u74 74) u75 75),Z3158,Z3158⟩⟩,⟨⟨Z777,Z5019,Z777,Z777⟩,⟨(R u32 Z1581 32),Z5704,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),Z6718,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3446,(R Z7294 u75 75),Z3446,Z3446⟩⟩,⟨⟨Z1039,Z5182,Z1039,Z1039⟩,⟨(R u98 Z1845 98),Z5855,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6833,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3703,Z7454,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4793,Z7773,(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1305 u81 81),Z5368,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2073 112),(R (R Z6179 u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2975,(R Z7053 u75 75),Z2975,Z2975⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4951,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1489,Z5576,Z1489,Z1489⟩,⟨(R u112 Z2274 112),Z6432,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R (R Z7199 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5057,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z5743,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z6740,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3506,(R Z7319 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R u85 Z1124 85),Z5211,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1892 u33 33),Z5879,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2677 u114 114),Z6873,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3767,Z7493,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3842,Z7546,(R u2 Z152 2)⟩,⟨(R u85 Z1175 85),Z5260,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1958,Z6002,Z1958,Z1958⟩,⟨Z2776,(R Z6919 u75 75),Z2776,Z2776⟩⟩,⟨⟨Z360,Z4901,Z360,Z360⟩,⟨(R Z1356 u74 74),Z5413,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2134 u97 97),(R Z6242 u75 75),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3052,Z7096,Z3052,Z3052⟩⟩,⟨⟨(R Z692 u10 10),Z4983,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1520 32),Z5651,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,Z6582,Z2328,Z2328⟩,⟨Z3326,(R (R Z7240 u10 10) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R Z985 u81 81),Z5097,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5795,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2471 48),(R Z6774 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3595,(R Z7374 u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3869,Z7602,(R Z189 u66 66)⟩,⟨(R u96 Z1232 96),Z5291,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u55 Z1997 55),Z6072,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z6965,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R u65 Z449 65),Z4923,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1409 u75 75) u123 123),Z5508,(R (R Z1409 u75 75) u123 123),(R (R Z1409 u75 75) u123 123)⟩,⟨Z2189,Z6296,Z2189,Z2189⟩,⟨(R Z3130 u57 57),Z7145,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z741,Z5004,Z741,Z741⟩,⟨(R u96 Z1558 96),Z5692,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2346,Z6656,Z2346,Z2346⟩,⟨Z3399,(R (R Z7271 u10 10) u74 74),Z3399,Z3399⟩⟩,⟨⟨Z1022,Z5145,Z1022,Z1022⟩,⟨Z1810,Z5833,Z1810,Z1810⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6801,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3658,Z7415,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z293,Z4763,Z7704,Z293⟩,⟨Z1283,Z5337,Z1283,Z1283⟩,⟨(R u48 Z2044 48),Z6140,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2928 113),(R (R (R Z7037 u10 10) u74 74) u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z591 u10 10),Z4939,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1446 96),Z5558,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2241 u75 75) u123 123),Z6392,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨Z3179,(R (R (R Z7182 u10 10) u74 74) u75 75),Z3179,Z3179⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5030,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5712,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z6724,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3454,(R Z7300 u75 75),Z3454,Z3454⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5186,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1852,Z5860,Z1852,Z1852⟩,⟨Z2659,Z6849,Z2659,Z2659⟩,⟨Z3710,Z7467,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z333,Z4843,Z7781,Z333⟩,⟨Z1311,Z5374,Z1311,Z1311⟩,⟨Z2084,(R (R Z6190 u10 10) u74 74),Z2084,Z2084⟩,⟨Z2985,Z7071,Z2985,Z2985⟩⟩,⟨⟨Z648,Z4960,Z648,Z648⟩,⟨Z1499,Z5583,Z1499,Z1499⟩,⟨(R u112 Z2281 112),Z6498,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3259 u119 119) u123 123),(R (R Z7206 u10 10) u74 74),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5061,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1646 96),Z5747,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R (R Z6749 u10 10) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3514,(R Z7325 u75 75),Z3514,Z3514⟩⟩,⟨⟨(R u85 Z1128 85),Z5225,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5951,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2686 49),Z6888,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3774,Z7513,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3816,Z7519,(R u2 (R u1 Z36 1) 2)⟩,⟨Z1137,Z5235,Z1137,Z1137⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z5964 u10 10) u74 74),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2734,(R (R Z6903 u10 10) u74 74),Z2734,Z2734⟩⟩,⟨⟨Z344,Z4865,Z7807,Z344⟩,⟨(R Z1330 u10 10),Z5381,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2110,(R (R Z6204 u10 10) u74 74),Z2110,Z2110⟩,⟨(R Z2996 u114 114),Z7079,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z657,Z4969,Z657,Z657⟩,⟨Z1504,Z5595,Z1504,Z1504⟩,⟨Z2300,Z6512,Z2300,Z2300⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7212 u10 10) u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z967,Z5066,Z967,Z967⟩,⟨(R u96 Z1651 96),Z5760,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),(R (R Z6756 u10 10) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3533,(R Z7344 u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z158,Z3856,Z7554,Z158⟩,⟨(R u85 Z1188 85),Z5265,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u98 Z1967 98),Z6020,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z6931 u75 75),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z378,Z4907,Z378,Z378⟩,⟨Z1363,Z5453,Z1363,Z1363⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z6260 u75 75),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R Z3099 u123 123),Z7119,(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨Z705,Z4991,Z705,Z705⟩,⟨(R u32 Z1531 32),Z5662,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,Z6604,Z2334,Z2334⟩,⟨Z3337,(R (R Z7247 u10 10) u74 74),Z3337,Z3337⟩⟩,⟨⟨Z993,Z5122,Z993,Z993⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5814,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6784,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3618,(R Z7396 u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3875,Z7611,(R u2 Z258 2)⟩,⟨(R u96 Z1242 96),Z5303,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2016,Z6098,Z2016,Z2016⟩,⟨(R u55 Z2843 55),Z6985,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z519,Z4928,Z519,Z519⟩,⟨(R u32 Z1414 32),Z5524,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,Z6324,Z2204,Z2204⟩,⟨Z3147,Z7157,Z3147,Z3147⟩⟩,⟨⟨Z765,Z5011,Z765,Z765⟩,⟨(R u32 Z1573 32),Z5697,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),Z6686,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3433,(R (R Z7278 u10 10) u74 74),Z3433,Z3433⟩⟩,⟨⟨Z1029,Z5160,Z1029,Z1029⟩,⟨(R Z1815 u97 97),Z5842,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2617 113),Z6812,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3668,Z7435,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4774,Z7711,(R (R Z298 u66 66) u69 69)⟩,⟨Z1292,Z5355,Z1292,Z1292⟩,⟨(R u112 Z2058 112),Z6166,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,(R (R Z7044 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R Z616 u75 75),Z4944,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1457 96),Z5564,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),Z6414,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3189,(R (R Z7189 u10 10) u74 74),Z3189,Z3189⟩⟩,⟨⟨Z883,Z5036,Z883,Z883⟩,⟨(R u96 Z1606 96),Z5727,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),(R (R Z6731 u10 10) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,(R Z7309 u75 75),Z3465,Z3465⟩⟩,⟨⟨Z1095,Z5194,Z1095,Z1095⟩,⟨(R u98 Z1858 98),Z5865,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2664,Z6860,Z2664,Z2664⟩,⟨Z3759,Z7476,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3824,Z7533,(R u65 Z117 65)⟩,⟨Z1147,Z5250,Z1147,Z1147⟩,⟨Z1948,Z5978,Z1948,Z1948⟩,⟨Z2754,(R (R Z6909 u10 10) u74 74),Z2754,Z2754⟩⟩,⟨⟨(R Z348 u69 69),Z4880,Z7824,(R Z348 u69 69)⟩,⟨Z1338,Z5394,Z1338,Z1338⟩,⟨Z2116,(R (R Z6214 u10 10) u74 74),Z2116,Z2116⟩,⟨(R u59 Z3006 59),Z7086,(R u59 Z3006 59),(R u59 Z3006 59)⟩⟩,⟨⟨(R Z666 u69 69),Z4973,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1508,Z5624,Z1508,Z1508⟩,⟨Z2313,Z6532,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7219 u10 10) u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z971,Z5070,Z971,Z971⟩,⟨(R u96 Z1655 96),Z5776,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),(R (R Z6761 u10 10) u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3560,(R Z7350 u75 75),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z174,Z3861,Z7580,Z174⟩,⟨(R u32 Z1210 32),Z5274,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,(R (R Z6034 u10 10) u74 74),Z1977,Z1977⟩,⟨(R u55 Z2791 55),Z6940,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨Z385,Z4911,Z385,Z385⟩,⟨(R u59 Z1379 59),Z5482,(R u59 Z1379 59),(R u59 Z1379 59)⟩,⟨Z2165,(R Z6270 u75 75),Z2165,Z2165⟩,⟨Z3105,Z7123,Z3105,Z3105⟩⟩,⟨⟨Z724,Z4995,Z724,Z724⟩,⟨(R u32 Z1535 32),Z5674,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,Z6628,Z2339,Z2339⟩,⟨Z3385,(R (R Z7260 u10 10) u74 74),Z3385,Z3385⟩⟩,⟨⟨Z1014,Z5135,Z1014,Z1014⟩,⟨Z1797,Z5824,Z1797,Z1797⟩,⟨(R u112 Z2480 112),Z6790,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3644,Z7403,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z262,Z3879,Z7617,Z262⟩,⟨Z1254,Z5307,Z1254,Z1254⟩,⟨Z2025,(R Z6108 u75 75),Z2025,Z2025⟩,⟨(R Z2887 u119 119),Z7001,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4932,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5530,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2217,Z6348,Z2217,Z2217⟩,⟨(R Z3155 u117 117),(R (R (R Z7173 u10 10) u74 74) u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z773 u75 75),Z5016,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1578 32),Z5701,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R (R Z6714 u10 10) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,(R (R Z7286 u10 10) u74 74),Z3439,Z3439⟩⟩,⟨⟨Z1036,Z5173,Z1036,Z1036⟩,⟨Z1828,Z5852,Z1828,Z1828⟩,⟨Z2646,Z6830,Z2646,Z2646⟩,⟨Z3677,Z7441,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z309,Z4779,Z7769,Z309⟩,⟨(R Z1301 u81 81),Z5360,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2067 112),(R (R Z6174 u10 10) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,(R (R Z7048 u10 10) u74 74),Z2965,Z2965⟩⟩,⟨⟨Z622,Z4948,Z622,Z622⟩,⟨Z1472,Z5572,Z1472,Z1472⟩,⟨(R u48 Z2261 48),Z6426,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3207,(R (R Z7195 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z920,Z5053,Z920,Z920⟩,⟨(R u32 Z1633 32),Z5740,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),Z6735,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,(R Z7314 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R Z1120 u21 21),Z5198,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1871,Z5870,Z1871,Z1871⟩,⟨Z2674,Z6868,Z2674,Z2674⟩,⟨Z3763,Z7487,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3830,Z7541,(R u65 Z130 65)⟩,⟨(R u55 Z1167 55),Z5257,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u98 Z1955 98),Z5996,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2759 u50 50),(R (R Z6914 u10 10) u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z353,Z4893,Z353,Z353⟩,⟨Z1351,Z5407,Z1351,Z1351⟩,⟨(R Z2130 u97 97),(R (R Z6232 u10 10) u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u59 (R (R Z3021 u51 51) u57 57) 59),Z7090,(R u59 (R (R Z3021 u51 51) u57 57) 59),(R u59 (R (R Z3021 u51 51) u57 57) 59)⟩⟩,⟨⟨Z671,Z4978,Z671,Z671⟩,⟨(R u85 Z1512 85),Z5647,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2319,Z6576,Z2319,Z2319⟩,⟨Z3320,(R (R Z7224 u10 10) u74 74),Z3320,Z3320⟩⟩,⟨⟨Z981,Z5078,Z981,Z981⟩,⟨(R u98 Z1749 98),Z5785,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2466 48),(R Z6770 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3577,(R Z7365 u75 75),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z186,Z3866,Z7598,Z186⟩,⟨(R u32 Z1219 32),Z5287,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u55 Z1993 55),Z6046,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2801 55),Z6958,(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨Z403,Z4920,Z403,Z403⟩,⟨Z1397,Z5505,Z1397,Z1397⟩,⟨(R u98 Z2176 98),(R Z6284 u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3121,Z7140,Z3121,Z3121⟩⟩,⟨⟨Z738,Z5000,Z738,Z738⟩,⟨(R u96 Z1549 96),Z5684,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2343,Z6644,Z2343,Z2343⟩,⟨Z3394,(R (R Z7266 u10 10) u74 74),Z3394,Z3394⟩⟩,⟨⟨Z1018,Z5141,Z1018,Z1018⟩,⟨Z1801,Z5828,Z1801,Z1801⟩,⟨(R u112 Z2484 112),Z6797,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3651,Z7408,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z287,Z4750,Z7698,Z287⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5330,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2029 u119 119),Z6128,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2892,Z7015,Z2892,Z2892⟩⟩,⟨⟨(R Z586 u10 10),Z4936,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1440 96),Z5547,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2238 u75 75) u123 123),Z6372,(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3163,(R (R (R Z7179 u10 10) u74 74) u75 75),Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5020,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5705,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z6720,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3447,(R Z7296 u75 75),Z3447,Z3447⟩⟩,⟨⟨Z1040,Z5183,Z1040,Z1040⟩,⟨(R u98 Z1846 98),Z5856,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6836,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3704,Z7456,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4812,Z7775,(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1306 u81 81),Z5369,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2074 112),(R (R Z6180 u10 10) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2976,(R Z7054 u75 75),Z2976,Z2976⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4952,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1490 u21 21),Z5580,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2275 112),Z6440,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u59 (R u55 Z3222 55) 59),(R (R Z7201 u10 10) u74 74),(R u59 (R u55 Z3222 55) 59),(R u59 (R u55 Z3222 55) 59)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5058,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z5744,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),Z6743,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3509,(R Z7321 u75 75),Z3509,Z3509⟩⟩,⟨⟨(R u85 Z1125 85),Z5217,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5918,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2678 u114 114),Z6877,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3769,Z7494,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z3847,Z7547,(R u2 Z153 2)⟩,⟨(R u85 Z1177 85),Z5261,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1959,Z6004,Z1959,Z1959⟩,⟨Z2780,(R Z6921 u75 75),Z2780,Z2780⟩⟩,⟨⟨Z366,Z4902,Z366,Z366⟩,⟨(R Z1357 u74 74),Z5414,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2135 u97 97),(R Z6244 u75 75),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u59 Z3054 59),Z7100,(R u59 Z3054 59),(R u59 Z3054 59)⟩⟩,⟨⟨(R Z693 u10 10),Z4985,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1521 32),Z5652,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,Z6584,Z2329,Z2329⟩,⟨Z3328,(R (R Z7241 u10 10) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z986 u81 81),Z5100,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5801,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2472 112),(R Z6778 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3613,(R Z7376 u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3870,Z7605,(R Z190 u66 66)⟩,⟨(R u96 Z1235 96),Z5293,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2004,Z6076,Z2004,Z2004⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6966,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R u65 Z450 65),Z4924,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1410 u75 75) u123 123),Z5514,(R (R Z1410 u75 75) u123 123),(R (R Z1410 u75 75) u123 123)⟩,⟨Z2193,Z6300,Z2193,Z2193⟩,⟨(R Z3131 u57 57),Z7146,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z742,Z5006,Z742,Z742⟩,⟨(R u96 Z1559 96),Z5693,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2347,Z6664,Z2347,Z2347⟩,⟨Z3424,(R (R Z7272 u10 10) u74 74),Z3424,Z3424⟩⟩,⟨⟨Z1023,Z5146,Z1023,Z1023⟩,⟨Z1811,Z5834,Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z6803,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3660,Z7416,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4767,Z7705,(R (R Z294 u66 66) u69 69)⟩,⟨Z1284,Z5339,Z1284,Z1284⟩,⟨(R u48 Z2045 48),Z6144,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),(R (R Z7038 u10 10) u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z611,Z4940,Z611,Z611⟩,⟨(R u96 Z1450 96),Z5560,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,Z6398,Z2242,Z2242⟩,⟨Z3180,(R (R (R Z7183 u10 10) u74 74) u75 75),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5031,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5713,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6725,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3455,(R Z7301 u75 75),Z3455,Z3455⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5189,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1853,Z5861,Z1853,Z1853⟩,⟨Z2660,Z6851,Z2660,Z2660⟩,⟨Z3715,Z7469,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z334,Z4846,Z7788,Z334⟩,⟨Z1312,Z5375,Z1312,Z1312⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6192 u10 10) u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2988,Z7073,Z2988,Z2988⟩⟩,⟨⟨Z650,Z4965,Z650,Z650⟩,⟨(R u85 Z1500 85),Z5584,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2285 112),Z6500,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3260 u123 123),(R (R Z7207 u10 10) u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5062,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5748,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R (R Z6750 u10 10) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3515,(R Z7326 u75 75),Z3515,Z3515⟩⟩,⟨⟨(R u85 Z1129 85),Z5227,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1899,Z5956,Z1899,Z1899⟩,⟨(R u49 Z2687 49),Z6892,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3793,Z7514,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3820,Z7521,(R u2 (R u1 Z38 1) 2)⟩,⟨Z1138,Z5236,Z1138,Z1138⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z5966 u75 75),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2748,(R (R Z6904 u10 10) u74 74),Z2748,Z2748⟩⟩,⟨⟨Z345,Z4875,Z7811,Z345⟩,⟨(R Z1333 u10 10),Z5389,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2112,(R (R Z6206 u10 10) u74 74),Z2112,Z2112⟩,⟨(R Z2997 u114 114),Z7081,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z660,Z4970,Z660,Z660⟩,⟨Z1505,Z5597,Z1505,Z1505⟩,⟨Z2305,Z6514,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7214 u10 10) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z968,Z5067,Z968,Z968⟩,⟨(R u96 Z1652 96),Z5764,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R (R Z6757 u10 10) u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3540,(R Z7345 u75 75),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z159,Z3857,Z7556,Z159⟩,⟨(R Z1199 u119 119),Z5266,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u98 Z1968 98),Z6026,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2786 u114 114),Z6933,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z379,Z4908,Z379,Z379⟩,⟨Z1374,Z5459,Z1374,Z1374⟩,⟨(R Z2159 u10 10),(R Z6264 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3101 u123 123),Z7120,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R Z720 u74 74),Z4992,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1532 32),Z5668,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,Z6608,Z2335,Z2335⟩,⟨Z3339,(R (R Z7257 u10 10) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z996,Z5127,Z996,Z996⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5815,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6786,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3619,Z7398,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3876,Z7612,(R u2 Z259 2)⟩,⟨(R u96 Z1244 96),Z5304,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2018,Z6100,Z2018,Z2018⟩,⟨(R u55 Z2844 55),Z6986,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z522,Z4929,Z522,Z522⟩,⟨(R u32 Z1419 32),Z5525,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u59 Z2205 59),Z6328,(R u59 Z2205 59),(R u59 Z2205 59)⟩,⟨Z3150,Z7158,Z3150,Z3150⟩⟩,⟨⟨Z766,Z5013,Z766,Z766⟩,⟨(R u32 Z1575 32),Z5698,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z6688,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3434,(R (R Z7280 u10 10) u74 74),Z3434,Z3434⟩⟩,⟨⟨Z1030,Z5164,Z1030,Z1030⟩,⟨(R Z1817 u97 97),Z5848,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2626 u119 119) u123 123),Z6813,(R (R Z2626 u119 119) u123 123),(R (R Z2626 u119 119) u123 123)⟩,⟨Z3670,Z7437,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4775,Z7712,(R Z299 u66 66)⟩,⟨Z1293,Z5357,Z1293,Z1293⟩,⟨(R u112 Z2061 112),Z6168,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,(R (R Z7045 u10 10) u74 74),Z2958,Z2958⟩⟩,⟨⟨(R Z617 u74 74),Z4945,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1458 96),Z5565,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z6416,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3193,(R (R Z7191 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨(R u2 Z895 2),Z5044,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u96 Z1607 96),Z5728,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),(R Z6732 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3488,(R Z7311 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z1114,Z5195,Z1114,Z1114⟩,⟨(R u98 Z1859 98),Z5867,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2671,Z6862,Z2671,Z2671⟩,⟨Z3760,Z7478,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3827,Z7538,(R u65 Z118 65)⟩,⟨Z1148,Z5252,Z1148,Z1148⟩,⟨(R Z1950 u34 34),Z5980,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2755 u50 50),(R (R Z6910 u10 10) u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z349 u69 69),Z4882,Z7826,(R Z349 u69 69)⟩,⟨Z1340,Z5396,Z1340,Z1340⟩,⟨Z2119,(R (R Z6216 u10 10) u74 74),Z2119,Z2119⟩,⟨(R u59 Z3009 59),Z7087,(R u59 Z3009 59),(R u59 Z3009 59)⟩⟩,⟨⟨(R Z668 u69 69),Z4974,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1509 85),Z5628,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2314,Z6570,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7220 u10 10) u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z972,Z5071,Z972,Z972⟩,⟨(R u96 Z1656 96),Z5779,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R (R Z6763 u10 10) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3561,(R Z7352 u75 75),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z175,Z3862,Z7581,Z175⟩,⟨(R u32 Z1215 32),Z5276,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u55 Z1983 55),(R (R Z6035 u10 10) u74 74),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u55 Z2795 55),Z6943,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z386,Z4913,Z386,Z386⟩,⟨(R u59 Z1380 59),Z5487,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨(R u98 Z2167 98),(R Z6272 u75 75),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3108,Z7127,Z3108,Z3108⟩⟩,⟨⟨Z735,Z4996,Z735,Z735⟩,⟨(R u96 Z1546 96),Z5679,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,Z6632,Z2340,Z2340⟩,⟨Z3388,(R (R Z7262 u10 10) u74 74),Z3388,Z3388⟩⟩,⟨⟨Z1015,Z5137,Z1015,Z1015⟩,⟨Z1798,Z5825,Z1798,Z1798⟩,⟨(R u112 Z2481 112),Z6792,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3645,Z7404,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z263,Z4734,Z7626,Z263⟩,⟨Z1255,Z5309,Z1255,Z1255⟩,⟨(R Z2026 u119 119),Z6112,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2888 u119 119),Z7002,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4933,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5531,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z6352,Z2226,Z2226⟩,⟨(R Z3156 u117 117),(R (R (R Z7174 u10 10) u74 74) u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z774,Z5017,Z774,Z774⟩,⟨(R u32 Z1579 32),Z5702,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R Z6715 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3443,(R (R Z7291 u10 10) u74 74),Z3443,Z3443⟩⟩,⟨⟨Z1037,Z5177,Z1037,Z1037⟩,⟨Z1843,Z5853,Z1843,Z1843⟩,⟨Z2647,Z6831,Z2647,Z2647⟩,⟨Z3699,Z7443,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z310,Z4780,Z7770,Z310⟩,⟨(R Z1302 u81 81),Z5362,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2070 112),(R (R Z6176 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7050 u10 10) u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z628,Z4949,Z628,Z628⟩,⟨Z1476,Z5573,Z1476,Z1476⟩,⟨(R u112 Z2269 112),Z6428,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3208,(R (R Z7196 u10 10) u74 74),Z3208,Z3208⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5055,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z5741,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),Z6737,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3503,(R Z7315 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z1121,Z5202,Z1121,Z1121⟩,⟨Z1873,Z5871,Z1873,Z1873⟩,⟨(R Z2675 u114 114),Z6869,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3764,Z7490,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3831,Z7543,(R Z139 u75 75)⟩,⟨(R u55 Z1168 55),Z5258,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u98 Z1956 98),Z5998,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2774,(R (R Z6916 u10 10) u74 74),Z2774,Z2774⟩⟩,⟨⟨Z354,Z4899,Z354,Z354⟩,⟨(R Z1354 u74 74),Z5408,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2131 u97 97),(R Z6236 u75 75),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u59 (R (R Z3023 u51 51) u57 57) 59),Z7092,(R u59 (R (R Z3023 u51 51) u57 57) 59),(R u59 (R (R Z3023 u51 51) u57 57) 59)⟩⟩,⟨⟨Z679,Z4979,Z679,Z679⟩,⟨Z1515,Z5648,Z1515,Z1515⟩,⟨Z2326,Z6578,Z2326,Z2326⟩,⟨Z3322,(R (R Z7226 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨(R Z983 u81 81),Z5083,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5787,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2467 48),(R Z6771 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3589,(R Z7369 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z187,Z3867,Z7599,Z187⟩,⟨(R u32 Z1221 32),Z5288,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u55 Z1994 55),Z6048,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2802 55),Z6960,(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z404,Z4921,Z404,Z404⟩,⟨(R Z1407 u75 75),Z5506,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u98 Z2179 98),(R Z6290 u75 75),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3126 u57 57),Z7142,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z739,Z5001,Z739,Z739⟩,⟨(R u96 Z1556 96),Z5686,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,Z6650,Z2344,Z2344⟩,⟨Z3395,(R (R Z7267 u10 10) u74 74),Z3395,Z3395⟩⟩,⟨⟨Z1019,Z5143,Z1019,Z1019⟩,⟨Z1808,Z5831,Z1808,Z1808⟩,⟨(R u112 Z2485 112),Z6798,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3654,Z7410,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z288,Z4751,Z7700,Z288⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5332,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z6134,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),Z7021,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z588 u10 10),Z4937,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1444 96),Z5548,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2239 u75 75) u123 123),Z6376,(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨Z3175,(R (R (R Z7180 u10 10) u74 74) u75 75),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5028,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5706,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z6722,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3451,(R Z7298 u75 75),Z3451,Z3451⟩⟩,⟨⟨Z1041,Z5184,Z1041,Z1041⟩,⟨(R u98 Z1847 98),Z5857,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6838,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3706,Z7458,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4821,Z7777,(R (R Z326 u3 3) u5 5)⟩,⟨Z1307,Z5370,Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R (R Z6182 u10 10) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2978,(R Z7062 u75 75),Z2978,Z2978⟩⟩,⟨⟨Z645,Z4956,Z645,Z645⟩,⟨(R Z1491 u21 21),Z5581,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨(R u112 Z2279 112),Z6446,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u59 (R u55 Z3228 55) 59),(R (R Z7202 u10 10) u74 74),(R u59 (R u55 Z3228 55) 59),(R u59 (R u55 Z3228 55) 59)⟩⟩,⟨⟨Z936,Z5059,Z936,Z936⟩,⟨(R u96 Z1644 96),Z5745,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6747,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3510,(R Z7323 u75 75),Z3510,Z3510⟩⟩,⟨⟨(R u85 Z1126 85),Z5221,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5934,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2680 u114 114),(R (R Z6884 u10 10) u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3771,Z7496,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z3852,Z7549,(R u2 Z154 2)⟩,⟨Z1180,Z5262,Z1180,Z1180⟩,⟨Z1960,Z6008,Z1960,Z1960⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6924 u75 75),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z374,Z4903,Z374,Z374⟩,⟨(R Z1358 u74 74),Z5415,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2136,(R Z6250 u75 75),Z2136,Z2136⟩,⟨Z3068,Z7102,Z3068,Z3068⟩⟩,⟨⟨(R Z694 u10 10),Z4986,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1522 32),Z5657,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2330,Z6592,Z2330,Z2330⟩,⟨Z3331,(R (R Z7242 u10 10) u74 74),Z3331,Z3331⟩⟩,⟨⟨(R Z988 u81 81),Z5101,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5806,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2473 112),Z6779,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3615,(R Z7380 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3871,Z7606,(R Z191 u66 66)⟩,⟨(R u96 Z1236 96),Z5297,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2007,Z6080,Z2007,Z2007⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6970,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u65 Z452 65),Z4925,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1411 u75 75) u123 123),Z5518,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u59 Z2201 59),Z6308,(R u59 Z2201 59),(R u59 Z2201 59)⟩,⟨Z3132,Z7147,Z3132,Z3132⟩⟩,⟨⟨Z743,Z5007,Z743,Z743⟩,⟨(R u96 Z1560 96),Z5694,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,Z6670,Z2348,Z2348⟩,⟨Z3427,(R (R Z7273 u10 10) u74 74),Z3427,Z3427⟩⟩,⟨⟨Z1024,Z5147,Z1024,Z1024⟩,⟨(R Z1812 u97 97),Z5835,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6805,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3663,Z7418,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4768,Z7706,(R (R Z295 u66 66) u69 69)⟩,⟨Z1286,Z5342,Z1286,Z1286⟩,⟨(R u48 Z2047 48),Z6148,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2937 113),(R (R Z7039 u10 10) u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4941,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1451 96),Z5561,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z6400,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R (R (R Z7185 u10 10) u74 74) u75 75),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5033,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5720,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6726,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3456,(R Z7304 u75 75),Z3456,Z3456⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5191,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1854,Z5862,Z1854,Z1854⟩,⟨Z2661,Z6856,Z2661,Z2661⟩,⟨Z3733,Z7471,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z335,Z4848,Z7790,Z335⟩,⟨Z1316,Z5376,Z1316,Z1316⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6198 u10 10) u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2991,Z7074,Z2991,Z2991⟩⟩,⟨⟨Z651,Z4966,Z651,Z651⟩,⟨(R u85 Z1501 85),Z5585,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2286 112),Z6504,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R Z7208 u10 10) u74 74),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5063,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5749,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R (R Z6751 u10 10) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3528,(R Z7327 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u85 Z1130 85),Z5230,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5958,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6896,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3794,Z7515,Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39620 ok39620)
