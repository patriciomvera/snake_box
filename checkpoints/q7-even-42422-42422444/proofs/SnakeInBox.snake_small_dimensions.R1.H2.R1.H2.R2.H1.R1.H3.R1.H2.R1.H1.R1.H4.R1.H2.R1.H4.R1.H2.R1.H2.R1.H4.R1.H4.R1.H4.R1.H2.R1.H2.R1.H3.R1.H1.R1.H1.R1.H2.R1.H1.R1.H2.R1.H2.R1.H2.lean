import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30325 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 734172511369134104) (lf 1138821) (lf 1138821)) (node (lf 16174686353) (lf 6862963506918730334248) (lf 16174686353) (lf 16174686353)) (node (lf 1712329) (lf 1157562559160598638) (lf 1712329) (lf 1712329)) (node (lf 9445854497302812360888) (lf 1108019659087462516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 25840603766799) (lf 774711505823563816) (lf 25840603766799) (lf 25840603766799)) (node (lf 137451705696443) (lf 9371765743541136310324) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885001) (lf 9003056017858387312648) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 9076870048736472842308) (lf 2105599) (lf 2105599))) (node (node (lf 1279072875734892573) (lf 1144013272338382900) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1450145) (lf 141304022384673) (lf 1450145) (lf 1450145)) (node (lf 1876163) (lf 891790796242845710) (lf 1876163) (lf 1876163)) (lf 3457327)) (node (node (lf 1044936280432255112) (lf 5756068777307456864272) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7969930299079227113608) (lf 141304022646906) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9445818464106941382832) (lf 137452107808836) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3211631))) (node (node (node (lf 1188989886728896521) (lf 900827138058944536) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11363716799950966136868) (lf 8043735271623384268840) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1531287651155116117) (lf 7305550239107557474312) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 13946306040905085960250) (lf 1071964470836232228) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 82209907429036952849072140) (lf 1080956280485314600) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107357) (lf 8855419042361449857082) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855771) (lf 107761535320076) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293449) (lf 9076843030437243453514) (lf 3293449) (lf 3293449))) (node (node (lf 14966579343) (lf 963872585778118714) (lf 14966579343) (lf 14966579343)) (node (lf 125907840344261) (lf 141297580081164) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621361844068098088) (lf 9076707889463073259534) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3227973)) (node (node (lf 3020201997) (lf 8855211853688846254096) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 141303619682340) (lf 1679437) (lf 1679437)) (node (lf 13724936101522781667380) (lf 16510500982) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3309943))) (node (node (node (lf 13624254603) (lf 774708756574732316) (lf 13624254603) (lf 13624254603)) (node (lf 16577454263) (lf 6863008545114027376684) (lf 16577454263) (lf 16577454263)) (node (lf 14564384979) (lf 891797397742075912) (lf 14564384979) (lf 14564384979)) (node (lf 8389615677) (lf 130855977467940) (lf 8389615677) (lf 8389615677))) (node (node (lf 7674638256168252833928) (lf 981879287706239020) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 9372026963314640552008) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 7305658327697637818380) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 882783596853862414) (lf 179226167279687) (lf 179226167279687)) (node (lf 8389533773) (lf 1720474) (lf 8389533773) (lf 8389533773)) (lf 3293515)) (node (node (lf 61026049777679) (lf 6862963498122637312024) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713499443340) (lf 141301338636356) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528440377431) (lf 135250265948196) (lf 66528440377431) (lf 66528440377431)) (lf 3416479))) (node (node (node (lf 112710479093899) (lf 783715955963707422) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639129) (lf 8855355984270085161004) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 7453232278088559411208) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711701987074490430) (lf 9076689888258703278118) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 14564139161) (lf 1116988376039227438) (lf 14564139161) (lf 14564139161)) (node (lf 516129) (lf 9298276022413756923988) (lf 516129) (lf 516129)) (node (lf 17114587295) (lf 107761669537806) (lf 17114587295) (lf 17114587295)) (lf 3162407)) (node (node (lf 57728185999369) (lf 981902377450422358) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 1720481) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114734831) (lf 107763280150566) (lf 17114734831) (lf 17114734831)) (lf 3440993)) (node (node (lf 7583703087) (lf 9298077833243826683932) (lf 7583703087) (lf 7583703087)) (node (lf 16040648847) (lf 1157559258209747018) (lf 16040648847) (lf 16040648847)) (node (lf 2039929) (lf 1071965573300994118) (lf 2039929) (lf 2039929)) (lf 774708755769425936)))) (node (node (node (node (lf 1597579) (lf 756694357796782104) (lf 1597579) (lf 1597579)) (node (lf 483381) (lf 8043618178033072422952) (lf 483381) (lf 483381)) (node (lf 16174948557) (lf 76974940848136) (lf 16174948557) (lf 16174948557)) (node (lf 2056315) (lf 891803990382395428) (lf 2056315) (lf 2056315))) (node (node (lf 87420906365067) (lf 819747502097350696) (lf 87420906365067) (lf 87420906365067)) (node (lf 1548349) (lf 9372080995515052818484) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 639588115316588556) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 9002920943954426413126) (lf 3219847) (lf 3219847))) (node (node (lf 87971467575436) (lf 918834390481076278) (lf 87971467575436) (lf 87971467575436)) (node (lf 1614019) (lf 1157516372826439688) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 1098956382188896270) (lf 1597603) (lf 1597603)) (lf 3326259)) (node (node (lf 19998916652) (lf 6862873421732043227152) (lf 19998916652) (lf 19998916652)) (node (lf 8560262142083443753096) (lf 107762944606244) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 958579) (lf 130855172161606) (lf 958579) (lf 958579)) (lf 3342703))) (node (node (node (lf 92919001325701) (lf 954870333587488792) (lf 92919001325701) (lf 92919001325701)) (node (lf 16376070325) (lf 9298140890235679752232) (lf 16376070325) (lf 16376070325)) (node (lf 134704470319301) (lf 9127100424) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067032763) (lf 115462009045028) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 97316511015053) (lf 1144021519011135528) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091061) (lf 9298239979323086733370) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967331868826) (lf 130851279847436) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244303) (lf 9224480033421971603530) (lf 3244303) (lf 3244303))) (node (node (lf 270365) (lf 1135009371618508858) (lf 270365) (lf 270365)) (node (lf 125907571875973) (lf 882794047046451212) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899561) (lf 8781695092272004923406) (lf 136904835899561) (lf 136904835899561)) (lf 3211591)) (node (node (lf 103365905588364) (lf 9298275985030361579536) (lf 103365905588364) (lf 103365905588364)) (node (lf 5167996997) (lf 882796797234806822) (lf 5167996997) (lf 5167996997)) (node (lf 136905641205973) (lf 135255500439656) (lf 136905641205973) (lf 136905641205973)) (lf 3449251))) (node (node (node (lf 909811796654784651) (lf 900809546141335580) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 3825655861) (lf 7527109346167288709164) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 1125984578365767688) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606975676) (lf 1099005860212703268) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429905055) (lf 1144008874291871788) (lf 14429905055) (lf 14429905055)) (node (lf 12819325111) (lf 8855392030659290234956) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 9076545758776975998988) (lf 8523604055) (lf 8523604055)) (lf 3522845)) (node (node (lf 161631833538599) (lf 981896879892283468) (lf 161631833538599) (lf 161631833538599)) (node (lf 14430052551) (lf 1071934784021995534) (lf 14430052551) (lf 14430052551)) (node (lf 200119438671948) (lf 16510042230) (lf 200119438671948) (lf 200119438671948)) (lf 3359063)) (node (node (lf 105015105872015) (lf 9372080980121890029592) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027415695) (lf 1157560357318737988) (lf 14027415695) (lf 14027415695)) (node (lf 69826975260759) (lf 1071947981114949670) (lf 69826975260759) (lf 69826975260759)) (lf 3359103))) (node (node (node (lf 112710479126669) (lf 819744752982736926) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622837) (lf 9298140892434703007788) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 945863683014688776) (lf 8120901717) (lf 8120901717)) (node (lf 140204578824383) (lf 9003056034351061729318) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 120407194837147) (lf 837768497676632116) (lf 120407194837147) (lf 120407194837147)) (node (lf 401441) (lf 9150666044325327929434) (lf 401441) (lf 401441)) (node (lf 106390194915959185433296928) (lf 134149948997646) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309863)) (node (node (lf 97318121824393) (lf 1144031964036055126) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 17248977012) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718383) (lf 127554489745446) (lf 17114718383) (lf 17114718383)) (lf 3539297)) (node (node (lf 3288670225) (lf 9150666010240467468316) (lf 3288670225) (lf 3288670225)) (node (lf 1071971074081079438) (lf 141303217799278) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 113643749955258445950812216) (lf 1126010967852793930) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 837759150552727568)))) (node (node (node (node (lf 13221601413) (lf 783715955561054232) (lf 13221601413) (lf 13221601413)) (node (lf 7718002743) (lf 9371783751342576058408) (lf 7718002743) (lf 7718002743)) (node (lf 16174948497) (lf 7305541231908302716936) (lf 16174948497) (lf 16174948497)) (node (lf 68727732068443) (lf 1071947978161569828) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 10671497359) (lf 900812295390167080) (lf 10671497359) (lf 10671497359)) (node (lf 4094074925) (lf 9372026953419035902006) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844770185290) (lf 945833996468731916) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3416479) (lf 1108000970342580294) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 1080963977066709046) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 115457847992328) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 7453232281387094294542) (lf 16443547845) (lf 16443547845)) (lf 3375425)) (node (node (lf 401453) (lf 6420178585559972954128) (lf 401453) (lf 401453)) (node (lf 181425459003467) (lf 141300800765988) (lf 181425459003467) (lf 181425459003467)) (node (lf 2007157) (lf 14094516298) (lf 2007157) (lf 2007157)) (lf 3506545))) (node (node (node (lf 110512261177481) (lf 1116982327987077144) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655847) (lf 9372026945722454507560) (lf 3825655847) (lf 3825655847)) (node (lf 134154915848402) (lf 111059801817096) (lf 134154915848402) (lf 134154915848402)) (node (lf 1144052860663447770) (lf 1107994367903711268) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 114910844559503) (lf 837764099630121004) (lf 114910844559503) (lf 114910844559503)) (node (lf 9298010295745849426076) (lf 8855355999663247949896) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369947) (lf 882782497342259212) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 1108016364310675566) (lf 3440913) (lf 3440913))) (node (node (lf 1319069) (lf 954873083104755784) (lf 1319069) (lf 1319069)) (node (lf 125908377182341) (lf 115459526590476) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117024664621449384) (lf 9076897040647423164430) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424585)) (node (node (lf 3288719399) (lf 6420169582758764707864) (lf 3288719399) (lf 3288719399)) (node (lf 6241755205) (lf 141301338390566) (lf 6241755205) (lf 6241755205)) (node (lf 134705544077493) (lf 137455329034356) (lf 134705544077493) (lf 134705544077493)) (lf 3187075))) (node (node (node (lf 42334217707533) (lf 981874339434151964) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639465) (lf 9150422824656682041388) (lf 3825639465) (lf 3825639465)) (node (lf 14430134471) (lf 909801896485879816) (lf 14430134471) (lf 14430134471)) (node (lf 69827243729007) (lf 1108019656671526948) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 14362787998) (lf 837765199141748782) (lf 14362787998) (lf 14362787998)) (node (lf 12819292319) (lf 8855419052257054507084) (lf 12819292319) (lf 12819292319)) (node (lf 1827035) (lf 1071972169431236620) (lf 1827035) (lf 1827035)) (lf 3473695)) (node (node (lf 100066833784994) (lf 1135019267223158860) (lf 100066833784994) (lf 100066833784994)) (node (lf 57729259987013) (lf 2105380) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 13288128548) (lf 1957999) (lf 1957999)) (lf 3359067)) (node (node (lf 1071961176731410598) (lf 7379409283991684235292) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966939847) (lf 1157552660871446598) (lf 14966939847) (lf 14966939847)) (node (lf 140204444672215) (lf 115461875515460) (lf 140204444672215) (lf 140204444672215)) (lf 3539327))) (node (node (node (lf 112711552966797) (lf 918823944785068062) (lf 112711552966797) (lf 112711552966797)) (node (lf 9150418326558640242840) (lf 9298276000423524368428) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 8560181037701221892104) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099733975230) (lf 945864786552864836) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120409073901723) (lf 918841538447507508) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 9372063002007264231514) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 747682210068611086) (lf 1826977) (lf 1826977)) (lf 3506473)) (node (node (lf 128104447402121) (lf 1117024659922944112) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 17248239652) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211025) (lf 137450094542886) (lf 7584211025) (lf 7584211025)) (lf 3260771)) (node (node (lf 11879702697) (lf 7527046288075924013086) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 141303754670198) (lf 1712209) (lf 1712209)) (node (lf 136905775554777) (lf 137453047595130) (lf 136905775554777) (lf 136905775554777)) (lf 918841536031588368)))) (node (node (node (node (lf 40133852274697) (lf 878301993096364056) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482805) (lf 7822338313941447966760) (lf 1482805) (lf 1482805)) (node (lf 119860996235458) (lf 9076428662987640897544) (lf 119860996235458) (lf 119860996235458)) (node (lf 69827243696187) (lf 891820483057057828) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 783713206245908618) (lf 954855490918711336) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107757) (lf 9298059835337991585850) (lf 8389107757) (lf 8389107757)) (node (lf 122610245001371) (lf 9224011624975863758860) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 9003083073541012045894) (lf 3547567) (lf 3547567))) (node (node (lf 10671579279) (lf 900822190994817082) (lf 10671579279) (lf 10671579279)) (node (lf 178125984563269) (lf 1157562552315494408) (lf 178125984563269) (lf 178125984563269)) (node (lf 66528037642281) (lf 8781532962685419290638) (lf 66528037642281) (lf 66528037642281)) (lf 3522881)) (node (node (lf 499757) (lf 8855148803294062952464) (lf 499757) (lf 499757)) (node (lf 13758980235) (lf 141302814277668) (lf 13758980235) (lf 13758980235)) (node (lf 66528305913909) (lf 137452510462026) (lf 66528305913909) (lf 66528305913909)) (lf 3277173))) (node (node (node (lf 900812294115631236) (lf 734173611149213724) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416639143) (lf 7379481350381815316524) (lf 12416639143) (lf 12416639143)) (node (lf 1540295950055702615) (lf 134149546344456) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 1144052309766652090) (lf 1098989367538040868) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 6493974569610265067656) (lf 918841537910636588) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228341791) (lf 8855419050058031251528) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 1044912086343516172) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 9224480049914646020200) (lf 3375385) (lf 3375385))) (node (node (lf 29140078370853) (lf 1080973872671359048) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 1157560353560641548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846282987) (lf 11141333030) (lf 16846282987) (lf 16846282987)) (lf 3162443)) (node (node (lf 7449468967) (lf 6420178589958019465240) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 891820487016497220) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117027413064843444) (lf 108861986488356) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 3309947))) (node (node (node (lf 86321394720907) (lf 1144003926019784732) (lf 86321394720907) (lf 86321394720907)) (node (lf 8120639529) (lf 9150485875051465343020) (lf 8120639529) (lf 8120639529)) (node (lf 16577650887) (lf 1107960283042971656) (lf 16577650887) (lf 16577650887)) (node (lf 69826975227967) (lf 8560172046994641551398) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10330573028833030774792) (lf 954858789453594670) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325151) (lf 9372026965513663807564) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 9076870017950147264524) (lf 17114587351) (lf 17114587351)) (lf 3195173)) (node (node (lf 22542605918217) (lf 1080980469741125716) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 13288874054) (lf 57729259986953) (lf 57729259986953)) (node (lf 201218144985134) (lf 15972810788) (lf 201218144985134) (lf 201218144985134)) (lf 3539291)) (node (node (lf 1450033) (lf 6862963500321660567580) (lf 1450033) (lf 1450033)) (node (lf 14966939791) (lf 1157562556476244038) (lf 14966939791) (lf 14966939791)) (node (lf 139654621749462) (lf 1126007669317910596) (lf 139654621749462) (lf 139654621749462)) (lf 734173610343907344))) (node (node (node (lf 7527046286980976582794) (lf 1080953531370700830) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1007675) (lf 9298077843139431333934) (lf 1007675) (lf 1007675)) (node (lf 14564384921) (lf 1044950571398529032) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 1071972173189333060) (lf 1056895) (lf 1056895))) (node (node (lf 981886983818403978) (lf 981883685752750132) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548449) (lf 9372081032898448162936) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 1071941383239876622) (lf 1712289) (lf 1712289)) (lf 3244331)) (node (node (lf 1044936280432255142) (lf 1135043456478969976) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128106595131529) (lf 17248698522) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507191877809) (lf 127556503011396) (lf 132507191877809) (lf 132507191877809)) (lf 3211625)) (node (node (lf 11879686289) (lf 8855419026968287068190) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 1157560359734657128) (lf 7583965257) (lf 7583965257)) (node (lf 136905641238745) (lf 1126027460527210600) (lf 136905641238745) (lf 136905641238745)) (lf 1080953530431176720))))) (node (node (node (node (node (lf 1335429) (lf 878287699444989976) (lf 1335429) (lf 1335429)) (node (lf 3959873589) (lf 7527046293573482151976) (lf 3959873589) (lf 3959873589)) (node (lf 1974481) (lf 1157560360539963508) (lf 1974481) (lf 1974481)) (node (lf 9445854497302812229816) (lf 1126034057596977268) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 148436083146767) (lf 783718705078321192) (lf 148436083146767) (lf 148436083146767)) (node (lf 1126004373065261210) (lf 8855355988668131672116) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 9076842994153359736840) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 945866985710370886) (lf 2105597) (lf 2105597))) (node (node (lf 10478164998020239958028) (lf 1144021519816441908) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105521) (lf 630578723279699976) (lf 2105521) (lf 2105521)) (node (lf 1876131) (lf 115458250670094) (lf 1876131) (lf 1876131)) (lf 3522863)) (node (node (lf 3959808045) (lf 5829855753602429288464) (lf 3959808045) (lf 3959808045)) (node (lf 8560226109437932765320) (lf 91270269943844) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1153054011328954544) (lf 111063962566726) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3244399))) (node (node (node (lf 1188989886728962057) (lf 918823944382414872) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12617973941) (lf 8855392010868080934952) (lf 12617973941) (lf 12617973941)) (node (lf 12544308438262711230532) (lf 7453124191697502322696) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204713140459) (lf 1107993268392067108) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 82209907429036952849072136) (lf 1116985077504344104) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 9150566947541339553850) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 108861046964236) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178765) (lf 9003083075740035301450) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104910) (lf 981886984287633466) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 76968230133772) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621357445551554600) (lf 9224281842053018107918) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3293509)) (node (node (lf 103365905588364) (lf 9371765723749927010320) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535388921925) (lf 141303753916452) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104933028069) (lf 16778936442) (lf 139104933028069) (lf 139104933028069)) (lf 3375481))) (node (node (node (lf 10403045515) (lf 810737553593761820) (lf 10403045515) (lf 10403045515)) (node (lf 16577388711) (lf 8855256905078282829868) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415303) (lf 115459056795656) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658288700) (lf 135254024044580) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282224793) (lf 1080958479508570156) (lf 12282224793) (lf 12282224793)) (node (lf 4228243487) (lf 9298276015816687157320) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 7453232280287582666764) (lf 6376087639) (lf 6376087639)) (lf 3375389)) (node (node (lf 30239724216359) (lf 954875282128011340) (lf 30239724216359) (lf 30239724216359)) (node (lf 21878079559) (lf 909805195020738574) (lf 21878079559) (lf 21878079559)) (node (lf 8389533741) (lf 15570518120) (lf 8389533741) (lf 8389533741)) (lf 3342667)) (node (node (lf 91277957943850287122137102) (lf 8855211858086892765208) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114362968211596) (lf 1157552660737228868) (lf 114362968211596) (lf 114362968211596)) (node (lf 69827109511255) (lf 137449289236516) (lf 69827109511255) (lf 69827109511255)) (lf 3473789))) (node (node (node (lf 112711552835723) (lf 878297595452440606) (lf 112711552835723) (lf 112711552835723)) (node (lf 16711622839) (lf 9150503889449974857772) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 945847190340026376) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889967) (lf 1071972171176067110) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 972878685320454280) (lf 1135002774548742190) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 499761) (lf 9372081013107238862932) (lf 499761) (lf 499761)) (node (lf 778273) (lf 108861181181966) (lf 778273) (lf 778273)) (lf 3211559)) (node (node (lf 89462576903014139050622984) (lf 1080981569252753494) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99135754527527676485877768) (lf 2105554) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140203907735727) (lf 108862791794726) (lf 140203907735727) (lf 140203907735727)) (lf 3473761)) (node (node (lf 3288703017) (lf 9298113862040845713436) (lf 3288703017) (lf 3288703017)) (node (lf 16040845455) (lf 1157560357721391178) (lf 16040845455) (lf 16040845455)) (node (lf 66528440393833) (lf 1107994370320023622) (lf 66528440393833) (lf 66528440393833)) (lf 783715955024183312)))) (node (node (node (node (lf 106663500660868) (lf 878294296514854936) (lf 106663500660868) (lf 106663500660868)) (node (lf 7718002741) (lf 8855274917277769089064) (lf 7718002741) (lf 7718002741)) (node (lf 14027432081) (lf 630578717038575624) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979507) (lf 909818389160312868) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 96216999387275) (lf 878301994170105896) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094124085) (lf 9371846809433940754486) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978123) (lf 6124958620587021942796) (lf 67626206978123) (lf 67626206978123)) (node (lf 3252619) (lf 1044950575559278662) (lf 3252619) (lf 3252619))) (node (node (lf 103364831715482) (lf 954863187500105782) (lf 103364831715482) (lf 103364831715482)) (node (lf 1630403) (lf 1157532865501102088) (lf 1630403) (lf 1630403)) (node (lf 128658162860194) (lf 1107963581577854990) (lf 128658162860194) (lf 128658162860194)) (lf 3391797)) (node (node (lf 19998916654) (lf 5829873768000938803216) (lf 19998916654) (lf 19998916654)) (node (lf 1663051) (lf 107760797122596) (lf 1663051) (lf 1663051)) (node (lf 8255365235) (lf 134153707094086) (lf 8255365235) (lf 8255365235)) (lf 3441009))) (node (node (node (lf 110511187370117) (lf 963859940656201752) (lf 110511187370117) (lf 110511187370117)) (node (lf 16376103093) (lf 9371927866530652176424) (lf 16376103093) (lf 16376103093)) (node (lf 134704738771141) (lf 91268592222216) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204578791643) (lf 1044943972181000228) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 114908697059469) (lf 783720904101576748) (lf 114908697059469) (lf 114908697059469)) (node (lf 12684992669) (lf 9372026955618059157562) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331803290) (lf 134149814779916) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293455) (lf 1071984268756762728) (lf 3293455) (lf 3293455))) (node (node (lf 270361) (lf 1144016570873266234) (lf 270361) (lf 270361)) (node (lf 125908377247941) (lf 1157532865769537548) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803241) (lf 9003056021156922195982) (lf 136905372803241) (lf 136905372803241)) (lf 3227975)) (node (node (lf 12617883788) (lf 9372080975723843518480) (lf 12617883788) (lf 12617883788)) (node (lf 42336231399437) (lf 1157532867514368038) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905641074869) (lf 134156391448686) (lf 136905641074869) (lf 136905641074869)) (lf 3473785))) (node (node (node (lf 1155085) (lf 918823944650850332) (lf 1155085) (lf 1155085)) (node (lf 3825655849) (lf 7896044227642150830124) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068499) (lf 747672307484622856) (lf 135804653068499) (lf 135804653068499)) (node (lf 140754468946108) (lf 1108013059601661988) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12215107736) (lf 1144021519279570988) (lf 12215107736) (lf 12215107736)) (node (lf 12819325103) (lf 9298113888429124780108) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 9002902897670079692812) (lf 6376054815) (lf 6376054815)) (lf 3359007)) (node (node (lf 100617059377319) (lf 981896882039767116) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661167575234) (lf 1157562552718147598) (lf 117661167575234) (lf 117661167575234)) (node (lf 200119438671916) (lf 16778477690) (lf 200119438671916) (lf 200119438671916)) (lf 3408215)) (node (node (lf 131404458746023) (lf 6198817663272125448220) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040730823) (lf 1157562556342026308) (lf 16040730823) (lf 16040730823)) (node (lf 69826975031351) (lf 1107976778133979174) (lf 69826975031351) (lf 69826975031351)) (lf 3383707))) (node (node (node (lf 112711552868493) (lf 837759151492251678) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416524441) (lf 9150666019036560490540) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 8560172030501967134728) (lf 5973385241) (lf 5973385241)) (node (lf 140204310388959) (lf 9076843010646034153510) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 102814874558603) (lf 900818892459933748) (lf 102814874558603) (lf 102814874558603)) (node (lf 96718788214909369626001440) (lf 9298239996915272777818) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 135249460641806) (lf 1827033) (lf 1827033)) (lf 3326247)) (node (node (lf 128104984289447) (lf 1117012565295038554) (lf 128104984289447) (lf 128104984289447)) (node (lf 110514274869385) (lf 17248993398) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144046262788374702) (lf 130853024677926) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3162467)) (node (node (lf 7583703081) (lf 9298239962830412316700) (lf 7583703081) (lf 7583703081)) (node (lf 1071978771065159822) (lf 141303620452468) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 113643749955258445145505848) (lf 127557442945128) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 900809545336029200)))) (node (node (node (node (lf 107761535877253) (lf 878297595049787416) (lf 107761535877253) (lf 107761535877253)) (node (lf 942135) (lf 8043681228427855724584) (lf 942135) (lf 942135)) (node (lf 120410953392339) (lf 7453115184498247565320) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732068411) (lf 1098969576328445988) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 11745239183) (lf 900827139132686376) (lf 11745239183) (lf 11745239183)) (node (lf 4094074909) (lf 9372062982216054931510) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 8781289767206029213708) (lf 138003676356819) (lf 138003676356819)) (node (lf 3449251) (lf 8781695123058330501190) (lf 3449251) (lf 3449251))) (node (node (lf 1288081172622204942) (lf 1116992774085738550) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 46734412161093) (lf 115457848778760) (lf 46734412161093) (lf 46734412161093)) (node (lf 134155989721284) (lf 945847190742679566) (lf 134155989721284) (lf 134155989721284)) (lf 3440961)) (node (node (lf 4094009381) (lf 6641539514444890226704) (lf 4094009381) (lf 4094009381)) (node (lf 22146662475) (lf 14093156385) (lf 22146662475) (lf 22146662475)) (node (lf 68727597867123) (lf 127556905664586) (lf 68727597867123) (lf 68727597867123)) (lf 3539313))) (node (node (node (lf 110512261243017) (lf 1134996726496591896) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228309031) (lf 9298275998224501112872) (lf 4228309031) (lf 4228309031)) (node (lf 134154915848388) (lf 14093975560) (lf 134154915848388) (lf 134154915848388)) (node (lf 1144052860663447738) (lf 1126008766681628708) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 97316510998665) (lf 900814494413422636) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564735) (lf 9150503904843137646664) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 891789696731217932) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 1126034061355073652) (lf 3457297) (lf 3457297))) (node (node (lf 1319065) (lf 954873085252239432) (lf 1319065) (lf 1319065)) (node (lf 8412670172896167502018) (lf 141301338177548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080992018976014504) (lf 9224470993237368012814) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3457353)) (node (node (lf 3288719375) (lf 6862891440528599253016) (lf 3288719375) (lf 3288719375)) (node (lf 5167947789) (lf 1157552658723962918) (lf 5167947789) (lf 5167947789)) (node (lf 1135043461982748884) (lf 137455463252086) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 1080953531236483100) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 9297996777246626889772) (lf 3825639449) (lf 3825639449)) (node (lf 16577650899) (lf 115457848016904) (lf 16577650899) (lf 16577650899)) (node (lf 69827243728991) (lf 1126034055449444388) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1253401) (lf 900815593925050414) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 9298140910026889052236) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 1108000966450266124) (lf 17114587355) (lf 17114587355)) (lf 3490079)) (node (node (lf 100067236438178) (lf 1144026466477916236) (lf 100067236438178) (lf 100067236438178)) (node (lf 40136939708425) (lf 11141390374) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574767) (lf 13556596772) (lf 69826572574767) (lf 69826572574767)) (lf 3391835)) (node (node (lf 1071953480082833550) (lf 7895918118056491204636) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040681671) (lf 1157555959406379078) (lf 16040681671) (lf 16040681671)) (node (lf 140204444672183) (lf 1044942876025094212) (lf 140204444672183) (lf 140204444672183)) (lf 734170311808974864))) (node (node (node (lf 6346382602072256233604) (lf 954852741804097566) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1531963) (lf 9372080991117006307372) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 8781541966586139164680) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099197104318) (lf 8560181070686570725444) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 837756402579759242) (lf 954862087988478004) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2105535) (lf 9298276037806919712880) (lf 2105535) (lf 2105535)) (node (lf 1777873) (lf 891797398144729102) (lf 1777873) (lf 1777873)) (lf 3522857)) (node (node (lf 128104984289417) (lf 1135039058432458864) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035269) (lf 141300398768196) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584210993) (lf 108864805060676) (lf 7584210993) (lf 7584210993)) (lf 3309923)) (node (node (lf 11879702673) (lf 8855211861385427648542) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 141304023105658) (lf 5436448841) (lf 5436448841)) (node (lf 136905775554745) (lf 1071984264998666344) (lf 136905775554745) (lf 136905775554745)) (lf 954852740864573456)))) (node (node (node (node (lf 40134926016521) (lf 837759151089598488) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094074917) (lf 8043699242826365239336) (lf 4094074917) (lf 4094074917)) (node (lf 119861130453186) (lf 78074452492296) (lf 119861130453186) (lf 119861130453186)) (node (lf 69827243499579) (lf 909834881834975268) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1187857) (lf 954870334661230632) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 9298077849736501100602) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356763) (lf 10335911948) (lf 138003676356763) (lf 138003676356763)) (node (lf 3383707) (lf 9076870049835984470086) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 900827140340645946) (lf 12819095707) (lf 12819095707)) (node (lf 178126521434181) (lf 639588115115261964) (lf 178126521434181) (lf 178126521434181)) (node (lf 62129453998121) (lf 9076680867865308987406) (lf 62129453998121) (lf 62129453998121)) (lf 3547567)) (node (node (lf 368653) (lf 8855193839290336739344) (lf 368653) (lf 368653)) (node (lf 15772377291) (lf 141303216980004) (lf 15772377291) (lf 15772377291)) (node (lf 68727329169461) (lf 15570976872) (lf 68727329169461) (lf 68727329169461)) (lf 3211639))) (node (node (node (lf 900812294652502148) (lf 878288799225069596) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16577405111) (lf 7527055302971760164908) (lf 16577405111) (lf 16577405111)) (node (lf 12618104422856315822150) (lf 135249057988616) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2072701) (lf 1107996566926999588) (lf 2072701) (lf 2072701))) (node (node (lf 7674566190327676371080) (lf 954857689941966892) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8523341883) (lf 9150566955237920948296) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 1071933684510392332) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 9224480056511715786868) (lf 3408153) (lf 3408153))) (node (node (lf 160531650773029) (lf 1117002669690388552) (lf 160531650773029) (lf 160531650773029)) (node (lf 8412670172895966150788) (lf 1157562552583929868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 13154598980) (lf 16040943819) (lf 16040943819)) (lf 3195211)) (node (node (lf 4228243471) (lf 6641539518842936737816) (lf 4228243471) (lf 4228243471)) (node (lf 114912724033677) (lf 1157533969039278148) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135041811574325428) (lf 14094123044) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 3342715))) (node (node (node (lf 95117487743115) (lf 756694358199435294) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639513) (lf 9298059827641410191404) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 1125974681820889096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634747998) (lf 9076680881059448520742) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10330573028833030774792) (lf 963865988708352046) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516157) (lf 9298276018015710412876) (lf 516157) (lf 516157)) (node (lf 14967038111) (lf 10335928334) (lf 14967038111) (lf 14967038111)) (lf 3227941)) (node (node (lf 57727112241189) (lf 1117009266760155220) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 13557309514) (lf 57729259970569) (lf 57729259970569)) (node (lf 201219084509230) (lf 16375513124) (lf 201219084509230) (lf 201219084509230)) (lf 3318163)) (node (node (lf 3288719405) (lf 8855211860285916020764) (lf 3288719405) (lf 3288719405)) (node (lf 16040681615) (lf 141301338685514) (lf 16040681615) (lf 16040681615)) (node (lf 139654621749430) (lf 909835986715361350) (lf 139654621749430) (lf 139654621749430)) (lf 878288798419763216))) (node (node (node (lf 7527046286980775231620) (lf 1116982328389730334) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 138001394393243) (lf 9298239972726016966702) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368585) (lf 1108000966181830664) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 1108000970208362564) (lf 1056893) (lf 1056893))) (node (node (lf 981886983952621706) (lf 1080962877555081268) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105533) (lf 141300398063649) (lf 2105533) (lf 2105533)) (node (lf 1153043564894748832) (lf 1125984578768420878) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3309867)) (node (node (lf 1044931881915957384) (lf 1144050655733727352) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035209) (lf 141302814687336) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789224625) (lf 130855037943876) (lf 132506789224625) (lf 132506789224625)) (lf 3309929)) (node (node (lf 16174686381) (lf 9150666011339979096094) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 1157562558757945448) (lf 5436416017) (lf 5436416017)) (node (lf 136905641238713) (lf 1099009161297821806) (lf 136905641238713) (lf 136905641238713)) (lf 1116982327450206224))))) (node (node (node (node (node (lf 1597573) (lf 734173610880778264) (lf 1597573) (lf 1597573)) (node (lf 450613) (lf 8855211866882985787432) (lf 450613) (lf 450613)) (node (lf 1712273) (lf 1157562559563251828) (lf 1712273) (lf 1712273)) (node (lf 9445854497302006923448) (lf 1126035157108605046) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 148437156888591) (lf 810740302842593320) (lf 148437156888591) (lf 148437156888591)) (node (lf 137451571470490) (lf 8855419039062914973748) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711884953) (lf 9224416946743304585224) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 8560199086184591867974) (lf 2105593) (lf 2105593))) (node (node (lf 10478164998020239958028) (lf 837769597188259894) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105505) (lf 141296371269640) (lf 2105505) (lf 2105505)) (node (lf 1925315) (lf 1044913185855143950) (lf 1925315) (lf 1925315)) (lf 3277107)) (node (node (lf 163831125229612) (lf 6346364587667236257808) (lf 163831125229612) (lf 163831125229612)) (node (lf 8560262138234951729288) (lf 141298384551972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986913395) (lf 14094483526) (lf 7986913395) (lf 7986913395)) (lf 3285391))) (node (node (node (lf 84122371432581) (lf 918841536568459288) (lf 84122371432581) (lf 84122371432581)) (node (lf 134153036562613) (lf 8855419032465845207080) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311307530437) (lf 8559928836122088685576) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204713140443) (lf 1126007667169984548) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 82209907429036952849055752) (lf 1134999476013858856) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 9298140900131284402234) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967331868874) (lf 111060070252556) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326221) (lf 9076897073632771997770) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1080966176089964602) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 88520081571852) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843598065704) (lf 1071972169565454350) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3342661)) (node (node (lf 12617908397) (lf 9298077826646756917264) (lf 12617908397) (lf 12617908397)) (node (lf 5436448843) (lf 137449758998564) (lf 5436448843) (lf 5436448843)) (node (lf 139104933028053) (lf 130857453863016) (lf 139104933028053) (lf 139104933028053)) (lf 3408249))) (node (node (node (lf 13624270987) (lf 819744752848519196) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287311014) (lf 9371765739143089799212) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384967) (lf 1044919785072951304) (lf 14564384967) (lf 14564384967)) (node (lf 139105067245757) (lf 137453047332900) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429708441) (lf 1116987276527599660) (lf 14429708441) (lf 14429708441)) (node (lf 8523341871) (lf 9372062992111659581512) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 8560036924712169029644) (lf 8523604059) (lf 8523604059)) (lf 3391773)) (node (node (lf 161631296618535) (lf 954875284275494988) (lf 161631296618535) (lf 161631296618535)) (node (lf 179226167279687) (lf 1044913185855119374) (lf 179226167279687) (lf 179226167279687)) (node (lf 7583932461) (lf 15973171310) (lf 7583932461) (lf 7583932461)) (lf 3391829)) (node (node (lf 97318524477583) (lf 9371765728147973521432) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415751) (lf 1157555959272161348) (lf 14027415751) (lf 14027415751)) (node (lf 69827109511223) (lf 882796796765044774) (lf 69827109511223) (lf 69827109511223)) (lf 3506557))) (node (node (node (lf 86321394720901) (lf 810737553727979550) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416622761) (lf 9298077842039919706156) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 8560036922513145774088) (lf 5973401625) (lf 5973401625)) (node (lf 140204578889951) (lf 1108000968195096614) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 87421711769739) (lf 1144009973803499566) (lf 87421711769739) (lf 87421711769739)) (node (lf 499745) (lf 9298239994716249522262) (lf 499745) (lf 499745)) (node (lf 729121) (lf 111060204470286) (lf 729121) (lf 729121)) (lf 3227943)) (node (node (lf 89464347826477860678582280) (lf 1117010366271782998) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614661) (lf 17248878696) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194287) (lf 111061815083046) (lf 16175194287) (lf 16175194287)) (lf 3490145)) (node (node (lf 3288702993) (lf 8855401011470265925660) (lf 3288702993) (lf 3288702993)) (node (lf 1071978771065159878) (lf 1157562556744679498) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 66528440295513) (lf 1126008768829538374) (lf 66528440295513) (lf 66528440295513)) (lf 810737552788455440)))) (node (node (node (node (lf 9463472261) (lf 774708756306296856) (lf 9463472261) (lf 9463472261)) (node (lf 942133) (lf 9150422822457658785832) (lf 942133) (lf 942133)) (node (lf 16174948553) (lf 6124949611188743929864) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979483) (lf 115459861299236) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 9731956875) (lf 837761900606865448) (lf 9731956875) (lf 9731956875)) (node (lf 4094124077) (lf 9371864823832450269238) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844770185290) (lf 7231763265011608305676) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3318163) (lf 1071972173323550790) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228684) (lf 963870386754863158) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1663171) (lf 1157533965012746248) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1125977980355772430) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 1417261) (lf 6198817656675055681552) (lf 1417261) (lf 1417261)) (node (lf 181425459003467) (lf 141300398063652) (lf 181425459003467) (lf 181425459003467)) (node (lf 974963) (lf 135253218738246) (lf 974963) (lf 974963)) (lf 3457393))) (node (node (node (lf 92919001391241) (lf 981874339165716504) (lf 92919001391241) (lf 92919001391241)) (node (lf 134153036562613) (lf 9150666016837537234984) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098997070630109380) (lf 107761266884616) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204578660539) (lf 1071965570347876388) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97316511015049) (lf 810742501865848876) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980091053) (lf 9298276008120105762874) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 84671790874636) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 1108013065775792232) (lf 3326223) (lf 3326223))) (node (node (lf 270353) (lf 918844286085726280) (lf 270353) (lf 270353)) (node (lf 117111747289221) (lf 1157533965281181708) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789159081) (lf 9076842997451894620174) (lf 132506789159081) (lf 132506789159081)) (lf 3293511)) (node (node (lf 103365905588364) (lf 5829873772398985314328) (lf 103365905588364) (lf 103365905588364)) (node (lf 6241755211) (lf 1157533967026012198) (lf 6241755211) (lf 6241755211)) (node (lf 139104664461525) (lf 135255903092846) (lf 139104664461525) (lf 139104664461525)) (lf 3506553))) (node (node (node (lf 24740957921293) (lf 954852741669879836) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 8043618180232095678508) (lf 3825655833) (lf 3825655833)) (node (lf 14967038163) (lf 882780298319003656) (lf 14967038163) (lf 14967038163)) (node (lf 140754468896956) (lf 1126027458379579428) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14362591384) (lf 810743601377476654) (lf 14362591384) (lf 14362591384)) (node (lf 12819325087) (lf 8855401037858544992332) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 9002920912068589207564) (lf 8523603999) (lf 8523603999)) (lf 3408159)) (node (node (lf 819750800968704162) (lf 1080976071694614604) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1646665) (lf 1319066) (lf 1646665) (lf 1646665)) (node (lf 200118633070636) (lf 11140382756) (lf 200118633070636) (lf 200118633070636)) (lf 3424599)) (node (node (lf 131403384938639) (lf 6346391615862070296604) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027382927) (lf 1157536168196784198) (lf 14027382927) (lf 14027382927)) (node (lf 13798705064518622036022) (lf 1125991176643493926) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 3441023))) (node (node (node (lf 112710479093893) (lf 878304192522305566) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622825) (lf 9298239971626505338924) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 7453376393276635529224) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388927) (lf 9076870032243798425638) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073885339) (lf 900827139937992756) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 9372026973210245202010) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 137448483930126) (lf 1827025) (lf 1827025)) (lf 3375401)) (node (node (lf 101716168335497) (lf 1135026963804553306) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 17249026170) (lf 128107668906183) (lf 128107668906183)) (node (lf 1974385) (lf 134151559610406) (lf 1974385) (lf 1974385)) (lf 3195235)) (node (node (lf 7583703057) (lf 9372026939125384740892) (lf 7583703057) (lf 7583703057)) (node (lf 1071978771065127054) (lf 135254024044577) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 113643749955257345633878072) (lf 130855977828462) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 900827137522073616)))) (node (node (node (node (lf 1122313) (lf 810737553325326360) (lf 1122313) (lf 1122313)) (node (lf 942139) (lf 9298059825442386935848) (lf 942139) (lf 942139)) (node (lf 981902380739748034) (lf 945832896688652296) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727731871803) (lf 1107976775717404708) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 11745222795) (lf 918826693899681832) (lf 11745222795) (lf 11745222795)) (node (lf 8389107765) (lf 9372080996614564446262) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066907) (lf 9002650696090946486284) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 9003056051943247773766) (lf 3482023) (lf 3482023))) (node (node (lf 1288081174635479071) (lf 1144014371850010678) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1459212463857270853) (lf 1157552656710696968) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1908841) (lf 8560036925811680657422) (lf 1908841) (lf 1908841)) (lf 3473729)) (node (node (lf 3020201997) (lf 6862900443329807499280) (lf 3020201997) (lf 3020201997)) (node (lf 14698520779) (lf 14093918244) (lf 14698520779) (lf 14698520779)) (node (lf 68727597867093) (lf 134153975529546) (lf 68727597867093) (lf 68727597867093)) (lf 3178869))) (node (node (node (lf 756688309946753156) (lf 1135014318682636312) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7986405415) (lf 9372062974519473537064) (lf 7986405415) (lf 7986405415)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (node (lf 1144052860663316666) (lf 115462277513252) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 114908697043081) (lf 900827139401121836) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341815) (lf 9298077857433082495048) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 909804095509135372) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 1126035160866701430) (lf 3490065) (lf 3490065))) (node (node (lf 1319057) (lf 963880282359513160) (lf 1319057) (lf 1319057)) (node (lf 7822338331541218279556) (lf 1157552656979132428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020815994978472) (lf 9224480000436622770190) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3490121)) (node (node (lf 7449485359) (lf 6198817661073102192664) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 1157562554328760358) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135043461982748852) (lf 91269800181796) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3244411))) (node (node (node (lf 1207006484530069517) (lf 1116982328255512604) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639541) (lf 7527172396562072010796) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 1044909887320260616) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243663455) (lf 1126035154961088548) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1261038684137005064) (lf 900827139535339566) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12819226783) (lf 9150666036628746534988) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 1126015364959780876) (lf 14967070879) (lf 14967070879)) (lf 3522847)) (node (node (lf 1384489) (lf 963886879429279828) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 17248337958) (lf 57730333745223) (lf 57730333745223)) (node (lf 201219084517487) (lf 1720356) (lf 201219084517487) (lf 201219084517487)) (lf 3440987)) (node (node (lf 1071961176731410574) (lf 8855148809891132719132) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 13624729743) (lf 1157559257941311558) (lf 13624729743) (lf 13624729743)) (node (lf 136905775308983) (lf 1071964473789366340) (lf 136905775308983) (lf 136905775308983)) (lf 878285499884830736))) (node (node (node (lf 7526974222789667537028) (lf 963859941058854942) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 499771) (lf 8043618181331607306286) (lf 499771) (lf 499771)) (node (lf 14564384969) (lf 8560199052099731406856) (lf 14564384969) (lf 14564384969)) (node (lf 9445881518900173848766) (lf 9076689904751377694788) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 981871590655615114) (lf 954870335466537012) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548473) (lf 9372063014101892137072) (lf 1548473) (lf 1548473)) (node (lf 2105561) (lf 909811796654243854) (lf 2105561) (lf 2105561)) (lf 3162411)) (node (node (lf 128105521160329) (lf 1144046257687216240) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455598217) (lf 141300801421386) (lf 114912455598217) (lf 114912455598217)) (node (lf 111225898279995991730552880) (lf 111063828348996) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342691)) (node (node (lf 16174686383) (lf 9297933719155262193694) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 1157555961688080488) (lf 7583965261) (lf 7583965261)) (node (lf 136905775456473) (lf 1099005862762938472) (lf 136905775456473) (lf 136905775456473)) (lf 954870333050617872)))) (node (node (node (node (lf 40134926082057) (lf 878304192119652376) (lf 40134926082057) (lf 40134926082057)) (node (lf 7852236853) (lf 8855355982071061905448) (lf 7852236853) (lf 7852236853)) (node (lf 1744981) (lf 639585916293333000) (lf 1744981) (lf 1744981)) (node (lf 13946306041455445950522) (lf 115461874810916) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 9346855575561) (lf 963862690173468712) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107381) (lf 8855392020763685584954) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 9395535884) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178761) (lf 1044950575827714122) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 918836589504331834) (lf 14966579355) (lf 14966579355)) (node (lf 178126521466949) (lf 9396297740) (lf 178126521466949) (lf 178126521466949)) (node (lf 66527500509225) (lf 9224254820455253835790) (lf 66527500509225) (lf 66527500509225)) (lf 3178821)) (node (node (lf 33538124849165) (lf 6862963493724590800912) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 134148203511841) (lf 14698504331) (lf 14698504331)) (node (lf 13724936103172250681428) (lf 15973630062) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3252619))) (node (node (node (lf 9597722763) (lf 756694358065217564) (lf 9597722763) (lf 9597722763)) (node (lf 12819292327) (lf 8855220876281263800364) (lf 12819292327) (lf 12819292327)) (node (lf 119311441748167) (lf 84671522439176) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615733) (lf 1126010965704917028) (lf 8389615733) (lf 8389615733))) (node (node (lf 7674638256168252850316) (lf 954870334929666092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 9150666034429723279432) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1107962482066227212) (lf 6241755165) (lf 6241755165)) (lf 3424537)) (node (node (lf 160532187643941) (lf 1135017068199903304) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630279) (lf 84671925854222) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 13288816710) (lf 16846250187) (lf 16846250187)) (lf 3244363)) (node (node (lf 7449600047) (lf 6862900447727854010392) (lf 7449600047) (lf 7449600047)) (node (lf 114362968260804) (lf 1157536168062566468) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023543) (lf 127553684439076) (lf 2023543) (lf 2023543)) (lf 3375485))) (node (node (node (lf 112709673787531) (lf 774708756708950046) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416639157) (lf 9371846803936382615596) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 7231871349203642138632) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 8560181054193896308774) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12416393353) (lf 981880387217866798) (lf 12416393353) (lf 12416393353)) (node (lf 516153) (lf 9372081008709192351820) (lf 516153) (lf 516153)) (node (lf 2089183) (lf 9529753614) (lf 2089183) (lf 2089183)) (lf 3309861)) (node (node (lf 57727112241161) (lf 1135023665269669972) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 17248632906) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735787) (lf 16509747236) (lf 140203907735787) (lf 140203907735787)) (lf 3375457)) (node (node (lf 3288719401) (lf 9371765730346996776988) (lf 3288719401) (lf 3288719401)) (node (lf 16040845511) (lf 1157552661139882058) (lf 16040845511) (lf 16040845511)) (node (lf 136356019486902) (lf 115462009733190) (lf 136356019486902) (lf 136356019486902)) (lf 756694357259911184))) (node (node (node (lf 7527046286980976582788) (lf 1134996726899245086) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 138001528610971) (lf 9372026949020989390894) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 1126015364691345416) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 8781695121958818873412) (lf 1056889) (lf 1056889))) (node (node (lf 1286173) (lf 1116991674574110772) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 141300800765985) (lf 1515697) (lf 1515697)) (node (lf 2900082) (lf 747675606019506190) (lf 2900082) (lf 2900082)) (lf 3326251)) (node (node (lf 1044936279962468488) (lf 1144052854756982908) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906121) (lf 141303217340526) (lf 128107668906121) (lf 128107668906121)) (node (lf 1153054011731804368) (lf 134153572876356) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3178861)) (node (node (lf 11879653521) (lf 9298239963929923944478) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 1157559260625666158) (lf 7583965201) (lf 7583965201)) (node (lf 136905641107641) (lf 1108016360552579182) (lf 136905641107641) (lf 136905641107641)) (lf 1134996725959720976))))) (node (node (node (node (node (lf 1335435) (lf 878288798956634136) (lf 1335435) (lf 1335435)) (node (lf 7717969973) (lf 7379535391378320605224) (lf 7717969973) (lf 7717969973)) (node (lf 14027432137) (lf 1157562559697469558) (lf 14027432137) (lf 14027432137)) (node (lf 9445854496202495295672) (lf 882796790993436708) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 148437157003279) (lf 878300894658461736) (lf 148437157003279) (lf 148437157003279)) (node (lf 137451705688218) (lf 9372026952319524274228) (lf 137451705688218) (lf 137451705688218)) (node (lf 9150562459341049888920) (lf 78074720927756) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105585) (lf 8781560015069509140550) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186381) (lf 900819991971561526) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445588753034933305504) (lf 747686057956655112) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925283) (lf 1071934784022020110) (lf 1925283) (lf 1925283)) (lf 3309875)) (node (node (lf 19998818348) (lf 6420151563962208682000) (lf 19998818348) (lf 19998818348)) (node (lf 8560262142083443769480) (lf 107756703219745) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255348851) (lf 127556637229126) (lf 8255348851) (lf 8255348851)) (lf 3309935))) (node (node (node (lf 92918464454789) (lf 954852741401444376) (lf 92918464454789) (lf 92918464454789)) (node (lf 134153036562613) (lf 9150566937645734903848) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704738771155) (lf 10335879176) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204713140411) (lf 909835981346619428) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 79724190736521) (lf 1144006675268616232) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 9150666026733141884986) (lf 12685058205) (lf 12685058205)) (node (lf 999919527894007962) (lf 14094008332) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 9224471026222716846154) (lf 3211535) (lf 3211535))) (node (node (lf 270367) (lf 1116994973108994106) (lf 270367) (lf 270367)) (node (lf 117111478853765) (lf 141296639705100) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803301) (lf 1126015365093998606) (lf 136905372803301) (lf 136905372803301)) (lf 3162439)) (node (node (lf 11812577420) (lf 9298239956233342550032) (lf 11812577420) (lf 11812577420)) (node (lf 51132458688581) (lf 141304022384676) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104933028021) (lf 134155988795496) (lf 139104933028021) (lf 139104933028021)) (lf 3424633))) (node (node (node (lf 13624369291) (lf 837759151358033948) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 7379535393577343860780) (lf 1515577) (lf 1515577)) (node (lf 16577667287) (lf 1071941382837223432) (lf 16577667287) (lf 16577667287)) (node (lf 140754468946164) (lf 1071984262045827108) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429905049) (lf 1135001675037114412) (lf 14429905049) (lf 14429905049)) (node (lf 8523341855) (lf 9372081006510169096264) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 8781397853597086302220) (lf 6376087583) (lf 6376087583)) (lf 3490077)) (node (node (lf 161631833489447) (lf 963882481382768716) (lf 161631833489447) (lf 161631833489447)) (node (lf 21878194247) (lf 1157552657113350158) (lf 21878194247) (lf 21878194247)) (node (lf 8389238829) (lf 16375824500) (lf 8389238829) (lf 8389238829)) (lf 3539285)) (node (node (lf 131403519221903) (lf 9372026936926361485336) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730827) (lf 1157559257807093828) (lf 16040730827) (lf 16040730827)) (node (lf 66528440148023) (lf 115459862249510) (lf 66528440148023) (lf 66528440148023)) (lf 3539325))) (node (node (node (lf 95118293082253) (lf 878300893987373086) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622745) (lf 9371864818334892130348) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 8781397851398063046664) (lf 5973385289) (lf 5973385289)) (node (lf 140204578824415) (lf 8781695105466144456742) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 102815008792731) (lf 819754099167117364) (lf 102815008792731) (lf 102815008792731)) (node (lf 466977) (lf 9372026971011221946454) (lf 466977) (lf 466977)) (node (lf 663585) (lf 14094024718) (lf 663585) (lf 663585)) (lf 3260711)) (node (node (lf 89464347826477860678565896) (lf 1135024764781297750) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125765) (lf 17248927854) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943791) (lf 14094221350) (lf 16040943791) (lf 16040943791)) (lf 3514795)) (node (node (lf 7583703085) (lf 8855419025868775440412) (lf 7583703085) (lf 7583703085)) (node (lf 999913480043151502) (lf 141302815146088) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 66528440295481) (lf 1107996569343279178) (lf 66528440295481) (lf 66528440295481)) (lf 819744752043212816)))) (node (node (node (node (lf 13221568645) (lf 878296495538143256) (lf 13221568645) (lf 13221568645)) (node (lf 483383) (lf 9297996775047603634216) (lf 483383) (lf 483383)) (node (lf 14027399313) (lf 7231754255613330292744) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979451) (lf 1044926379994693668) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 96217938927759) (lf 878304193193394216) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107771) (lf 9298239977124063477814) (lf 8389107771) (lf 8389107771)) (node (lf 1558312547588472923) (lf 7453124193896525578252) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3350935) (lf 1098993771087822918) (lf 3350935) (lf 3350935))) (node (node (lf 103364831715468) (lf 981884785264377910) (lf 103364831715468) (lf 103364831715468)) (node (lf 1728707) (lf 1157536164036034568) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 7231871352502177021966) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 3288702989) (lf 6346391609265000529936) (lf 3288702989) (lf 3288702989)) (node (lf 22146547787) (lf 141300532297764) (lf 22146547787) (lf 22146547787)) (node (lf 1007731) (lf 137452242026566) (lf 1007731) (lf 1007731)) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 1080953530968047640) (lf 110511187435657) (lf 110511187435657)) (node (lf 1499191) (lf 9298239969427482083368) (lf 1499191) (lf 1499191)) (node (lf 118761551708356) (lf 108860778528776) (lf 118761551708356) (lf 118761551708356)) (node (lf 138004481663163) (lf 1098987168514752548) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 114908697059465) (lf 819749701120606252) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091037) (lf 9372062984415078187066) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 747674506507878412) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 1126027464285306984) (lf 3375377) (lf 3375377))) (node (node (lf 1319071) (lf 918844288233209928) (lf 1319071) (lf 1319071)) (node (lf 125907840311429) (lf 1157536164304470028) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117024664621449416) (lf 9224416950041839468558) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3342663)) (node (node (lf 1433647) (lf 6346382606463792283672) (lf 1433647) (lf 1433647)) (node (lf 5167996941) (lf 1157536166049300518) (lf 5167996941) (lf 5167996941)) (node (lf 139104664330421) (lf 135256305746036) (lf 139104664330421) (lf 139104664330421)) (lf 3539321))) (node (node (node (lf 42333143965709) (lf 954870333855924252) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 8855274919476792344620) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 891787497707962376) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 1108016358136594468) (lf 2089087) (lf 2089087))) (node (node (lf 14362787992) (lf 819750800632234030) (lf 14362787992) (lf 14362787992)) (node (lf 12819292335) (lf 9298122895628379537484) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 1044950571666964492) (lf 14967070935) (lf 14967070935)) (lf 3440927)) (node (node (lf 95668787273890) (lf 1117004868713644108) (lf 95668787273890) (lf 95668787273890)) (node (lf 48933166964805) (lf 2105498) (lf 48933166964805) (lf 48933166964805)) (node (lf 200119438377004) (lf 13153894436) (lf 200119438377004) (lf 200119438377004)) (lf 3490135)) (node (node (lf 855780697969049742) (lf 6420178592157042720796) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040730767) (lf 141301338652742) (lf 16040730767) (lf 16040730767)) (node (lf 13798732086116386258998) (lf 891820488694218820) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 3506559))) (node (node (node (lf 112711552835717) (lf 900809546275553310) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622809) (lf 9372026947921477763116) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 945864782526332936) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099734106334) (lf 9224480013630762303526) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 102815008776331) (lf 918833290969448500) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564857) (lf 9298276025712291807322) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 84671925092366) (lf 2105567) (lf 2105567)) (lf 3424553)) (node (node (lf 128105521160359) (lf 1144034163059310682) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125705) (lf 10335060001) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211049) (lf 135251071254566) (lf 7584211049) (lf 7584211049)) (lf 3228003)) (node (node (lf 11879702701) (lf 6862963501421172195358) (lf 11879702701) (lf 11879702701)) (node (lf 1071978770662473870) (lf 135254024134774) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 136905775554793) (lf 135254024339574) (lf 136905775554793) (lf 136905775554793)) (lf 918823943845543952)))) (node (node (node (node (lf 22541666230281) (lf 819744752580083736) (lf 22541666230281) (lf 22541666230281)) (node (lf 1378164162030911540) (lf 9371846801737359360040) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 117661972979906) (lf 8559919828922833928200) (lf 117661972979906) (lf 117661972979906)) (node (lf 69827243696219) (lf 1125991174495322148) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 11745353871) (lf 918841537642201128) (lf 11745353871) (lf 11745353871)) (node (lf 4094009373) (lf 8855337977568157040698) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356811) (lf 9076437672385918910476) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 9076843028238220197958) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613844549646) (lf 1144021519950659638) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1459212463857270853) (lf 1157560353292206088) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 66528037642313) (lf 7453367389375915655182) (lf 66528037642313) (lf 66528037642313)) (lf 3506497)) (node (node (lf 368677) (lf 7526983229984559317008) (lf 368677) (lf 368677)) (node (lf 15772262603) (lf 17248698404) (lf 15772262603) (lf 15772262603)) (node (lf 68727597867061) (lf 135253487173706) (lf 68727597867061) (lf 68727597867061)) (lf 3195253))) (node (node (node (lf 900803498022609028) (lf 1144003925751349272) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11437512784544570728486) (lf 9372080988917983051816) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65427317907527) (lf 130851011411976) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135045110511911098) (lf 1044946171204288548) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 114910844559497) (lf 918828892922937388) (lf 114910844559497) (lf 114910844559497)) (node (lf 4228341807) (lf 9150548940839411433544) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 115458116452364) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 9076870068527682142312) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 963880284506996808) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1157559254048997388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664621220008) (lf 1261604) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3539273)) (node (node (lf 3154436111) (lf 6346391613663047041048) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082829) (lf 891820483057057825) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135043461982617780) (lf 107762474844196) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3277179))) (node (node (node (lf 1207006484530167821) (lf 1134996726765027356) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825541145) (lf 8855337969871575646252) (lf 3825541145) (lf 3825541145)) (node (lf 16577716439) (lf 1071931485487136776) (lf 16577716439) (lf 16577716439)) (node (lf 69826975227999) (lf 7305793449980110340134) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1261056277933719577) (lf 918829992434565166) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 17114325167) (lf 9298239989218691383372) (lf 17114325167) (lf 17114325167)) (node (lf 1827031) (lf 9076842996352382992396) (lf 1827031) (lf 1827031)) (lf 3178789)) (node (node (lf 26940786663461) (lf 981901277938794580) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964745) (lf 17248583748) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648386740367253550) (lf 15570108452) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3490139)) (node (node (lf 1071961176664227982) (lf 9371657643955939688476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845515) (lf 1157560357452955718) (lf 16040845515) (lf 16040845515)) (node (lf 140204310192311) (lf 1107993270808395844) (lf 140204310192311) (lf 140204310192311)) (lf 734172510832263184))) (node (node (node (lf 7527046280383705464964) (lf 981874339568369694) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 516155) (lf 9298059828740921819182) (lf 516155) (lf 516155)) (node (lf 16711885015) (lf 9002920909869565952008) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 1044950575425060932) (lf 2105473) (lf 2105473))) (node (node (lf 981886983952629915) (lf 963869287243235380) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 9372081028500401651824) (lf 1548465) (lf 1548465)) (node (lf 2105553) (lf 115459056844814) (lf 2105553) (lf 2105553)) (lf 3195179)) (node (node (lf 828759099802173576) (lf 1144046259834699888) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128107668906181) (lf 14094180506) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507192074449) (lf 14094467140) (lf 132507192074449) (lf 132507192074449)) (lf 3178857)) (node (node (lf 11879686313) (lf 9298077834343338311710) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 1157559260223012968) (lf 5436448785) (lf 5436448785)) (node (lf 136905775325369) (lf 1108013062017695848) (lf 136905775325369) (lf 136905775325369)) (lf 963859940119330832)))) (node (node (node (node (lf 1188972293469110281) (lf 900809545872900120) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7852171301) (lf 9298077839840896450600) (lf 7852171301) (lf 7852171301)) (node (lf 64327403610181) (lf 6124958618387998687240) (lf 64327403610181) (lf 64327403610181)) (node (lf 13946297033705831219258) (lf 1044942872669356068) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 82208726765350394861289480) (lf 981877088682983464) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685107373) (lf 8855401027962940342330) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 91268860657676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 9003056054142271029322) (lf 3211529) (lf 3211529))) (node (node (lf 12819095695) (lf 954865386523361338) (lf 12819095695) (lf 12819095695)) (node (lf 117111747322053) (lf 17248124940) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361844068098120) (lf 8781559984283183562766) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3195205)) (node (node (lf 4094009381) (lf 7527046280379342618640) (lf 4094009381) (lf 4094009381)) (node (lf 8634058123378647646346) (lf 134149076582436) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724918087124272185396) (lf 16376283252) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3277175))) (node (node (node (lf 10403029131) (lf 878294296783290396) (lf 10403029131) (lf 10403029131)) (node (lf 135802505322663) (lf 9297942734051098345516) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 882790198487318536) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615709) (lf 127557442535460) (lf 8389615709) (lf 8389615709))) (node (node (lf 7674638256168252850312) (lf 963864889196724268) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 9298239987019668127816) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 7231871351402665394188) (lf 8389369885) (lf 8389369885)) (lf 3473689)) (node (node (lf 160532187676709) (lf 1144024267454660680) (lf 160532187676709) (lf 160532187676709)) (node (lf 179226167279687) (lf 78073982910478) (lf 179226167279687) (lf 179226167279687)) (node (lf 137454927306954) (lf 13557252170) (lf 137454927306954) (lf 137454927306954)) (lf 3260747)) (node (node (lf 7449468943) (lf 7822176175558769311768) (lf 7449468943) (lf 7449468943)) (node (lf 114362968260748) (lf 115461875310660) (lf 114362968260748) (lf 114362968260748)) (node (lf 69827109511283) (lf 130852219371556) (lf 69827109511283) (lf 69827109511283)) (lf 3391869))) (node (node (node (lf 95118293049483) (lf 878296495940796446) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416639145) (lf 8043699245025388494892) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 7305658325498614562824) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186097745982) (lf 9002902911963730853926) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14563877001) (lf 1080959579020197934) (lf 14563877001) (lf 14563877001)) (node (lf 516145) (lf 9298239993616737894484) (lf 516145) (lf 516145)) (node (lf 1826975) (lf 91268994875406) (lf 1826975) (lf 1826975)) (lf 3326245)) (node (node (lf 57727112224777) (lf 1144030864524427348) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 1720353) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175194347) (lf 16778215460) (lf 16175194347) (lf 16175194347)) (lf 3408225)) (node (node (lf 3288719377) (lf 7822338307344378200092) (lf 3288719377) (lf 3288719377)) (node (lf 14966907023) (lf 1157555959674814538) (lf 14966907023) (lf 14966907023)) (node (lf 139654554370230) (lf 1044943975536721990) (lf 139654554370230) (lf 139654554370230)) (lf 878294295977984016))) (node (node (node (lf 1171471) (lf 1144003926154002462) (lf 1171471) (lf 1171471)) (node (lf 104466222637210) (lf 9298276001523035996206) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368537) (lf 8781695088973470040072) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 9076843027138708570180) (lf 1056881) (lf 1056881))) (node (node (lf 1279055281669775372) (lf 1135006073083625524) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 2105529) (lf 141302814277665) (lf 2105529) (lf 2105529)) (node (lf 1925349) (lf 882783596853886990) (lf 1925349) (lf 1925349)) (lf 3359023)) (node (node (lf 8560118009301034123400) (lf 1144052856904466556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 141303619993716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1153054011731607728) (lf 135253084520516) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3244397)) (node (node (lf 16174686377) (lf 9372026940224896368670) (lf 16174686377) (lf 16174686377)) (node (lf 1712333) (lf 1157560360137310318) (lf 1712333) (lf 1712333)) (node (lf 9445854497302812360920) (lf 1126030759062093934) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1144003925214478352))))))
set_option maxRecDepth 524288 in
private def p30325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fb65e281b917553fae022800a9fa7146c7e94fcf8d0e1a040e6856a9583090c2ed4a318536041248bcfcf122e2eec1ac8bc2942f1a1c3408a170a2e28c250bc6870d02285c5604fe986060bfc0c04fe789d2028434a87628d673f943ae46958d2a1aca3acc6990eb13f963e586ca811b02340054fe389d21d7434d86cb02293f8622884168f371ecc3cd4fdf8d0a1a047eec4590bb13f6e34286830a0616d27ecc52f02f13f4602d800a9f9f245c1ad8fce9f931a1c34186811f923f4457b4fd78082002a518c51d14613f2e51b85171f953f565e483a917c5285e28c8a169fa7006c58a4fd18a8a29ca7e4c6870d023f227e7c35317a13f3634386850a6e1a0457a89c714622b0428e8fcb803a2c527e4c5410a8e29ba7e2c6870d0a13dc27a83810a5d3ece36080d69e270de419b4ee5863a3ecc09e4b0d8d0e1a140b8853096171a6435b4a459346291254ac2ff03022a4e006800a95233b9c27e4a8d89fa09cc7724a8b8d0a1a0c2da4a819f46042a385c03f02150886110870b0d752916340868715b21a0c5228adc94cf13dc182830300620302522c54314cd277627e8f13071d271618c8fb302751b1636287c10d751e3634a878c93470c0c17d81a4922f2c34585835116291cce3d586f38f1e1cca348c00f03010c8e34c86f280c7018c5408b6880c71a043438a910d062a543428a9306462a2c28b8541151a150c522859108da245448b84f5060a0bfc7e2804b00d601c403189a313ba1a4412d89c49f8b1a043438a910d062a542a18a451f7b0c0c17d81a8938b271450680e286471a043438a910d062a547de86810d0e2a443418a95122a245c27b8543148a0c8c1de83c3008201bc00546918d061a0454a829b097e04b43428a930cee17b43d286910d8a040a191c6830d022a5419186871522150c5228915122e0c0c17d8fc503513f1e023800a8d27029435886930d7a03627e2c06300153f0e1a28fc186363efe77d87269f7b15045464fbb8f4a1efe3e087be95031a0c340868515262a5417f82fb0b22165c5404fb99db206227dbc31d0e4a1b7c09f4fb59e82051a7d9c6dd0e471d6c3914fb184f230127d7c59716d13eb618c871d89fa1c747d5c7b10ed52a061138a809f53010c07d4fa7823203d27d2c6850d0217627d1c03f00153e8627b84f5002200341c4469d8756065404e899e8043008437087b10d391cbe34186810c6212845a746eb8dd61cbc1a24f9f8086002a7cec68109ba13ea7cdc2cd01de048a7bfcf7d1efd3e6617585eb1f2f1e9c389431f880e0c7a7bdc4ef0d023dea7cac2f309de048a075c0eb00153e4e01f80769ee313a47b884229f1f13a47c7865c9f2313a43308f8f9ed61d72595c13116551f263e487cb0f793e3609882a105920c1a7c5c417094d3b0617e82ef1d813e260f781a8863f0c7c1c04b2b89a213ea594cb2916560c1a2c1c6870b053e1e1ca83e69daf13f476b81869f0b0f7427d4f838ade15627c0c395077d3dfe0a9817686730c2419c4f6d9eda0baa7bec13702ed3dee1f383ed0a7615aa7bcc53f0a153dde34c87689eeb19e433e8a348f4f1a4c3d34f7389d21b143e0875e9ebb3d7407f4f718ebe1d163e087448ecb1a5c3b284e89edf13ac1f34f6d8e223dae3e587c89ed30e54253470b8f821c2a7b3cb8d17120c1a7b2c50f06713d8e5938b25060d3d860fb82a503452e965d28ba7060d3d7e15282249ebb1b1c17586970e2d3d6e164827e9eb30e3c786cf0d03111ee63ad87b89e4f13f479381449eaf3b3c39d4f55810e1b94354c79d0d513d4e33185de9ea314e428546618cf219827a7c7c10d893d3633f85751e970bac3c6878f0e293d263ce87b48e931f2c3a4477d8f621df27a3c683147e29e27a2c58709f9283627b800b001e00341e14a0b86060bec00881ac940f1a1c3428a0d140e145c50546e98dd20d0a396c75b0e593b963b7868b8d163b927a1c1b703153d0678e86e09e7f00f4790468f8d1e1bf279ec3931e773c340c54f039e060d0a79cc68f0dd53cde37583470e5f1a3c39746a78f661a9a79ac6870d0a14bc298834d02aa0d0c0a286e98e5a1d6c3744f119e2213f239ec79d0e791b7e34786de9e670bec179827f0c653cc60cb8f2f827e3cb678e86f49e5706e40c34f2989fa3c9e37187b30ed93c960ad813c9e4707040a44f218022002a77bc6850d023bda78fc4290b653c763d886d69e371a143418f1985fe0bec78bc2230b691a8e3d886a29e2b1a341c84f139daa1cf2382c7850e093c463b98a7b9e160e4a51fc6870d0629ec51f4f0f9dfa0c62786c6fb1e171d6c3a04f0987520e42346c74109fa1a343b94f0787263c161a38f038e521cea780c3a91dff0e4418e8efd8e723bee3d8871c9df31a14340844f0bb129ee34386830a8a151c53d4ef788a6176251fca3f0a8228f277ac00d0a0e14147774ef3832e2e6a778c00d1ddf00f40054eed87520c72775c197027d3ba627e83471dcf1db4394c7b30e513b9637c81889dc713f476b818a9dc31e7437c4ed39da6062a76fc68b1dbb1dbc27e46898d121b8c0a44edb88a2106a765cecb1db313f476bc6f91dab1e743b74ed382923b4637b8ecf8f661b8a766c58917d53b2e0dc818a9d9306e40a44ec783722fd2762c1b917613b0e18182f31d8304dc0e74ebf87f207ac28d85749d7b13dc27a834906fd) (ReplayFast.packedGroup 6 0x1f2c37f503b868640e639486d8a06f3eac09d50358ed613f2346c68d07261224817841aa0670dfc0078386a06318c43dcc4891e21188631087b90e8140be21a8ee8a05b122420dc30f083540ae7df8344a053009c04c502786a23f067e08342a04b3efc18c502387420e3a7d4c1191f5140860068fa2a02f1a0c3409016862b0d4418a501f8d0a1a042ed85d9203b08bc21a8ff48d5b1c3c3564f559eaa0522355c75b0d55043e08780ca95771a143418ac30c1a2aea182c30509ee0c0c05f800d0179285628c8a14a037178c2e650198d061a0424e86308f3f1e143cf47b78f0a1eda5a7c4a3169d405e251863094271a145094a279db23d0a509ca25144e145c5095015868e404e39486f6a023065c0c4500f87523c52806c029019d402e09f8fab89fa3eac36b50098db604ea578c30305fe05e2515c6850d02018c578851914552a86343868300c62bac3078aa08eaf0d1c2ac90010e551236246865d0eae1d9c3e750078b0e18f427e861f1e921dba802c6e90291400e01b89169f7b3ef439550018f3a1e0a7fec7b10dae04ea3dac58b0ca21ed25c0c4f717013b7e38e831c8f6b188476f87b49e8b1dbc7a24ab99fe60c1427b83031ff9043e7f9830505f6043a512c6870d0a2ae4574851d14493ef63ce87830ab52b1621785b2946b1a1c34286831f79285e342868100c6285c51a851b15891eee08c80d08dfb1bf4310870f0f753ffe03180490a8229123b8c77109f93ff601280c09ff73ca40a34ff98c1e183479e4a358d0a1a0450b8a349fef19442ad47818f661e027facf3702913fbe6018bf115162f223bac77509f93f863b684fc9f9710d41a34fbd95e628bc28e8abe8c33186c30a80488c2718643098048954b15045524b7387522dca54dcaa90a8a2a6a7cbc58b1db93e1e2a18a9a9e270d4418c4a5f9492186c52f4a69949a183c5344ee7875e2cea5b4c4fd1dce0d0a5a8cab514aa150c5584af980320794026869295c7136422d43858822080405f4383870613cc1c24add855e192a563c3ff1f0d2a2600681089503101c27d45758cfe15d2539c40f017928de098810e9393003c2878f12935711d426b840109f51ace27486b3022d1d66233831306c11b5608a848f0eb21b523c8c46501ad04160948297009a0412375c6eb028d1cde1df83348e171a1c34283690e151ade35b871b0e6d012602486830d020bfc17d8b69045a2d4410f8a888d6b1e443b386b492ff07b41fe80a08d831eb43b386c101b304ac06c40499e361a0c3408049134629ca024c6810d0601242d88a890a1a27244d5851112fa25fc18282fb146e2a045634a378d061a043428af909ee13d418182ff03020e2451b8a1715c52b1e4e4850d1356063428884f715ba0ef402080730d061a043428af900c63e5c563851716c93e5e28686830d021a1457c80630062012451b85b10a322a24571c13917312b76341868100c6151456e49c98a223ef47cb89c693571a0c340868515f2018c18182ff1f423fcc0068ac7139206047e540498d061a1428685110d022be403184f709ea268c539804906fe2b1c28b8fc880930124341868112fe3f82024c50d0a221a0c340868515f2018c27b84f5085e2b8c5b285170a322b1c51b837f071200cc0188015139226ac0f6806307fa1a0c340868515f2096c234804900961a4a7edc50d0a153f260cb8b9880933ef4024830b1f92271a7e6c45101993f267cb86850d060bfc17d8fb300160cb411185b69f670bfc17d82231fb53ebe185800f06d60cda7cbc4f707852a2e2888a8a9f2b04ac12d847101ae3fbc2f64edb8f8a1b1e3b386c697030cb41e149ff86163b6a024c30305f606a402446998d321b524f6c27917010126024804509ee27b2024c9ff1f7a01241cc89c69423018c3428681155e14645084f1f8a22142a57bcbb3046a2fe257acb7515db0ebc59040db8252036a573c4690252096c06dc0db0d8a0402537c29b097e190c7dd85e880c7018c343868106060bfc17d82f3035a29bc57381971ec52b9e340868700c60bec18181ad033629ba4ffc4f706060bec02381a913db0efc4e3cfc9148925de12a812908e2035a031c6830d021a1c57b868515ea012c03189c7025611c412d89ed060a0bec08586810d0e27fc4ba89771f452aae34286810bb52a2e34286831e3d1c4e17580d90e261af63d486bc946313dc1828303012602fa4ffc30305fe0bec00689ff146206042868223151527fe34186810d0e2bdc3428af505fe0bec4ff4a31801a018c34386851f9a3e84286853093db27b425f8a310d8a035a543c71305d527fe1168faf150d1c2e287852e8d973e5c175469b8d0e13dc7bd469382561a4a34bc6bd0f521ac215fc12b0f5a1a5c7d940639fe6012c343868112ea25dc182800b007a00fc020870b1f2a27b44ff8ff5057e018c0638ae709961a0c340868715ee0a6c25f81290cee0bec17981030d861b1c34d86970d961f1408a8643057218241418aaa857f1a0c340868715ee0a6c25f81290cee13bc15f81030d861b1c34d86970d961f1408a8643098e18242558aec8e1b1f2c3864ff58d021a1c3418af70d0a2bd417f82fb0b22165c1138a869fe713d418282ff001a038a385c30505f61c2a7b9cf7302053fc612d85e901b63fbe3d68fed8ece1b025d6cfed175a0d44763cec717652eb65d681b917a5)) (q (ReplayFast.packedGroup 6 0x1cf41c783a1075e32dc00886e30a1e0da419b43678dae383470883671f0a381a82dc4a108313e161d4838f0e723bec82d851f88a20d2a1b3ce0d170a2e0c29c8f851c1e3b7439e8ee10eee1db465780111fc21dcc1b3851f071d428e22484fa8a3f2e0c5c283a10a8a1dac1a6851f0bc6384c288842906751dae1ee90a286cf38345c28b830a723b7439e8ee10eee1db4657801103120e3c13983a10ed6199c851836706ca13ea851c335084a0f2c27d4f858a1e0da48358003067210941e58f84a05b3c4481683469cd341b473450a1868e427e1c9902d886a40b284ec5330a5e09b43014dc58942371284dc77d2069397e287833b0852397a84cc15b182d425e3c88418a12b124c27d43018e7a0e4a17cc011001e04ec662815f181904d618082f9026204d40d2807ca12711d420b5091869a0d0a811d023066d423e0088336a11b144419b508b8852105a0b7c16f029d422608380f2a10714bc724c4030afd2e7e76e8fe11dc21cf43bb879b030e06240d7827302a608bc2e7864f0aa6420c1c94b9d9c922e745cf8160a10f1cb41a250858a721ea2841c4890c6a18ec2a550818ade148a83fc16b029d419683280f4a0fb1aac37d507b86960d345374e9d83e607422abc56f1fc213f476e87811e163b843bb85570722062c2a4864f091209cc31d863482c33f8476e87730f023b843bb81608cb31a3c0c345e78c9e18d224dcedd1dc2061c7f08781075b15142ac436180863ea408c849b013210141f241bd82b204ea0dac1bf030d06660078e9c83230e841d78337002232ba0b0c56f036a06f40c88199075a05820dec1bd0cb2155a0dac56f0312061c2a5854d056e06d425d828f02c30e9438c87610bce1bcc28f852102c20d8283cc7a70f9941de785838ea0eb06dc0a4507386d20d2a548ca910689395e83883471cad397e8368e5ea0e30ea44ee4fc58e3a3f12837c4770c0541b610f813ea0d70c24287850a9dfb3bf41c75069848a419e13080cca0cb04c427d50639dba06dc77081868edb066c1d7876d09120e42830c1b7030d417e3ce865ea0bb0d641a2476d8312153c139876ca0b70d347e25059845e05540a850578742151419b834d0a4531061ad8c40a0ab14047d150538bc6167a828c27d20913c16782838ea09f010c826c1190131412e3c6857484fb09ec13e50498a7218e431b86690c8a0c1a823c3af13b9411620580be84fb09f41835043855e28da3d2c7a50f7e190a820c1971f2940fe10c85b88f67065c3d9503d8a8a0e3a7f8c153029e08bc2e7864f0ad6100c7cdc1ff0b053e560af813a9eef065c7b2cedd1dc2061c0d790351e3a053c7aec15502753cfe0aa814e9e4300fc7904f1f839a053a787c15302a206bc0aa818715f33cb409d4ae78dba1bec3d94a6f9e1e0e3a3e5c7210eee153a3e0c68f0f6704ec0c38155035e053a3d8c03f00220c2400547a986123c7a3cec7650f9d1e661c7834d07420cda3cac3af071d1dae3b5879189120e4a36ac1270da91e3e0948f5c8f0b0fec57c473786121cda3bfc67b14dd1d9e33e8ff08eb712e457347598cfa3e523a7c3f30eb11c6e09587908bdb19f42f645eb8cfa17aa081c12902050406094810081ff04a407f465d8cf2197232fc6790cbd196e33c865a813f04b404f45e98cfa17a2052c12d0149028609680a081af04ac06b40d582560352321c67b0c851c0e38d87028d931c6c36447358ece1d3a387c7670e691b4e3b386d28e131c3c38446a58e1e1a92350c75b0d411c063c787008e9b1ea43a647318f521cc23a9c7c10ea51d463e587508ef31e143cc47778f3a1dfa3b9c7b30ef11a7e3d9869e8ed31ec43ca47638f621dda27ec77309f913a63b484e88ec31d8c274475f8ec213a23aec75f09d11c5e3ae84e885d71c5c17547158e2a0baa246c67b098a1834258848c9d7f0c2479f4113824e044a08ac1270229028e09680a2822f049c08b4a8982622a22563c4d1158d2b763418adc94e704d4539497f825a25fa18fc47b063d3ad60978f9a9d3b0c247b240c1826a030205dc135017502e609a80b8817f04d405f410b8262042a19bc309066d02f609a80bc821304c4084410d826204322c0c6870b0115fe343857e8afb1a1c2be433586120cd219dc3090675105e1878416882b0c3c20a4e358cfe3afa199c30906650d2e185834a88330c3c20c40e38266038a0a7c137029d0e7e186839e8c9b1a0c32646078d0a181a0a8c13702a1054e09b8152829b04dc0a646758d0219d2302c6850c09180e34286028c031a1430045ff8d0a17fa091c12f024519ce34086728ce31a04338466f8d0219ba325c6830c95192634186488c8f1a0c3234385826a0e124e4c30913911bbe3d486ee8edb18ec31b471985d613a47bb87188e831b8c71a8e9d032e1d0475a47118e220baa3a0c20920151be6175871b0e311b8e11a86d70df213f43b687b30dc63ad46dd814904e613f43b9875b0e8206dc681839309123ea23b7c03d014e01da3b5c5390c711be671f86d7832e13f43b7876b0f3a1ec437c86d70312082409f4ed582b6051a75ac23509fa1db43b787b30f3a1b8c37c8147029206247a1815d02b606bc6818c531b76010c0cd8119196e029c04c47838b1a163c75a43ef89fa3b543c143e9837234520ebc3ef09da0fa20e9c1d305e2075a7e2c3a906312c365868fc48dff) (ReplayFast.packedGroup 6 0x2fec3288bf89cd30a3c7ac4e5f9f6a04ea72bcf03071d38fe1848e1d826e3c82706c1b91dad3716305860d1e21343e5ee8bcd06a22ef2662c18b04e618ca660cbd917960d445fd46178e7a182c76e46118c22185c0244cbf8d061a0418c87210e461cf427e83910b0e12243188c0097530c0c17f82fb05e62cd4596835116512e7e0ca903696130d445844b159f7e0d0a584d02506852c16053814f16122c145c2815d17312c265cf8b1502b62c225cfc15902be2eca54ac30315292e762b48674972b098c3024b9389d611fc23c8f8a9717025c5c4c2d502452e1e0088338970715bc84d854c96ef178c2904b55869a14ca5a9c2cf166709841224b3183363ee2592c2cd04fd2c1e21a8799883a105a3c8c435083a10523c4c4350edb128420d476b8806160a3a0c29d04fd19661d490a48caf160c17b864c8bcf0c3c7d145e5861e3e7a2abcb3316620c1a2aacb7916ee0c1a24dc4090b05124e0fd857e875b3b7427e873d0e5a1d0219fc0cb08f2116a17cc353188906467b6865e80ab066c02a41618cb21d0a09acedd0e7a0e3c09a84fd0e5a3b7439e8161067e0be41d490a11c3104d609a8edd20021cf477083ad1dba1cf41c783af026a06fc0c8813709fa1cb476e873d02c20cfc17c84931d7e42846594493a14234020c8c1351dba400439e8ee103220eb60c38365875a0e3a0c8c13509fa1cb476e873d02c20cfc17c81b9214238220b0c161026a05ae76e873d09360e3a0b0cedd0e7a0e3c09a8191035e053c0aa816b067e0be41d48b8b17122e345c3849307523f843b98edd20020cf42b790810a4211b40b086570aa905ae76e873d071e04d476e8ee106ca3b7439e838f0b7a0cfc0c881351dba1cf40d7814f02a605540df8fe10ee64004188833d05f215441d7816b0a2a15bc840852108da178c1c985550912195c20c8429173905ae09b85570a1e0da483990ad082604dc20c841b084a10a41a490b90aae143c0b590828aaf341475f8cb883233b7439e838f032204d476e90011dc20be41d48e0703720eb40c3449380fa387a0c8cedd0e7a0e3c09a8edd1dc206441b2c18720020eb20c8c1351dba1cf419f82f9037206fc67e838f17062e141d78caf1d7e140c2498191084a0d9219fc2f9026a0cfc2ab8e288b5b1a3c3c44557a0e2387476e84fd0e7a4004396838f075e32dc00890b11c7e15bc2ac81b9037e383468183e9826e3afa19fc2f9216604d476e90010e7a3b8417c833f030e066c65b801120463e0c71f433f862204d47f0879b0ee63b7439e82f9067e383419e8b93172a06bc0a7815302aa08bc1f48435173e17342e7819b0cae32dc1c78011204638fc2f2816087d341cc1a58e3f069a420219fc2f921660be409a81b91db2061c0cd8cb71fc23b3c19f8d031d7e06e476c8187033632dc0088fe10ee63b7439e8503204638fc2ab9057074205747d78c52867f08d479142f9826a16b417c8f77067e3b7439e81971dc2061c1c783a9037213f43968dc5083610d472b433f9dba1cf40cb87771dc2061c1c783a9075e06fc0dc818904e640d478e876d1a1e32fc19f8e5917562ea403e433f832e15bc820854b18ba18ec1f442f98b5a04d43b58edd0e7a1ddc80084fd0e5a40d478e81971dc2061c0c482731eca065c1c783af074206e417c90a11982004472f42f9832e0e3c1d783a1037e06e417c833f0ade152c31d83930aaa12242f343e99dea1e4431b433f9cba33141f48ebf0a060cfc19b476b8b5a04d476e873d032e3b840c3838f075e0e840df81b9206a3c743b5876da13e2e7a3b5c76b2046004464f476b832e0be43b590410eda109466f8b5516a60f34851476d882e1e6419a843d16122c1c1b2c36521451dae84b84291cd116b609a8edd0e7a065c7708187037e06e40c48f7704e6344c1c984891f52371a0ccc379033104d609a90b51ab101f6228834b080201f21b3c00d017904d609a90af216a0cae27e872d205a354209ac367215e42d476e84fd0e7a1c8c09a832b079616b420e8eed212916b620c90bf09123c22195c367215e04dc18785390a1604d42898fe10f363b7439e8ee1216e16b43c88637083609cc21a818b035e3fc209ac367215e04dc18785390a163b74770873d0eee1db485a9097084a0cac19883250f221dac09a8b24a12b0f2c29c813720d62e245c6845100fb0d2c20d836d212901e603e800100f142fe5c48b8d0832105c21e9094a17b18e431882a30c9942ee006803aa173098c30146d78dae01d285bc451082d42d67bb83668ed70f2c29c876b1f3a1a0c31850af86ce3ddc72090af216741c470e50af86123b74770873d0eee1db465b8011215d42c62878740a047143c1b49022a15f04dc7d18dba8d171a2c36d479986d60e3c00783a10669124e00183390676106420b847509251d063cc834286cf41c43a0868d06cd42b620c833309120e841c846d7855606921b3c3670dae3542854c44d08351d0676e87770e7a3b8436b8e411c3a1db43a08cb68edb14e43b647418dae42a41b38e2916d2004476e873d07161d041a6850f204542ae3968342a1531b5c6a650a787523b7427e873d0e4642961c884892149124e2498a80867f0d3484f833e86cf41c41b350a588321b8e20e831c86cf0d9c36b86e2a1474254851841a8dc71b8c76e873d072612244ff4f85898e1b52371ce1d1dba))) (q (q (ReplayFast.packedGroup 6 0x10d4113836119822f644f38ec314262e1c1d08f0486c33bdc1b0462f8f463dac32e43618a921a0434285d90bb6194c28a85170a3a27941a6868309ea3b3412180c7019216cc31f869b06c20c24217436189ea0c0c179850b0a7218bc0e8836113d21ec421749e989ee0c0c17d83bf017a27a400089f9946e03ca4f4c34d066e400a34dc51515e2284a31fc6830d0213bc17d863e844f1a0434285d9069a343c4f38bdb0d0e1a0c5458413044e2f842cb8aea8ca7145c03185490b7e1a1434086531fba2f8a329c5490a2e018c2df859d069a3f7c603869b0ca52796343830305fe04dc0bc88a08d370e4c3a1868f0d061a0434d863504e606244d3c19717451a6e1a5841317e1194e03185bf0d0e1a1434184f713ce16cc1de8fd51806164c56b463f894e3d6c31a45498a2e18fc81a84fd0efa3c2c2a483930a2a0d3451a83a1170e1a1c3418aeb1a1e2ef41898adf0696104c5ed463f8a3a18fc2a38f110eea1b7c09d8b908c832f941d48bca8c7f3c5428b834d09ee18fc1de89e714521a1434085910bc6165c5f185d917b6089e34382ff05f6104c1138a848c7f147428b834d0a2a1a1c342868315a228745c38d0f06962f6c77c84130b66283c5f1459d8d0a1a0c304859d00c61a6c307860d0c1618fc320863d0ca6269c4f289e91e2a16cc5f049e98d0e13dc1de90351df62b4403186850d02107476185d9159a170c18e8bc893cb27945458f1517b5279e27b8339066600441df49e59e2a2f824d3c0630d0e1a1427b84ef15d22a9c56a84ab01da03c41df89e913f6012c16384cd02061cde39b86c28ca71a6c2ce80630c1e182434386850ca62ab455346538a2a0d342ce83a10d36151c28e89e70ca6018c6e28bbc8ca714541a6859d07421a6c2a3851d13ce018c4d386531faa18f4342868309ea0ea46878be11df22b124d3c515069a16741d0869b0a8e14744f389eb13f211b41f9863f0cee1d744d38f4f13c927e657d83a915f927ae5b98b7493cf1a1c19b8a0b170e28124f2c609069a1674031869b0c1a18fc320851d13ce18f428a86850d0627941d48d0f17c216cc761834a93cb018c34386850d061a045de8bc7075e16cc0818ec30bb227942e18fd493cf0e8428a86871426279c5c3810307660ebc5de49a78d3618fc236867707e61c5c7f287650c7a1674031860d0c1e269c34d859d00c6183434389eb01ce03b44fc82c7022927ae28e83a10d3618f42ce80630c1a183c304834d0a2a1a1c3428683140e2a845c38fd50b862a7c76185b3153a0c4c5e349a78f5a1f3c03186090d0e13bc2de85e905ba09543308551134e1294076830f124a3de24d3c68705fe0bec1118a848d37167403186090d0e1a14341867709de2bcc236869b094a2bac3088619098a2de481a8aa90efa15242a583f3095e2a3c4f580e7134e27f2547c129052e014c7b949a7824e0b1c7f147379fca045234dc6830d0e16744b98515069a28d439b860909ee0c0c17d82f3134e2aa4141851f1fd22abc0d483bf14da1a6c56b451f869a147a4d3c6830d0e16743048515069a28d439b84ef0c26186481a8aeb0efa12ac2a4854b0a3e0d3451a851506060bfc0c0869b8d0e1a0c4b98aaf0d3617940078d0f075e2ea234dc6830d0a1a1c579806309ee0c0c179869b017a073c4d3814b00a22a3c2e28b38955f00342f347378d061a1c304834d0d0a1a0477c85d9155a2aa4309861915d63b0c39b8f111a1d2ab617d82f3050116762ce8aad0a2e150c57786090d0a1a0417d82f30c26182c1408aae955b167428b834d0a2a1a1434184f7216e2b842a28adb077a1cdc27b86830d0a2b6c1de8311155a3b644ee4aad8c121a14341868105f60bcc55685d8970f1a4419b4aef8eea3b74347873d1e452b863418685134629c22cec5170c120d3428a86850d0613dc17d82f30b3a343c5de83bd06962e1c56d831315c22ab67618aef0c320a045564b878d0a150c2a089a314c5167686490cb0a2e0d3428a90b70ee21de439b841d0b3a28a2348c30305fe1a4239bcb870e6d432e2c38a28a19318f451450c7846a3fd2862c279031542fe3418681217d3cee79d838ea1871a5436850c182b6051285fc6310c6612241398f3ca16f0d343428683146a146c28b8a32a16b05e401c50b38b0a2fe477c8be6a0672f8c5f08fef8b0a13f27a0c4f709ea40ca761c4ef08261292662c15b02762a8e7a0814494573b747708cc482c305841c74a2997b62a2c5f04a0f8bc62f82504ca09141d284618182f3026e3b0c1f081d0941f284430c8a2a94131a1c3428683141218643068aa9155a14645074a098d062a8455185191452183c5044aa38d0a1a0c577860f15453b662c38fee830b3b640c24fef8b163fba5e9cbf506a22f4a858c30305e607441ed81cea15f16447664b4f8d061a045a750ad86a22da2852c21f2015428e27a90a18866105a84fd09f18051bf637e818aa13f3be45f54b4f969e18c284acbc921073be45e0501b8b0a406a839c5892069415e8168c04a06f22844538553110540b62c28f6ca04b06e40a250238b1a3db257ccaf903113d9609d86dd1eca1b6a55cc11900863e7c0658ab901313fc602180f300ca02627dfc71d063529ee53d86fa9edb301c77c8bf29ecb3c2c7708f23872618640c4473789ee0c0c17f86910e6d3c261ca84a49e072db43288b6a9deb) (ReplayFast.packedGroup 6 0xe74005849f09ee13d427782f3214614344e083d50696048c1c4802b0199270628685910a06140420d839d0d021a142ec800b072a127c27f90190d0e0c0c17f82fb05e63d0414181a513da27040bc8245019e3fcc4fe8a41149e291c500851b15ed270617d8303034a140c280800b1e82042c34384f709de0bcc4e08f7b02460c144ec49c185f60c0c0d2810b0a061404005868709de27045c5809313b3034403c814b13fa28045278a470a362dea4e0c2fb0606069428185010d0a0bfc0a78181152a005401489fd138e276452589c114a2291c09484610b861d9a4f2c0190d25194e5ff8ef917d10d8677c843082ff05fc1b089e50ca6148428a84f709de0f9c4f483a11cad27a601e801109ee13d418182fb066e281c1c3417f93ca0d84008854902fe194c28a84f709ea13bc50783a1066e0e1c1f3803d13d2029c5ec80770b0e06345774a0f8a9205fc329838f0e7a27a47a28bd893d31a1c34089c286c315240bf86530a421a1c34084f7077e283c59689e9075e066c29c836102c1283e72b86870d020ebc50789c31675283e2c389fd15dd27ee18182fb03521a0c4fe8a6493d30c0c17d81a90d062cb45ec819b075e18f4532417f8ca605fc29089e90a2a13dc27a89fb070e3d04329817f07420ebc59b84f709de0c0c17d83e7007a281e0538a05834a01da4fdc17f13ca194c29089e907420ebc19b8011166d27a672b8bd493cb194c0bf85210a2a1a1427b84f5077a0dfc4f2843513d22f1c1d48a451566170c7d28c0293d313dc1de84f50a2a0dfc342868113f627a431a85850bb23f5231ac6830d023b747888ee10912062413986190c6a19024f2c52109ee0ef427a851506fe05fc32989e513f60ea45dd8589152127a6343868313d127ee18182fb0c7d279627a84f70a2a0dfc18182fb178e0ea431fc9e70c7d05fe29085150d0e1a0c27b84f502fe279454583bd06fe279c4f4c5450a8e2afa4f3c6870d062ac42a18ab493cb05fc4edc197172d270e29c90bf06c306bc2b5417f82fe1a0c32986811dba2bbc770873d03120e4c13984890c6a277434d864082ff145427b84f509de05fc1bf83091f66142c2c783610d3505fe290868706060bec0bf81a514ad05fe290868313860c0c17d856f02fe069452d417f93b60c0c17d860b0a8205fc31fc1a514a905fe34286830b661a0427b83bf077a0cb41848fb30a1618fc2ec817f180d18fe545830909ea13bc22d869b15563e8c31f49db8d0e1a1434184f709ea13bc2de85c90b7e2adc55e8ac308b6150454583bd1565270e340830305f6069452e49a18a3229624cdc6850d022b02329c52109ee13bc32983e48f3706bc0dc814f175d194e5e6865317ca0d0c394858f1fc1194e29c879a8a431a1c34085210ca614e42b581af217e1e6e3978bda8ca7147c2a4459d8b1a04d2290c51f0b3a0d3428a8be5198217344ee858913d1147e2ce834d0a3e2f942e685211df2301c2c689dc8b9b2f941d08641211e3b9a290c59d17e6147e1ae851f17d2147c01385210b1a3f7c5f845218ade3b747f090010ee63e0c29081af02aa053c76245678ade3b747f090010ee61e6c1a58f830a4210d40d781550b9a053c0a18135175d0d7618585390ace089e09b850a82ff14e45ff4027804e194c28b8063044e131428e859d0a2a19dc18182ff13362c048118bb5134205fc58c90b709620d724d0cbe50eba27724cdc4890d061a0431a8fdf0a2a0bec179827f13ca0bfc1798245061613dc277830305e6159c1f581d115711d761d08faf0c810d763ba8f3908da14741ae87651e4e051c3e782c513f5159e343868106060bcc1f08539039e15aa1d2c30305fe0bec17981971749009e28b8063044e1314236851d0b3a1454343867709ee13bc18182ff05f6009c0c081a5216e053c50284b1053228c44fe899b009604b41fd81e50eba13a43b287bf16161f3c32180a10bc601fc32d855107d5009e4f3834d0a2a145c28e89e50ca60c2c0318227098a11b42ce86870d061a0433b84f709de0c0c17f82fb05e606942b3814f004e00dc4d080a707d615442b5853917ca2c045d28b4b032e29b451e89c309620b140d9825b0cbe1f3c3e887650df20e9473449a1860613dc04680bc804f0bec18181a500c6131423686870d0619dc0068027146e27f44d08a6d147a270c4ed812d07f6077c25882c504b60a6c38c45678a2e147417d8303034a279c0318227098a11b42ce86870d0619dc27b8567001a0efc4fe8a6d140a270c53084b1029604ac1f9876514861f3c16089fb8b8a19722b3c9e7069a145428b851d13ca194c18584f709de00dc04983eb0ace142a4f3c5150a2e14744f28653061627ec0a881530052002c4f3850a93fb065c0cd8b2693f70d3432980c70695279e27b84ef0ace02541f546538d0a1a0c78c89fb0d021a0c11384890ca618c429c86850bb618d41398515069a13d44fe8ecd04861dd43478a070862279a503cbad031527f677b865293f7194c28a859d069a1a143408be519822f641ac8b19001e0cdc1d085d9086a3c12329c59d0a2a194c6608c070bc627a6602869b95162fca329c683044e122434086310a72152627b84ef07c9089e28a85170a3a2794031859d09ee13bc2a485bf0ca6089c6038bd706a22f24184850b06c314e41f242278ca6145428b851d0b3a0d3434286810bb2)) (q (ReplayFast.packedGroup 6 0x1a1c342868309ee13bc29b809515b628cc53f8ac307d60ef4197809300723f4c4d440958d0e1a1429b8063009226741b085530056140c280868309ee13bc1af8ab514ee0ef4197809507d50d7e4ce83610ade2bfc03180490aa615c44ec833d005619dc236835f0e1e1bcc3d685670a222fdc8598edd13821cf45fd838d0caa122c3b0456780561a0c27b83bd0a26287c2c882590bd90d7e34184f709de0d7c1b18311077a29e450f83eb0126006c4d2436180c6276419e802b0d0e1a14341868109ee13bc5798a2f07d6096403f85670b7a17641a48537157e28d42368bdd0bd61eac37985b106c22b5a2d8c3f307520d7a2b3c4f7005613bc341868700c60fac3428af3009227642b385110a1a0ef456b8fd50b862b942f18ebd075228d45e1456780fe00ac343868306060bec1b08ad70b62159c02583af035a2e440d08a6c8b631a0c342868715e6012401585131faa14dc2e1834915c9159e03f86830d0e28bc3428af30092140c287856706d60d245728a070b862e8c0af8b168acf143c2818a350e410d86015850309ee0efc1de83210096143c51a8a0680c727644ce802b0d0e1a1427b8361077a159c2d885130a6e268403189db13ce2b541a48acd0b86300c31e85931416301a4f3c02b07523f545e386510b0a282c32049db8d0a1a041a485d89343150c2a084f7005626822d8c99d0b62159c2a1854109ee00ac1b089a1877a29143cdc55302c116c6286856709ee00ac1b083bd13b21a1c342868106060bec2d8879b0bb23be484183a9034a2f9c56a8a1d14c214741a489e68f371a0434184ff0c6212242b384f700560d841de879b1faa1634505479b80c61a1c3428ad5143a0e3439c873d1df63b742df8bf913422f222d8c0630a1a159c27b802b06c20ef44ec899d0d0e1a143cd8ef50b6200ac328860b0c1a3f5478a479b80c6143427b802b077a1a1c2778ef9094a1e6c5e18bfb07521834568479b805613bc77c84a50d021a142ec806309ee0ef4343879b0c1a16c65e58641174e2b5450e85b11343147418c456793b228342b3479b869228922b3c02b17c6159c2f1c50d0b1a26740158bdd1dba40043cd8f828acf00ac5c88361177a276434386850a262f84819853713d21c8c1a689db0a8e0c621b0c9d90056267434386850a1e14444d0836117222f745f0863d17ca27a45068be30bc628b44f78566941b00ac77c8bda86c32684031851113b2267427f86830d020d845d08a0d180a18c4319848904e6065c53d8188941b194484f4361933a276428785111342283431e8a0f205a2e9c76e903520021d8c7c181af0d0e1a1427a814f176a056c5168b770b2a301c1b08a22941f144427f86830d0218c450784a11d9a282a507c6810d0613fc7994a0d97ee18f48598bfb14171a0434184ff20612686288850f13b200ac4ce84ff0d061a042b7854117ba2fdc31e90b313422fea503cb470e433afc59a45b184b2164439087230eee13f42a6860b0b7e0a6409c8a830b622b2425b84690c863eec2f44a0180562ef44ec84f5083a10b418d8ef90e4640ca4f7c02b0a1e0dac5ee815f161d27a62c28bdb1df22f8a4edc775206a1b7c77d813f0b360c6a4ecc02b0a910fbe7fb858b07dd025604a800a93831a0434184ff134318c42448f14933b2e6c0cb899d17362684600863f17ea00ac5ef8a8d0f7228224d0c6810c7e13fc341863304e6194e0cb8fb88c7f00ac5ef84f70b122ff42888bc5077a0ea431f858d0ca518fe5e284f709ea0c0c17d837f17a618fa4cec02b17be13fc34386850a1e143429b8bc517fa0d341d48cbe922f140c82a46d5a136153a348c51b02750ca62b58ef28057268c348802b09fe0ca45f483d30d021a1c2b581af0daa42bc4ed8ed68dab2f3c34184f709ea1b545f585150a220dfc5e08b9706a2065c52d469180560ca45f483d3179e1a1427b84f506060bec48b86d517d6145428881a506fe2f045cb869106a2065c2a089a11389245e01584ff06522fa434386810ad606bc341863d215e28ac5f94691979e1a1c27b84f50daa2fac28a851106fe2f045cb8351032e295a194c02b13b60ca4015869100c601242b7863d0dab2f9c2868bea8d2300ac19486d50d22245c5f3856f172e3b7481a90011e3a156409d81af02aa056c0a78bb0922f00ac19486d50d2214345f590a5172d1a462c3860b17d6152c28686908dab0ca42c7909a8d2315bc5f3439d80c615040244399a06a2e0c3be8bf90a9e143431e8c02865300ac1948b78871316345f8432980562fcc27f9016863f05643754305808e127c1cf406f831641f4043402b89fe406428185010d0e1a0c27b84ef05f60bcc0158451050201bc0058047008a01041cc839d13da3dec0918f89138e27f45248a53149a27bc25d84c50c1a0b1c36a406f8056114417d82f309fe406422982810a061404343868309ea0004194830508260e7c5c08a0d063e01bc03680f9086627b42868917152e2a642a18a46860b0bec17984ff20320a0434386830606106424f839513da06941828a4f14921504529430585f60c0c0d2868313fa042c03c830507b62d9c1988f0300c50cc62a28f8686530bec17984ff20320a0434384f70606143c198801106521a44505800f083203044fe849f13da291c527899d1fa62802015c5030a02106c20b839d00160cc428185010836) (ReplayFast.packedGroup 6 0x2d7418083a917810c063048b5d155a2a840318ef90752151476c8aee82ff018c188839d06023be476c83a504e605fa1d2c303073a0e841d282fb03521a0c5508567138d0e96031802b073a0e847d78301021e1824341830305fe00445568a0915423df42f389ed15490e765ae858f1e290c061ce8b5d06060bfc17d82f3075e155c180858f02ff05fc76e43018d060c0c17f82fb05e6183c2aa896d0f6105fe7a48ee10312151c30f410f96ba182434182fb05e6043c1c7839316f60e741d483af0c3218345e18b3517ce00442f382811251043e5f3873d00c63be47cb8bf880c7043c17d8303034a018c0a0802b02fe2d74343868509ee0bfc03f8593074a14c4297830102ee00541bc83bd06420d7c4fe8a3b133e291453081e10aa60ff42a4c5750d6a028a1d2c59305f60c0c0d2802b02fe3f24031802b02fe15245fd814116ba1a1c34085b11d8e15ac57785070c260e947ac45b1947e05822c9c54900c600ac0bf8b5d035e164c5e88fc917f6058457783a9203e3b622c9c02b0d0e1a142988f3502aa2e3c5ec81971ec91526031802b02fe2d7434386810a9214e42b5872f035e050401586870d0a0c0c17f8be70a6214bc79a8177171e0de40cb8bbb0ae70ea40b0430180561a1c342830305fe14c4297803102ed043e27b84ef07cd018e5ae86870d0213dc27783e51386018c2c986850d0e00ac2b9853102aa13dc27783e716ba2ed409b8b0d174e3afc773830080c7164c01586870d0a15cc297853109ee13bc1f383e506060bec0878137161a073403181a51d7e413c27b83bf0c122d7427782fb05e60a0c25589c715da297a087c573021e2d722c9c57309ee13bc1f38b5d021e00ac09b8b0d1d7e27f22b9c02b02fe2ecc7e4802b02fe13dc27783e507ce3f3c29c8bfb16ba04dc1d282791eb10e965ae83a9075e1c845e1410f80561a1c342852f069a14c40aa830305fe2e140bb819706f2043c5d5439984f23b8a1c6c02b06b90e060cb8f0e80c713dc27a803114ce3afc1c0402b80562d7427f86870d02018c2b581af217e0e341d08398871b13fc340868700c615ac0d790bf071a0e660b0838f074a1d0c347818b0c32184c78a438d89fe1a0434380630ad606bc85f8b6d05f60c0c0d2838d09fe1a1c34080630ad606bc01586850d060e64288850d07520e744f58bc3171a3fe448b81971f4229b4538851714b515c618182ff001a3e840c08a1687330e6428783a916ad0e661c6851307322dc45bf81970b0e2bba2b3c54514d10e6617d8303034a004428884ff0d0e1a04031856b0056140c27b84f509de3e4c518809307ce0dac2f3843106690e3627f86810d0e018c2b581af217e0e341d78b1e871b00ac27b83bf13f60e3401584f7077e291430589dc871b13fc343868100c615ac0d78b3b033605821afc30305fe0bec17983af07522ca2197c197021f0ea44e2406386060bec0d2802b0a0613dc1b08063012b0efc75f83bc80c700ac04a8b91032e2f7c03181550d0e1a14341830305fe043c5ee81810ade0c841978a6d14d60d7c597436189ee13bc1f5435f80560ecc5de83610a222f82190c00d0edd043e01580951722065c03181550a1a2f8409d8f1d13b227a481a409580c6055401584f7012a143c28683bd021e0bec18181a50d0a1a0c5fe8b9b178a0ea40cb8a6506be298a087c0950a1a018c0aa83210752043c5d08197060304ec0b5c38f1e161b72087c3a905f60c0c0d284f70056143c1de830109ee00ac27783eb0a1e0ef452282fb0606069403182f313fa00f40b585530a863d1c0e880970126052c03c810f00ed0c8604a82fb0606069427b802b0a1e0ef428684ef05fe0bcc7b38bc7032e0c041f282ff05f60c0c1798f67032e2f1c01583210c6908b635b836282d713dc015850f077a143417f82fb045a05aa1b0c5930b2e0d221afc5970b2a3b92180c6850d062994531859313b9025604a851106022e6c1af8bc486030d842b7830086c302542888b9906be2f0a180c06306060bfc04a84f7005614441de89a3030213bc17d82f3065e0ea41d7830116510d7e04a84f7005614441de83a90d0a1a0c0cf85b704320d7c031815509fe1a0409e86dd0db63c74785877706c215bc81a838d091218443188bfa86c30cbc0c6854c86bf018c0aa863f17360d267d5813c833f10740cf432f80c60c0c17f818100561a1c27b84ef14c227f4180c00d0ede0faa0cfc3a91dfa3bb20b5c6870d0a1a0c56b8ad50b2e2a0a04ac16b1742018c04a858f02aa13fc341868102d630143188489032e0c04804416b8b120256031802b09ee13bc04a83eb0a06140418182ff05f60bcc4ee83af1ec600f454a4095832e40d478e8f5d00c71a1c342899d06c215bc031853716c9018e1b080950a8a267403180490aa615bc4ec819f07520cbc5e1851117ee42cc0b5432f8752143c2868b8d178e4294190c5852129067e1a68361133a15bc4ec802b17ba143c2868a0117b60d2420b4095933a0d842b789d900561a1c342809517ba143c2868537177a2f841a6831913d21c7204ac99d00c601241b085530ade15cc4ec802b0d0a1a0c340867709ee13bc04a832114f2287c56d83eb0692025c12c85d9159e27dc2e184630992049c1638ba30bd61e8c3d78f6b0df219740cf858f07310c8601584f706420ef204ac063009226741b085530056)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc7e649e98bde16d24f3c63d0b0e1b524edcf0d07211cde39b810093b30a6c32149c78a1a1dbe2f78534835710143b741a7834e0bdc0d549c3807600d423a840f04510d760f881f506b927060f683fd0ae91a5e12d847101b21a5c05149ab861e0c2c4d4c47508b5269e04089a58586045a4d1c3f7096a1d7a4d0c25b0bd1267e23d84730695267616984d90bae19d24cdc7210b02104401c4917847a054a3dac2d909c2048a3cdc40501811dee32585ba8edf07cc04980bc8d0f0b5c343475d85a619c233bc4cf0ced1cbe26d8b888e4310342c0471d839a054a385c459019d1bce1ff83ea8d6f176c2ef84770c0d1a6e26e86728d170d4c18c468789ba2e7230cc26b0195149630c85248d0b13448544683893a106a340c171029d19de23a82f28cab0a84076810a8c8307dc14f81848c7f100c31ac56503ea160230fc3510a460d0c30cc72d0ef5185e239861389ae08a2308c6630bb1182e24e839e8bcf0ea41c745e3807a029c006832100ea1736155810a8b7f024c2b545718baa42e2290c4770c09147e29c8fda89f7114c20b44f784aa165c2f444f589b20b4c2eb867089df121413780e2874b11d424180ce872f003451b438d81c6272421943898d8a035a1b0c4850c0d0d7628085308653140c2984327893a106203ec07b00ea07e405f4027804e01f2183c02720a10c0e013904885f7009c832427d804e09f2179c02715010a1e01389aa850b009c595422b804e3e32114c02709f506160138306821f0a141768286812b08ac17a82288057003406f8316804f009c015853d169d018e809834280931a2c09f402b80922db4013830d00561a0c340830305f60bcc1408063012a142c0d288b11192183c46340958092009c29d8b6680c7018c013830d00561a1c340850b026e42c4194404996da009c186802b0d0e1a0c18182fb05e6043c30c80490a16069414088b1124a150c494404996da043c01380490c1a0e5c7ff404996da043c30c8551012a009c18182f3064e01240e883971e8e06340c24049864e2db408786190d0a1a045608b6d0092194404a89a703090c9e5b68049021e1864343868305f60bcc2a982811551043e5b6810f05ff09e4803410f96da1a14340810f0bb22dac3408027061a00ac3288fff072e0e544b7850a821f0bec01586850d060bfc0878f1716da300c7d887b4821f043c2298bea821f1a1434085db05f60bcc140855100561a0c27783030b66266c0e88ef70192043c19384a913da29d2193c027061a13d417d804701e628dc7d98f21085d043e77b8ec4812b163c5b64063804e14ec779402780c6009c1d089dd16b9018e27b8027077a043c04a80630d36415a013c063012a043c01386410e162fec01585cd069a1d7458c8fff06060bfc5d381810ae20c9c7ca86d91e3a1dcc2929035021e025403185bf1ed90c9e343868306b9009e04a810f00c6408c1b08027064e3eb45e54361812a147c193810f012a0d345e5810f012a018c8118fac864f025408780630e1600ac7d786870d060c0c17f82fb030215c450e8a1f0a8606945014027812a043c01586870d0a0d34013852f17f502560158f1b012a018c5b18451064d0d762a38545145d02560318b5d0d061a0418182fb05e602541ae8507000e14840d28fdf0c660e9413f807b094227f41c488b7075e178a1aec0630616002c1ae803d00862bd4031830b00160d74021838d06060bec01e81a9012a3ffc5ae868716422df40cd879b14c10d76031802b06ba0d822f1cb5d026a2ce204ac06309ee0ef438583bf0d0e1a0c18182ff071a0d8404a89a3007a04dc508852102f20e940398b050b6f22944508543110116c626682c71f1d164e163865e8a3f043c031802b0d0e1a142978ab30a3e2fea2b8cbfb1632057c5d3432780c613d41a58417064e10ca2b3cfe10ee642022abcf6b0cbd155625080f4871b0e3403145218d061a042838630874b1a0c34082fb05e6141c31980ed04fd0e76040816086bf141c31880f10c650c5e0538036812b13dc04a410f96ba0e741d4835f09ee018c087870b077a1a0c18182fb034a0c5c5328197134e3be45cb439d86be043c031870b21290d7e34286870056043c29883030a5e018c1b882ff02ee1c2c2c5835f1eee2e3218bc10f0d0a1a1c015852f16ba0ea431e839d069a1a0c2d9841d1dfa0c5a1cec02b0d0e1a14297834d0a6205545d0819713890d7e0878b5d0b1600ac34386850a5e0d347e2433184b611c42f583018aea0a0e3c687aa82ff05740a2410f821e2d740bf84890602184430c802b0a4218241988edd1fc23b8439e877303120d7c00882831412055481e852286bf05fc27b83bf06060bec0d489c705f613dc1df86190c120bcc30682810d0e1a0c54d433182fe18445ae833106be2772198c4f7077a043c0bf84890602184430c802b0a421824341830305fe3b747f08ee10ee606241ce81550302148c00683310507018c18582fb05e63e8c141439d821e05fc244830100561484304806306161a1c34182fb05e62824141803f00163e842b88abb0c1a285455f43018c120c0c17f82fb05e604dc1408179141105fe0878b5d0c12018c277817f094a3be41ce83010b163c42180c3a116ba018c01583a91faa3b647d79035162e3c748208ba282ff2d7434184f702fe0ef41808391148a185c569430182fe) (ReplayFast.packedGroup 6 0x49c4d680251315187e0ad8b090a8a187a555c25d1555072e0e58916978b134c1144bc3872a12aa5e0c7811fed2eee1458bba977b10442c04bbb84a21c42381c7030fa12ed610080bc97670b3c0fa81849763038c0654baf8c223d447a982630a1e181a5d6c4730c252a6629c8a98975716cc1548222971f2e3c19c4ba992a228345d3c54312992e9609b84770be22e6a5d1c3ab07212e8629a8b9d8a5e07fc7be4b9b8bfa121406780cd17330b441224ad78b6a17741538ad6972f043c14082cd01e92e4626c8638971f0cec33b8418971b140c13282690a692e2e1548224970f0ce45c2c47304512e06281909c96ff0ee419b4b7d836e06fc7314b7b91be22ac2a188e296f304dc0054b7784f2312218fc353063d0f4601f83d096ab14345aa44238972108a2d8c6790b612c661868b1893d314344f44b638a1a2d8a557c137155d08fe023823e95730034053803887a32ae424c83d096eb099c1124b7386163bba5b8c29f04fd2db60ad8e5e96d70c3409b853d1fb52d561b8877c948304dc5204b47968e2bfa015c37d00552bfe3948ecf06862d540a2423f8a7a2bfa110c22101b1072611f81c902a52d9e29a81ff0afd2d9629d850a96c717bc2d9476f82aa1dba5aec1fd017d1bf632886fc96ab05545aa4b5784be09125a7c2d90ce92d2e01d803703fa05e25a3c56d0ab12cee1d58cb8967306fc0c549db875606544ed4b378b1a39922a6c54d02751b2e36585e88ce713643394b35885e2ca2597c21f14cd153e10c854e8efb17bc51e853503fe39222a5c77d0a951e7e2f0903e8b9f1dc43cf85ce965b198408b8b2b8d321f42594c5ef0b712c9e2f785d8964310bc2dc4b1f84f2373257dc5dd15f6176258cc53d0a152c5e2c6858f1b652c566f7858b1be12c3e22c85dc961b0b5c2b4869a8d230ecc0d086909617384c2868e0e8e671ccc1b14ad38e8e2b4a582c197030d1d1e1d490768d931b243a343df87be0f341144b0185e2069257fc4a3073d0f461e8839e95fb0b3c0e74afb85a61a6a57bc2630c0d2bd632686328d831b044ec4af38e860e3a578ce390a1a38da577c19b03112bb66cf8aeb8a1a366a574c6630c712b7e1218f0e94e72b7c81a4769806a29cc01d459f8ed2167a573c1fb0b052b9671a816506461e4a570c3b31e252b7e77d8f1295b716242c78eb295af0974111468b86a61a2a2a7c63b0a9d2b562c78eae95a7065c5734ad18d52021a567c15304be053a566c4470c212b260ad90808d172c543454ac386a231520c0c14f02a6097c0c047778b1a163c72a46db86a60d0a348c4fd1dba40d439187771e3a1a4418c454d8db61532560c58f1a4d1b962ac86e521811d8e0f981848d231a442a6452386a23c7477d876302763c4c2a28522957f11cc2174abd821601ca55dc4d109552ae61e28228956f0ffc1de4aa983f6080403b43d187a22aa255ac073208a01ea152c2a503492ace12183808a9f04fc2a786db8eee1b6a558c4350bb92ab6151827e95570b240c24aa9876e08a2553c5cd00ed0bee54d82fa953b0b2454e4aa58542042a551c6df035e3cfc09e4aa1887a267c20b46139422184a54fc2390c32054254ec2cb02a52a6e27984329533198c3184a9780ea0aac03b4a9584860542549c1f3017d2a4610f8ce880f30a7c03c4a8f8e4a0c720a6c22f02992a3616b8672951719347ad8632950b114c2ee4a838cc6176a540c353063529fe1b684450695167e2f0859e94f71c9c1a2402381a6008a53cc441082d29de1a98fc294eb140c2808a928c2f127430b860a94e311f420b4a6d86e20d2a3bcc459069516863b887751dbe1de436f85a10a8e04fa535c3a91dbd29a61a88fbe94cf09e45314a6584f20622531c1970091108e23584228e2704ac3894a35825628d21c6c47f071916c609385b094c312f454742fb807e0bea3a2c12d0e89268e09689a28607161482940f781ee0c0a3c2c46f0f091d9e0958766866b0ffc19a4a5184a61c6a18bc00d062d27662388a5082fb12fc4ec417b82fa0bf40bd49a188e22682305c53d0c1501c6155807094130b64504436184de0d822b8c4770ae1297e20280bc94bb0c2c113433589e6100419b83350a2210c22e7c58b0b9d1b9680086e494b7090c0a94a5988da145c2f54a5783de073a52ac1e10ae9052e0f882cf0296073a386c2fd0d730bdc111423781b208dc38686b894a7134c3394a5184b617aa3a2c28d03ca1be2211c0d908461d1435d471388e2096c3894a4f82960742526c041073d292e0ca900a841f3b3c10781489493114c20d4a47889e106a2e7c6510b9d291621484188d871d443614a438b1a3b72520c30d1fd528fe2588615092128f628685ef0a5d28ee0df8160946b096c2388f9881ef04c409780f71699164e266859294671e942f641ad809606b22d3c5a70c9928c63af8a2f8e9a10e2516c6950e2928ae2c685891ca12746094812d024e262c01789d094530d445484a2584ce11fc0714a23837e156250fc4690b2a17a250ec0bd217602fa038c071146d285e0fc80c0885710ac1144a1588020d2a509c2a5044528461ff839e941f0dac1a54a0d834e22da505c0011f4d28262708670940f127c20d4a038a7a42f230bc3ff0836185c20c4a01888210524fec4d1073d27ee0d0813a93ef0d340aa853493df1cb484849ed82b22a8c0de49eb825e)) (q (ReplayFast.packedGroup 6 0x4bc5c247c9825e2eca3b4c12f1759184e09786128e1f04bc5e246ff825e2aaa1e8c12f07a10f7e09783de8c2f04bc30b442b825e10aa37ec12f138519de09786768c8304bc3204027825e009a183c12f060d09f6097827c85e704bc1794287825e0a1a378c12f1f3908a60978228830b04bc0c246ed88a2183e09784d1142a2a8411445a98b5211f41b086070476033a294c24302a21774294826d0b5211f430345c980d6285a2afc1190f7614de06684f984c2038a24ac44d092a106a278c44f0ed90ba620e8efe826706dc455402182b200840a3413185d23d0a097c12f16c227ac5ac412f82662d34097813116c203d44f5804709e213e402183e682672d84099849f169904ce099812f019a10d42448f0716b50cb6196841889cf04dc83544e58a321d62271c42909f50e5e2c586fc86c716345144323a0c20ba6768907485cf05dc29942e1836e05120b0c1b902c108e60a881f102a508b60b481c5029d059e23c847f082d05960fe80c0824b0bbc176822281df0b4406740e58bba19c2046c6271411017e264860f0cba1f24321405b885e4234218405988da006c28e822d014500fe1868fc6805f0164061803f005e2f1c0948127107220ec096808d131500be02c803f025204b40938015005e016c4c589d1005a2ed44e589d50a36297c0d581f9139e273402f86ef0f1638d40df819b1635017e17482e702ca059c0db8195163500be02c80c300b200fc094812d024e262c4e8802d016a02cc4e5802f0a2a146c2c189d4805f04a401f812700b204b44c5802d139602cc017883913a2017c006801501ca050457e89cf036e06e45a28b49024a157c077906b168103be0948127107220ec096898b05d20b9c07786ef02ce065c7e889cc824b14cc29b84ff0a1a12142b585d3217103be5a48129024e20e441d84e705c2138c3e6878b14aa27542b089d70cc217248388fd7168503960948127139620e441d84e709ca0ba417381650dda1bc43778f6b0dfe1c3c3c58363067a03947eb81d681cb04a409389cb05d20b84271812d0aa238d44ea85650ac2273c4eb81c30cc2172404180898d523b7202fc129024e00fc02c80c3018e274a02dc0c300b300fc02c812902560224400812d1302200c005805f135e07e402d8a5e80bf04ac094803f1002200c09389ad00b20224005812d13020394207805f017a0bdc0f989b1030626cc0778f5a80bf04a4095803f1002200c09389ad00b20b44810805e81cb04ac094803f1002200c09389ad00b20224005803b029626c40c189b309be3ad2044c129025600340d38991135d0166094812b007e04b44c08127012226b201fc23900b204ac0968323104a049407282a1007e0464044412581ca0bdc191823900b204ac0968a5f104902261918239007e04ac04780891512201a072c03f0ed20c8c11c805905a204ac092880f021a06140728397102520964c88984902703ac1b381f303e200d23b4c23900b200fc17e82f504be204c1cb876890270464086480f81ce0432403c0eb06cf201c42f800a864701640d34239818600fa030c16506461eba02cc03f01860034095812d00b2029c01e87d50fa6002a02cc00d007e0b44095812500c2019c02c80b300d22f3c11c8185020e0abc075880f06ce2de44068afd1025203e0958825101e151c41a4239807e01840598bcf00b2019c00682d1025603ac431800b100e08e40e748639d82217e406881383062042403c80f0306204a075c81b103a002a030c00d007e0b440958125025a2f2c01a89850296261c0c1898901ce017e26f8122807f04ac030812701d6017c01f800d100e201400540eb824e04ac03080eb10be26444db485f8556068a075c12d024e04ac030898305ee07e40f989b71372060c4de839700be049c0958061100e20140754763859e1d8a030c0612086218c012806100be21b40938a3705ee0aac42f89f5008602f45da840b13e615044f8486d80c22642431c061025a049c51b82ab1322263a030c05f007e00344cb805f04c201844c98107024a049c059822b030a0b3c4cc886d0306218a4ccc127007e00348108995030621824c9c03f001a264a030c05f025a049c03387d90fb6408202fc06100be042400680a7132f04b409387d90fb6002a4c8c19703362c8a030c05f007a042202fc9b500c2009402f810900b202cc4c882610456049c4c98183132b21ac436800a9327049c42fc85d10be002a4c8c061021226d40128059016626441308125024e06141678992932326d40308025021202cc02c812705da26444c9c86310c2002a4c8c1cf16be0c3c5bc4061821204b40938993132e0184006805f131e1f6c55e8aa505da0bdc4ca818313222de40e74993825a049c4c98bcd1329264e02f89b5024e04b44c781831322052c4c6826113320a9c5b789929333049c096898f024a2ecc2a2899880bf04b409382ab13761f643ed810d001a017c00549b5825604b40938983136a26ee1558067021926d609681270256260c09289b7179a26f40c189b902960b3c0f989b517aa061415389ba97ab049c09589b704ba26ee4dd8b6f82722dba5e9c2a104fd0d9e05380b306cd2f2e01a825f17950d9e168812309da0d9c0054bb588222ed25e8c2a704452f2e155818503ee2f2a5e7c0e7179b0a847ad4bcb83f200d25e4c4530ed92f1e0958129025a) (ReplayFast.packedGroup 6 0x36047808d989d8b106c3b4c769083132c62648cb0980f13246034ec383fe097c0c2438989720e2275ec6630a7215aa75ac5991a1d018628c806113211c0e3308703038539a626282c10b8a197483c85ea9ccf12fc14d81029ccb0bb417b81d49cc707cc05e4e5185ae19c271cc475045138d6187830d09a612925f8c3fb08de2fc2027c04f18111ad64e086b5131d384e26f84d701993716136818487eb19e42a983f51f2114b60ff852d0e41349e23383131ee11cce28b873314b1343e12a85ec998316943034cbf87923e2a659c41b086128f63128671147a191a293c5270b050e261c481009963170c32e4c818b4a180a555c19715552f1604081df014511a62348bc498bf130c5184c5d80ca268c07184f314c328dc17b80c093470bd451b474f89962982398c9a30e621d3a505ca0b1f3d172620585c880f30a8403c4c4f890a09bc3014c078b961972602c5d120dd263e1fe898e9807065c0cd8cb2980311e41144bff87fe3e025fdc3fb17e3094c4f2444b8896106a142c3ff05092f8630a81888bef06e479e4165880a05920d6c26304de2f3c136826304de17dc40b882317c206b2411c48104d3100411441ad84d2098c2fb88e704de06b4001826d007626122fbc5f7035a140c136826904de208c11483f1080a10042018bd50a662f744c287e511f62fc428d88ea97e307a409b8c650a92050c4664bdd97ce2fec3e94bd983d6078c46148078006001c4034bd797b2205a2b1c56303a1152609b82fd05de3b040e8807f0aa215225eac003006a103c01d4bcd8a0615dc29945ff9cce057c70845f7904617dc13681ad0a06098c1378bd509e6100420185330bfd17de2fb826904da22141318889000609bc17a82ef17ae2f3401d840f04522f743328281040622325eec5f717ae09bc001826d179a00ec207822904c6115c2ef4bcd979a09a41368885035a26125ebc26d179a09a444281ad000609bc01a8984979b09b413788090bfa09bc13180cf104609bc1318bcc904709bc1318477019d17f620284010fba17ee00c8890835b09bc2fe8263179e08a40d6826d05ea0bf420183ff034a17ce44a88a10a8a22020d6cbd70be617ec2fe826904c609bc12382f505fa2f745ea83f1080a1004201882317ce2fc45f387e7120e24440f4846f0a36315409c88af035a1a4a5eec8e7102a2f54202840108062f9c47588fb0a36264a411c3ff080a09bc5ee882297fb104c2dd4bfb8036207a5fccd4d02ba355a5eec26f04da202413488150006001c17a82fd07422f740d2880d00ee04e464e4bf78a8a1fe25fac90f11f2080c4914bf382b63142452c8a5112a15044504bf197e204dc6154bf1846a30ea4c9c13713252fae0ad8c5d06a2317a5f4c15b18552b0e6278ac318992f9e00b801d0fd52f9626c863081ff0a4c07f446b88d611bc4984be3910604e44554be1911200744834bcd979a08a25efc4db08b52f7602581a3146e2034029880097b7024c7604bd99012050c4084bd784de09b42fe8263000600ec01a840f17ab08a45e7c0cf179b136c0654b8f826e097c5c74bcb83fe04dc23c826b045215dc0bc4b57826e2d5a595c115165619725e3c4cb099a25a25e2c59904aa17a25dac2791c092ece06880cd05922cca5d6c13d041a3f825d5c34b088a0f7a5cec70d026e04940e84b9784c22e3e1698244971707c40e74b8788f6424a5c2c34b09ae0f2c1144b53826e03345a980d088931124268841a96df04dc0bd8003000e00b413580df02f208a40fb8b6187fe01da5afc17b11090ede0018007076e101403a4b5b92f225742cc88fe96b3140c04a826717552d362818407081214ba5a4c13702f6140c241826b17392d1609b8d4d1a9e30a46ab835b02ba22421c1c38316822d146268c4f06a22d0a5a2c13716820574703835b168724ec28c893896832284451851711212c8e00180371062207c404851d18aa006c3e94b1b83ee3df2077c0ef02452ba62298a08957b09e46af49c38766270a555c19b19592a860cd8c9c951309e46e14a558ac21a6a50fc197115928360d083af1419285e00a817a93eb087c6d349f3855a27c60fd81a493d7087c6d849d78006001c14f81a700ea07e40d249d5800e2e5a4e9c13703de07424e8c45f0871273e76d817c939b0a7411149cb832e270e65883a9196926f60cb8cac9377046407949b99252249c2ca891e936f00cc7be49b5809a013c45b49b383f6068a4d8c01501b126be09b856503a126b630482809333215c2a3884a8e830b343a046b9888a267c09b834b09020dbc0bd8881132e0e941a58483101a1204462825b06de267c45d845d09e604dc12e80cd05a209142de86b90fc2005c06c8fed0f5a287c4d088c70b222e2a35cc0910d7202fa4cbc13702f6220446288bb0a0622b42dc8599130a356c0af8da69327319411a8c829323096428c85ea931f07b405144f9819a034423f84f8931704640664989832a04fa0b6c0f505420a020b4c16902da06124c3c2af021526166148983843e30e24c0cc81043e3152497c53915d121b61ff8373066d218e26b833707fe203a42fcabb083504be214812e907709e46f8436786ce03ac3ac892686cf20d41b381830eb2231241ac8110eb22382097c12f082d209679b8144902724b4497850a8ddb1bb44ff412f825e2e3a3b1c12f0ec5203e0978b869007))) (q (q (ReplayFast.packedGroup 6 0x35da77acd5513ea056c0a88d66996b160c17b864a9443065c65a4a1b85fa160a2abc6790576155c5dd4a19943212bc25a8a209433286c2568a189de718a43254eef858e19724e7c9cf1ccd3b9e103821100913b9624b88228cef19dc26780110776203a1dac3b504512b860ad8ae09db7011430b4ed989f2105a766caa700e93b1e38686fe9d77416c5b6823e865b14442148333065a0ce2583cb07068929d65058a751f513ae606784ef0bb9398e1a58a15074a08a2539c40514e51dbe286876e9c03163460c4de7899e12aa6edc0cb088e038a6d4c30f1ea105c62798f6e80bb05c402e4da783de06926c9c4d5171102a601e81190152061413e9088815300f40e380a9013136066b381591aa935fe0f1829105d5326e05290c3022929460f9856905ae075237fc29d0dfd1b161498a510d8a0402620c4d107fe08a25bcc4d7101d21b6287800f14da066423984d710da08a21b4c369089e0d2a045c0410c2d01760a7830906f2003c4e4803908162de4045805d1cc52eb617682f7039d2db624f83b9076a011c212822915d6136c5034aeb81f62a4e07a8a75854228da031c063036929ce0498a9293cf10141144187832a061a48bc25d048a0bb411247a186b240ec7ca47978426083457046d982b608167f090351d9e3c741028146847706b411d85dc8b43137c06643998db22eb21b1c58f07310c0e29e8a5c85ff0bfc18183631a8e350469b821f0b42326c3768d3d0b12429c69f804114ea1e6461345a18766068409f86dd0e4629a418e8d3f083a0c9c4f38d4a8a2716342c48e008693245c11e82d501950cae19582f986a20be2195cc411bbd0816102813c86070bfc181832b0a1e350a195c2ff1a750c0e17f83031a6d0c9601d8035081e0dfa181c36305fe351c28a83630a260bfc2c4821f1a820d240aa815f02b634e4613852902a2053c0d786ed0a02003c5bc8d3d1a920cac20b841d064a0c0c01c87970136022c353808519b50cae1178435018e406c01d87a1069a421a17fcaeb05fe11446a983631b2a1624539832b0b42299c6cc45a18b42416a584c19514c91e661a9879909f92bb62c785891d752bae17f832b06c6429c564858d0b1236ba534c72314d12b262298ac909f52b867da813c95b3087c6c54ac98752107420d84891dfd29ce53982ff08a20d8c564821f1b291e6639687230f320d12564c4511aa51e6621a879906350ba620b848905d129ce195820d214e0bfa525c1951f7128a617b82fd04490bfe17f8d9106c628a4838832a8ee70ea453943d18752395a188c3a916110bfe1e8832b06c60bfc6cf8d550b120c4427fc35316d10c4618885030a0230cc81083c3194e08fc1d981a113ce368a17fc04709fe284425183631b46367c24482fe87a31dcc564832b0a0600fc6cd84ff062236140098a7f07a11dce1b185030a0240846cf8ca70b121dcc5258d5495930cac18883630a2a144a531c44506de0d2a514c5891b3d1dce1b187699b3e087c6aa4727837e3b8a2d0c41d0b410cae1958d55065635dc19583630a06367c2c4821f0f62292c653432b88a20cac1b18d950b12354c348c21f0acf065c8054451893e1da420d432b8656114478e856706c641cc6cf456786c640d42c7858d0b1236bc5e48db08a53114c29484fa86570d8c6aa8d5b0b121bb4195445186c63bac10f8d7d032e087c1b1850f1b4e082428185010ee63e5409d8d6d130a05540a79021035e32ac1d78f3a86c70d8c34885670a2211446b986910ace114c1b184350a2235fc2c68ee886c7298c3488567086a2b641b183a91592114469e436386c61a442b3845115b234f42b3869115b2298c21a835114520d143938efb063610741938d4a86c71a442b3845308a22b6453184351bb60d8c6f34ad994c61a442b384350ed22b645708351068a1c9c77d831b083a416c6cc8a298b1e28a2570cad90ace1a443b484511b052b6653186910ace10d41d490a70b1a2b2422984511b192b261a8902b1e2529ee27e8efb14d33c2c32c4a638a1a14446bc850d1a861a442b3850d0ed2364c34885670a1a29a420e8eed0e46114c5318da894d31a442b3850d0832416c244900f0b1e16342298eb88ed313fc24f80470ed11a462b384350a22140c28084ff15d635546a08d770d22329c8108c3306b629a46c2844508b20f446d08a7b1b211a466aa84351592361422c8da10b1a1a42564c35120562b8253dc58d1f8929a61ad815f0a4629ea531c58d09f91dce0ad8b6d0c1f04ec78e82132069159e30785110b2235545768d770ace1dcc6c883a920f636145398a43842a083453147739a8213fc023839f07422c246c283d3069636741a683190e3e1c8c3b9878109fa2b247c1858d1ace06bc52d8da08acf14443078d770b222bb46a08d550a0614042448a431b22128c24c8da30b1e29a41d98ca7204230cc0af835b0ace36741e98d850a4640d2534cda30a2235dc2c88aed0a1a29cc6c283d3142a0d2c1ca882315f63674337857d1b4219442b78ad894870ea41c887390e7a3bec52183191e2636841a687791b09183e288841b082e122420e860f1b0234ec6a586831e0234fa307c58f083612242888ec7093e183c7888d748c1f105c20e841b09121434780860f1b2629a46c1460f8c1e106a763c417083a106c28685111a76350c534860f1a793606244876d093e) (ReplayFast.packedGroup 6 0x5421fbc92d12621fac4378935127e12d409683f70996117c388481d8ff2145c3fd480b8cfe19f44b847f5826e31343fa815f02b239623fac1370fbe31aa3f8c0070a0e0fb44fe81d68fdb0b5c16586328fbf2fac56147db89aa0b3407881228fab0af41608a7c8e5f049c096898c8e330b2412246a3803a146c63c426d97d209b45fc4667810234a232dc4d11ed1195e6b38d9d0bee364215fc9d908e20afa31ac00d16e5188e0cd8c888c0332ac10f8c9c8b5b188c8354527967206fc5e086f68a0b0ebc5c145018a362b9202ac795075e027439c86a300a913060f882cf149d108e000812f8a2204ba192c1bf036a16b47c1426d82b2057c6b4426389d63c220a9c15302f105462648710811f023c0a884b7097227820a8c08f13be12fc565408f896a12ec25e89e2809f023c3974005864a0a8c002826d03fe3be454e8184800b149c002837f0902121423b830d06120ef457380090076013c1008a1d018201ec4c58986809f0dfc24284810a4e001401d838708fa0c94151830d06120ef4573800900ee1404821804f0982054432b826282a3001401d830f061205442828ef7112d098e13187c90c02053c2c88505110e1f7c405883f04a60064211450586120c2c626850517d631aa282c01b003a1f52280c005001201dc01c83090616410c02784c1135a22f41898ac300361fc2260c005007223b445a88930fda30d400b882086ff0c94151864b045213042938309061e2a1c7cd830b06fe0c9418683bd000a0e1c57386090cce18a431a85830afa053c26f81d905fa08042a884d70c0a00e42de87f50a0220744994501800a00e40a785010a0a20a432d88b51026224c46a87ed128224dc1488251025a0fdc22f87188cb7119c3ed865b07e60fec3f84829896a12b44a547db86120c2c45486b71195196e33c865b0b621f3c3ed8819825a1d923fac8ed11ea23c4481886708ce0fcc25a85b0864b20641148527061220647cd830b06fe00144278819064a1644293830d06120ef41878a87137e3e6c414830b1cee1fd44478ac28feb1304187830918d20c24185815f06b2226c44b8bb71772349a192c527061a0c241de830f10322a1c4df8f9b06160dfc1c3800506c2181c19282630fea054444588871b0231aa543c5a5085926fe40c8f9b1052149c185830906fe00141c38ae7135a22f42c181f50402053c01c8c4c917b26b445e813911ea0c4c47848bd917a0c4c45c49ad91360c4c44b488f86120c2c1ac835b1c31222e40c82291052149c004888b111e251626f80fa911f149c40c82291052251471a888e928b1414333891b89a218e2333c6650cce181417e858091170c3c184830b1115223e447826f179d223e1878309061600242ef84db099e03ec445cdd106a23772427c0390402160a414c52706160c2440c837f1236160c0fd81f5116a060c46a481d86120c2c45e86b71135206640c86571f36207431a814e903b11dc5cd48198cae121423b860104c6033a3fac0050076261441487f51032080c40e4829861e3bd444947f5803a223c101888a8caf17c432b404f800a00ec42789331052251444d87f5003a013a39acd8113091c4633c8f908a4f00bc1c3c2a90b4d00be2938137035a027c4f980030a0600bc1c3871108ee11f42428481102a2034404834b0672207c01d86b68e2306b430282290ba2174c27080d0870f06b406983870c0a08a42e98bce8d6f04e4626438788ee06b409b8e1f01a611dc0b1c5d3019d00be2938137035a027c00185031c5600bc0698163070e11f424085f1082e0d2c19c803b0d6e1bbc4c288eb1aaa2fac63c46ef826e360235bc41713e622040cb8d54870f058c0698f0085d704dc5f38be882c738ac23b85d50452136c06980ca805f149c7158163090a0d841148457005d058e2938e2b026e06b404f89f30006205440688090272160c0fa8201006a058c2ea802f0c0e26142408bdc82c7000c01a8809035a04dc35b85df17ae17c4625822917ba11541c3409f83fe05e2017ce2b0bbe16f40d685f10b4a08a426082410b0608040fa802f0fca23dc4798815119a117c0618865134e28bc367402f8b0607d40ff820103b208a426089f3000e00bc46488a711ca1ffc41b82910272094409680c3013221fc16189a701023f9459f8710805f19e42c181ff0402076411484c1045e27cc001802f17c622ac46d888311b21f8c408829108be094409680c301c6218400a8039058e0d341758a870e6a1bbc21d900502c500be33c858304020bdc0ec8229098227cc1628f010186038c00a802f013e09444d68f03052204e44df86f90dde1f440b181b90cc13c0e42e89a70fc126b612886791fca1b4c5dd87cf1afe19744d688b0813f07fc10082f703b2220478187dd10b61b440408695013e012c0268a3710793c0e10081ff0fba269c42d4f018b4208a2715c1ad026e14843028e1f97361802626cc4d15860d6c1a98e2a9473078c0ee8a38989b313470f815d1c0d30d609c8c2897d330d45f48c289dff0bdc51b4efd81de033252ecc0b182e303c0ad8351181a29746084d2787e612d469349bf8cf20b1454341918cf20642237c46708de26fa137c48504de181277cc26d02f11c6633c82c509921c6265ac5a30bfe319a2d1c15902b631fa293c52705ee193465a85a31ea215f2293ccb50a4e3d442c04ef78626)) (q (ReplayFast.packedGroup 6 0x23dc12a87bd030a076405b87150fee1a545e247bd91ee25942818007055a0aac4b385b501e6165c6a34563826e074405b800303e20d862008038836704dc0ee81eb11b6158c4b141918cf6049c09b86430f7a1f1c7f286f9022e076403f81b3030a2eb446d400586c206444b482c7178e0014283860916a6034406688db04c20e5431989210306045445f86d313e61f3c4b185530cbd0fde47285c311c10fd649585c3124d06461fa8361178e001409b85070c122d4c06880cd04c20e54122863305660bb417881a507ee1c640c883870f9223a20c8c719024e08643e488d11162076c14888190b2606443e782510da622344d38f7d005a1fa240cc8d10aa2154c72489248f9319e409381150da23f9436986950f9e197c3e4888711563df44db802d002a234c3f181e507f6066c05247c98aa2060c2a98e4911851c66433892a87ef1c643aa85c307ee24aa3aac9270306238239bcad91aa11cd648085c311f91c6646485c3118919762e185c7122918a64bd85cb122511262818137019a11fc06f848516b22d2447b85b90e6a22721fac3f5082e00146d043f581a2141c1fa863306c2001409b8609019a098423f824519020acc5e3883f022a25a44bd86cf08c628ba1fac00507190d861b0887310fe21d426480050a0e18245a980d1019a2184130847f058a0e543198c8110f6170c2318cb1145e1f321d8c9f30ad50d86002850707620d841c6863887630014283838d0c650e5609b8718871b04dc5d9436190ea21fc00180070c1218a44ca82bb06c221ec2e18cb10f9a1e9c2348865019a10745ac436181a2001c0018629132a06b40028137048a2d4c17682f110c206940c1885c800b000c00386090b7a17641d8800510ea21fc264867906c221cc22f838d0c52265415d865d0f9e223c2688c41045221c41f88405096a20643ec438d88be21fc264860910ee12b42478a2f0ea90d861d885d90b4a11f4659847d0b4a000c28184d11882208c1148337153500161d885d9035a177c2de8609000a033424283f506c20e54620838d107e257a1c6c0cd090a06b42d2838d19810e562de85df0bb206b41d88005019a12141fa83610c12106c41f839487eb141c30483f10452134431c82a30ec61f2441f897507fa1ffa1b0c5df0bb206b40028127076216f4283860906c218e415187c9107e25a44b7897508be12b433f8c5e86c317640668485178e049c1d885bd0c1218a42688c410452100c41f884f12d224ac4ba84b508be0ae433f8fe2822704dc1e383c903a500165e385d9076216f400180070a0e182400282ed05ee0a2432282af054618e406684d1090a0d84411822918820d2c20285b10132075c341805b107e24ac42c895f057212e439b4005978e0ec42ec81ad0bbe16f40038609000a044c31482c904fe061407a81d9107e239445382c31d8607f408a89750ffe1b4404083fd0d2a02840259042822700142ec83b10fe216f40018503000e141c31c84d110460d2c44782291882100c20283370132075c34184a3150e044c44585070c721344114840307e231042ec81ad0bbe16f430480cd048206140fb8b6f021a20fc4b489751192254c4af885908be19fc3a74151897212d44254113978e049c44688a7113a220c44888991142225415c8461096a0fd2002c5d907621fc41c381ad0bbe16f400385070c1211240a8807f013210144498b270be2001411481131235224e32683b0911f12140664113978e049c164818503f220fc089890111ca25d446486d304a20b0c33f8d7e8fe3223c75e4449978e0ec42ec85bd0c120cf41a584811046112441f896911ca0b0c08a86cf0e9a10ec22f839592be169421841518bb20ec44478155178e049c1c381ad0b7a000c28180070a0e18240eb8395073e1fc43148ee509e6101429980390c0e33044498679058e3bbc0a887cf1ed61b4c44389a70aa61fe2449c0030a060cdc4a9893f12be0c4c3fa4395978e049c2ec83b1070e177c2de80070a0e18241ca8639059209fc07a883f120223944ba8251058619fc08a86d31afe01c4464488f88060014445c5ef0c99221e4668883110e07ac0f188df13e622aa443c8d11776220a433c8c907ef060c47243b18bb2141c31880cd090a31041d840ed81da2f4a1d8c5df0a0e18cc16486310b7a18242ab884f07ee20fc1d8484f90e2254c41fcbc7058e2caa414c5450a8e25ca3b5c76b11ad1ade09b88a11272230c35b88fa9043101401c45b18aee16c23b5c8ab0a8e238a397cc9307663462388c8c70a8a25ca2d8c1371d7a073c26885a7879e08a22abcb7101da275a1fbc85d0a8e21f21d8c8c90a8e25f21bfc5030a0e0ecc4e58a5d00361f820a8c5bd0e22198c1fb86110be206b4068834b0006140c19d86090c8a169c3b5837f1d7a07c401c85570c5205443fa83b1128621c43f789531292119c1fd84ad0b61054644a88990e5e286444e88a707e605422abc61106fe3af40f881d90cc616f400185030676182441085570fea0fcc44c872f113a229c25a815188ce05423b5c185059e1dac75e48218cc618442de860903b20dfc75e83b103e2155a1bfc57906fd155e438894712a6247444a88ef024e132c2ab47118b7a034400185030676105c73c87110ba616e42d9825d0c8a088a388c34b07ee3aac1a88e8c87630fcc18989550fe6257c230812d0762) (q (ReplayFast.packedGroup 6 0x10140018007011e05f40c282ab00ea069a0bec1f708022f32047c4ed000a2d3c02d809f080a000c7c9808f01d23bfc183408f89da00145a7805b013e164416c824b011d027e2bb84f308022e02047c577080a14542a883f10c12027c04781151332210208ac9cf02fa26d43e1904b0ff1023e2bb85150aa213cc30481d905c6061413e81150562180c2d5808f0c861f0c3e2878d0d8e095473389b5031e1f8212ac85313821f5a125c007011a189407c409f92e625442a288c680b704dc00282d9048a13cc00180cf00b61044206809f03e700e4071405b826e001416c824505ba033c3da876d09e618142768b4f142a07cc202824b122225c43fc85c70d0e13cc3028971026e237c200893900b622840a1851d1cd5016e1ff894d00061004281833712e213cc276813702f22dbc0fb870d00b62c8446188fb12b201442cc8caa849710142798605026e09142a8825512261fec34388e107fe100421b893b0496228c0fb8178849707b40a1824b05c910de4628545129d09562798605026e095428c851708022d040bc81f711660ffc2a2892c84ab13cc302880b026e09142a883f10006140c25987e7025a27043c5878d0f4e0ffc20083371212241c21b825504b2239c444870d02f110de23185ed0bd61644216890b096a0c4c3b084371ce512ce2318137049e171c6968e6b0bd606dc3d5878d138215d43f181d9039d07ce40580cf0aa204dc486896512c6093c0f9889d02f605e40fb8033005a07640f888bf0e1a24d43fb88db11ee145c09689c1057a0a447a541f3849e258c2a883f10a3207ac2ba81f311b610042028143126a1fdc172c01b0a0107ce3c9800505b204dc0e78a5703e622fc3fb82e512420d8615a874485cb189c2a1896685bb001427683cf169d0b6e1198a2c8323046400241158aee140c09b85310a5e0dec0bb40fd835a04dc295809e816f000c3348185016e0d8202cc007080a0262002c6650322285427983f100b2001428181370a0e182406880cd05a6098412286630ba603f420d82db0c6e04544e6867b0b6a0b7443b896b11f2049c265846309ee1eb43b284b70862255a16ec4f307e212c416e84b308c6117c17244b3824e12c433d8c5e85cb10c44ad42dd90f62194231829509ee165c3d242db8a0e001c50882d307e2000c28181370c4e03ec1ff8403080210140eb880b066e14bc094807f013213044e981d10ac601dc17b864d021a164416d84c305ca0b74438886f0fb2217442d8051076f006c52e42e5896612bc42542dd824e1d7c35987a705ba0ae42f4892685b721dc4a488c10e9e2142094c46308c224ea08ac3f112da25e433e846307fe21f40938951095e317a07ec00501a204dc16980cd04c209142e98665032213b41f88059000e1824312862d097e1b3416d83ff022a03f407984a702260edc2018405034e202c094887d12a21d3c463412981fa023c09484cb10e2151c42e4129825213a434c8b7b1e06151c5d3411585b60344066826107e2045443e895d10ae25e44a88127099612d45e8867d0ebe23fc3d38468822b0b6c08a84cb0dd5045606880cd04c20fc428185b30006001c08a8bd11ebe03cc03d8aab1081045625d8115024e0b9443d887310ca13dc2ca87a485b7118c22f895a822b19ec25d84e90ebe1d9434c87a70f8a045443d84f710c9045608a82db057226e432144bb896e12ec4a146cd89e6000c19a842e897f0014316862501a204dc16980cd04c209142e9866503220164304876d09f612fc36687151072215c09384cb10aa19f427984ed07e2000c09b84390e921e8c27b8717108612ec512870d10960bcc2058b4d21691c560018503000e2b5c27c8109153602d41dd8ecc8d9b000c003846308c2215449d840f080e3b3408444bf87e212fc38a84cb0572045436686cf0f7e1d3421c846308c225e449d817d09f216441ba8a9a8e2b21f41ff86eb880621c42a08878897f04a443589271252132c33e8463097e28c2332c005026e16f40688b97019906460c880d08bff0d4c44844498b2a28ca0d9c003026e2d2a0c8d067000a0b4c0018503026e091406686650ba608a4241816708fe037c5ac8339169216e429a80b11146221444c8891130a35542cc89f506b635f2058c13704d90166002813701a203341698261048a199402c822902ce112202cc00501a204dc16980cd04c20914331819110ea0b4c09b82450b7a174c4b2805911b60b0c1f8867d024e02c40c281770512227412c81b30e2a1be434a87af0af617fc4b18a59080224d22ffcbbd0e421fdc49a801b178915ee2818535081a0ca2058c8db0dd61ef444e80b10bfe15ec19445ff826e1f1c0db81bf0bfd1f1e09b87c702ba057c67e40b1800e02c404c47c7826e34140ac8d148f7b0bdc09b8ec303ee05ec4b188bf169a15144a346eb85ee236c50a822f10ea140c09b80070f7a055476181fd02f61fdc04c852f01020d3460f86eb18411ef646d8403113a2594281813712c614c428c8c7f04eb06e4632405987e208bc09b81af03a613040e881f303ea01fc200889d03b21fdc4b1893504b20164236801b1fea01820c8c875000a03441698137019a098412286630ac6236c16185d312ca182413a89210c4e18b4763896712c223dc25882950b2e131c12a819084eb00541f889650cfa21d40938273057209d40c188bf1426) (ReplayFast.packedGroup 6 0x154c46944bb856a06e447288db11c2237c46788d30992093c119862f14b112ce46488c30aa622aa09dca150006140c09b8e4f1d3639b41ff8401066e14bc7408eb706a2187c0ad8343207204ea203c13705a22cca15ac2b50c522592055c40501550fde09b82d51d390d9e09b8cb50706391a055c05b0bb2001405581eb019d0ad632e89690b8a24320f5c2d116ad02ae2008bd500b601840558157825225c428d893a8253146428e89388157016c5ea806117ba0ca42ec8c83015620ac41b85c3106102ae62a813718ca055c02d85d91906264c1f88005015625c44b287fb12260b4412281290a9206dc1fb40ab9906016c05587ff0b861fda055c13718ca320c4c983f1000a02ac4b1890d05a209142a48697036e236a055c05b09da0fc4002865d05a21a5c63c807f0eda048a030c3290bb2229c45187dd113a20245a088910b860064641405b800a0b6402d85bd0cc6100c05585d3056a0d9c3da80c3047607ac03042bf84b60afa13ac13718ea2fcc6304255826e315c2d18c6683d7140c09b81eb081e07f47ec41eb8006140c09b84010a5e0952030c06100fe0fc41948bd5080a09d40f588a30fba22842fe81ed0d2d09d609b840683d701fc1f8840117ce04a43fd87f90fd620740f5833100fe0fc409b840117ce04a43f587e3103a09d2094c25703d2028c34b86b112ca1af409480d880c3000c2818137105620c441784630802101404b852f006e1f4c408817b03da20245918bdd04b232d40dc806086cf001408c82b5000a141c00380e91422016c3318a1503ad0d86001800706cd0ad602d80ab0ba6100c28182b5080214ba180c00706c10ad615a83ff06010d86312862701f10c06001850308020cda15ac4010569014e183805310810ad6172840500b602ac2e984030b7a001400181370c120c04341841b0186189401b817b06c216441e082b5129e2254425892d12a20964236877e86c313cc8504301880a02ac0028301012a000c09b80c3006e05ec05887dd11222214404801913090c0602d80ab0ba613cc2818b2100b602ac2e984f304ba088c281864515890b962028003000e0ffc03a40ab80b6001427980070bba06b405586250c4e0d8407c87b5019e0c0400282d9015618943138361019e016c2ee8387035a13cc00184b3055a061420082e4896712cc25ac8af1162080c45644b3800e000c03980f9155510b60cb8cb6860f10b40268306885b1f5c028884a881b065c55043618a0e001c05586251422016c3318a1503ae00140558119130d0b761a981591cb902ae00282dd05161ed41b0840d01560422206c003000e0ffc03b8108880f07441dbc2f702150d8600285cd0517141c074828a860f014c3f7422182aa000c01c85030a660cdc283822116a20edc3f74053936a014c3f04301815e038a172c1f703e50b8e5d482219052088216ec4030006001c1ff840500ea2ea415ac003000e01d40d38711034e20a42a088c285631f8400c880c850704dc0fe802d02ed092e28181370a0e006c3fa8c4d17d6297465a8c6518ea06841d98160831f065c626408d826e07d40e8405b8806016c0d6808d05ea0bf40c781a51189063e02d81ad011a25c42a2824a811b00142768b4f079e0ac41d0818f0f161e9c0028405011a016c0d684f30006140c3da876d080214bc19b8283085a00e415a80b108c6227215ac5030a5e0254058888516823ad444c42b180b60bd417e824b07fe069445b4283800604dc141424b880a023402d82f507fe092a145c0e70c6d092e4a6864d0a8625420c7c18f000a13b45a78405011a016c17a82fd0aa2092c14581a5118622dc4e084070a2e22ca145c2f50aa20a2c4e085430a2e19344a8840712790a2e1ff894c850709ac12ac03702f5092e02d8405011a0bd412582f505fa09542a081a50c9a231a12ac2f505fa0694461424b8c9a20a2110c8c30a82231a0c7c05b080a023417a82fd031e06943f0418f8ff20bd42a1864d0ff90236201808c82fb01444e5408d8b22016c0d6824705ea0bf42768005169e15441f881a5011a1fdc3fc87fb0fc2118c0f3808f0a321f7412f8282811f0c042f6408d80b605f4312841b000a02340d6859109e6140c04785310a5e09941b98b20811f016c2768005169e023c2a882f505fa06940c7812d035a202c123822104aa118c12582b11222249446188fb0b8e0a2c15a81e50d950ac60c78247035a0954231880b07e207b415885c70bd21eac3d7878d0aea145c16e88ad06c223a216ec1ed025a0b74458828b056a1be216ec2030a8a2474203891885632224141c26b019d09564898927040623f2125c24b1222249410188fa84430bd417e81a50a0e001c50881ad04be09845ea822112e2228446188fb105e04e400b82548443097c17a82fd034a06b4123855104ce092c47e8927118a0a2c09c82208497118c28c824b0bd9099e1ff85f28443097c1308bd50a0e001c50881ad048e154411088a3101217f412acc5918a2170409a422184aa20c423280170441095623185191a1e092e14189c0831f04b40d683f112ca258c49088bf03da0a340c788f70406243412f8261113a2f5441585190272005c62a418f835a2594123825d04ca243444e82b50a323d320bec05b035a140c2da808f84ba099c067405b89da00145a7805b079e1ed202dc3ff09da00145a7805b05b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198c2f88a0281ff00bc0308a1300b61354114802f0eda001423f8503090a16e424181370236046406f8a57169214d4058815d110900be3b6805b09aa08a4281802f090a120c23f80df16922d6429a85b901621da4442402f800e10ec26a80050232016c27283e7094603e413d83ed023608a422e80610a12000c2818137019e09142de861115321fc4240847d0bea17c41c3802f02961d8c01b83390d6e18bc33f80ff11ee23ac47988f90fca0fec2fd40ff826e26141368501107a12e407f44e588761db402d84d50452018428181370696267c53f836f090612040bd862d0b721394224462d8a06025411186450b65180e400880d009a1f4a21dc05b09aa08a403080050a060a2c301843b090a11fc11184918b72193221dc00509760b6403080e701d2016c26a822908ba04dc304864108f6064431680cf067a29fc35c82450b7a198c21b83eb071612440c18921123e10ec491449191b6237446c843b898612b421d84910ea61d2a317c12d0c5d190600280e701d20d2c08c862c8c5f04ac3e9462d89aa018402d800507da24bc314c563019d180e157828a8bfb016c38685808bf712b462f45cd826e074c0f3823a8ac704dc5cc44e18b7a121420382b489ab001428384d509c2158c31882cd0546047413f40618b9a018402d800501c2047411445cd80c20bd402d8005164a158c07082288b87168c2e0cbdd0fba17ec40445a38a0614d44c288fd110a23ac28e8c448aeb04dc6b34501904e226400b87f289cb1db43b44449826e23f440a8885115a23cc4218d81052e1d6a215c13704da228c44c87dd107a16640268caa878704dc6b383831146220c2cc81b91b550e0e09b8d671aaa36040ad898506fa27d211dc137110a23346c08d551ace056c0dc8da506fa30da110c1b719cd079e194815d826e35546b389f51522056c0db888281ff202444e88850d8a20f206ac5030a6a000c01d8809110a22445a087dd00322602030c06101fe152406a40ff800a140411040d580b606b428182fd01aa160c29a806105ea0014270822908f603fc145864d02ba16e207fc2f50215035603082f5000a0354326828b021503562a4815d0a0606b42dc832900c20bd417e81a500b6001400184df045210ac22e8427133e11ec51b803b077e012c35b80d51012220444288910fba079c5fd40d5800600ec1948bdd18f20ca409b838317d62d0a030c2f505fa06940d6805b000a000c2818137000e141c2a480cf04ba137c11480d5044219342dc842b133e11ec01d8535077e160c039806117ba0f0c0298a5d181e30446068c0b182e187c45940d5819e09742a482fd00b60014304823b01aa158472440d589be08a42ba847b05ea193422e82fd034a06b412380d5115a23f4421888511fe23cc47d82970a32112206ac1ad06520bd432682fd034a091c00181370b6e09b400a8035012202f4025854301aa1aec7a780ff10aa214c42b859709c9150e417880d0a8620ca2bac2f50c9a000c17e81a5035a140c01d85350b0616dc1df855717ba26121dfc091143908ee02d800509be08a4067825d0a920bd417e81a5035a0bbc0018503000e16d42dc8427060211ec091803b0a6a08ec048858300e60efc0298c1517ba17ca2b1c50709aa138431c4449897211222abc8ad11f6150c47f454984be033a1dfc1ad05de140c5ff83c3077e0f6c33a8a03085616e202dc40300b514ae6069099181509d61d4816084430bd417785070c6618c4078827e82bb0974067405b880a016a055ccb504aa38440ae8e4680b7001402d80ab035a13cc0018137000e141c13a85150c0a177c16880c307fe14ac319863101da155c200807500a606cc110817b0be514ae1ff800500b613cc05581ad04ea145430386050bbe0b440948a15198219142958119047e075a295c05b09da0014284850702462c9465f86388a0312ec4c3427587fe09d225ec5070c8207dc31982ad03090c1e1768b0084eb001402d80ab025206b4279860904ea177c30286030a02069c2958053060e12f42a3c197197512f60d38053060e0fc421b84010a6225d44b187f91272253448887d510a619e4264812d08c2301c25e879c8a6315144a9855311ad0c1e2ef88c9117e22bc2e58cd9086e12ca029c30700a622da295c5070976043432282a10c6514060018503000e01dc03a82ab034a07dc200853284eb016c0028003000e09d40d38075055613de08584bb8a0e03a4073863884eb0014168805b015604a450a84ed04ea075c11f812284eb000c00280ab035a0b440618401006e140c2838137048a016c1e4811902762c9c299817705ee2a2a09dc003080200dc0038077026e05ec1338bdd027609d221bc13709ed04a60d68a1509e6000c2818137000e141c2b583cf078e0b541ff8401080a073c52b807703e214cc01c86050bbe030c1338bdd04ea04a409dcc55141a305a094cbdd0a06000c19b813702521f7c49c41298a06141c28d88130a8a22ca055c05b000a000c28181370a0e17640558407056a04ec2b583cf078e0b541ff8401080a073c52b83370a5e07c401c84bb168204a421b89708977000c00380771c96320c66b8ea11a5a1a7473f413b80b6001405586090bb2101c15a813b142a04dc1ff8401097613de04b81d28977140c2978003066e0ad42ec8137097639ac72d8e6106a213a649f8939097f) (ReplayFast.packedGroup 6 0x8a41f881ad000600dc31781a911d6239c42187e50a8609340268b0304a906a60d681a909b611dc114818d07fe014a0d4c29104a6000c01b813704060fdc604801d00321f743eb817703b206a2101c29104a604dc48388490fd607940d4cb1d193e08cc3c74061820a000c01b805b026e09ec11d82970a0205ec0ff82f504ca14540d482db00c224ec40f890710921fac026843b193d018602d810504f608ec14b8003006e1404132813702f614540ff82f503520b6c03088310ff60dbc47e81e517e1018602d8105000600dc304827b04760a5c280824704ca04dc0bd851503fe0bd40d482db07ee11b42348603102a080c40d80f1105a39a441b830100c2165c4194469826e10ec64f81951a9910ee11a82be87ef205c3f3878510890f0e09b8c4b032a30321c1c2350d810b6e0018037118a22cc456880d056230a410f8758852f000c01b862f1146222444888090fba20f433e825b00320fec12a81a71101095609b829703ca013405282db181908ee0828003006e140c0aa8bdd0a6a08ec12a836f0a3a21243f5804d034e22ca1b7c7fb10aa01340d388c484ab041400180370a06055429a8bdd047609ec2b6805b18aa065412a81a7115d09560828003006e140c0aa853517ba04dc632805b000a10d44c981430bb6198c12a8b0f0eae31c213dc10500b604dc00180370a0614bc0bd81a704f6224440488810fba2d0441e8019009a305a13dc1a70a0614bc0018037026e2f745ec823b0c06055c632819b118a22cc46188af07f208d41988c5503363b9c706423b826e14aa099c1a7026e324c2a38133198d0416143800481ff380460c8135182502b61778222811b174433a40619066273c400405b81920012017c5b9016205744424005826e001402d806109aa08a4056802f090a1204067834b05a209ec122402f800a018404686110ac6016c26a822901fe0e9401740ff800a018404686110ac6016c26a82290a060414322822301fe16e2082c50301fe16ca017c0ad011a00bc26a80050a0e041411d86330c6e1ed41ed84a6847704140028061011a18442b1802f00b6135411485090a06141c1668b710246033c06f83db16922e4c29a8631016215842db4105805e001408282cd1559041604a800500c20234308856300b613541148503020a121c06f8b490a6a02c40c8c889111a080c442410580b6135411480ff88fe033a056c08d00b613541148061000a105c0b3847d0321023602d84d5045202343418417133e0f92046c609000a018426a805b045203fc046834b09021764017848301de04dc1b7836d02f610dc4cf85bd0c5a08ec0568104811b001421d802f0c12018426a805b045203fc0b185dd01861ed42de8503026e023405681050706140429a826d10110e0e0018091006d0416418807f08f6209c23487ab0d2a0414296882f01221f4c4c7897f002a012c58d81090c05041623d82190a0616e41c18808815b0864002802f0c12018426a805b045203fc0b185dd01861ed403f85bd08ba000c28182530926121c2dc8105097200541be803501b202b41fb8fed13360f0c3d6895912b6264444c44b980c2016c26a8229005e182400280ff0b7a1ed403f81630bba030c2498487020a094c22e813701ae3fb43d684b908d217ac44c851504d912e610c85030b720e0c451410584a6117409b852d09723df40bd8b1b05ee07f428a810b01ae0afc35d8f4f020912e6129845d026e0054018837d01b205e435d86bf1fda0bdc0fb8f4f0d2a1eb4085810508d225644c787f2820b256c42a87fb118a12e40824493845203fc0b185dd01861ed422e850308f6124c28081b302e61392280c503026e3df40bd81ff0a5d124e2de80030a0604dc01d8535092609b44484493826e09b44518493003202443ee449384a6261406c85911fda1eb44d0408d800a10ec304806109aa016c11480ff02c6177406185bd08ba04dc046849308f6140447e881511d6096c2a180d91fda1eb42f585150a3a06cc5af4543802a007400c88850fca07f47be450180b61354114847b000a182403080ff02c6177406185bd08ba000c2818a1304463b1c04a870d173a0a2415485910a0200ec29a85fd1016150c2e6893b11461a8c4b845cd8256268412d87ad0f5e3fb406c85b716f6007451c8919056e1be2280c503026e05e4272c57f0a5d124e31688f2811b001421d802f0c12018426a805b045203fc0b185dd018616f409b841d0c5a23f440a808d09822334249817905ee07dc59288ad030623a2249c515057d0236030800509aa016c114860901fe10ec0b1862d05b217740618487110a124c0588329011a08ea249c003006a0fdc11d4163890a058a21dc609000a018426a805b045203fc09b85df0bb2030c240827b8bea17c40d9809502f60574136888482bb04dc0bd89850e6e04dc6aa8d8113ea0d6444840ff8a06158c5a780cf074a121423f80df16b213845a48535016222644518889113a22144538469058241e4603402f80b613541148061000a03fc0ae8481005e06463088628805f064402d84d50452057423d8503090201840178a130b721db409b83ed06da0dbc0bd84930b99057607f805b09aa08a41a5815d08fa1354030805b000a04dc08d8119019e0fb4308824482bb0d2c07f805b09aa08a40308005026e121c08d8119019e0fb41f382450946)) (q (ReplayFast.packedGroup 6 0x28623a84770a0604dc0bd8b1b0a5e0bd44f8408d837233f2027c005016e27cc281804f050e0ab429981f70349013e0268137009e07dc0bc825f0c31013e183804f014202dc4f9818d13a601340038099000a000c14384d7007208a405583ff011a07ec3e381bf0fc6006c46941fb8006140c19b8007013204dc0fd8157035a330412488790ff2253449c897512b213343ef867908ce0cf439842498a3612fc49f41fb826e02cc632832304263832046c00509ae08a41f880ab050e013400380990a0e189433a808d0c2616f40fd81d7037e0cf446f87e311a6238400d825908da1cca027c0b7055a27cc0d38003026e001c28383070476295c2b5804f0de20ffc085807484770f8c2d340a1816e0ab44f981a700961f746d388a107fa07b4026885b0c12220c04080a10d5e3dac7f2823b0c4a227c26389a4847740dc2c988a683b304dc68a81b91a5102de0d38003000e041411480b708122aa436b40b7820a08a41ff81a7020a0c1c11483f1009601340028003000e01d415581a503b20bf40fb81ef016e03b40468bd1047503b6283863101da18ca11dc8a5000e026428183290b6a08ec124826704aa253c477851904a5099e405887912e21fe447d8973024e0b0c12c80a1052a28b212ac5030b6a09542a088fe84ab094c28c854112f1094e682821f1a5508ee11d81bf0493237c471854111ad08ee14380ac816f013400381a7020a000c03a82ab034a07bc0fb82fd060e08a409b85070ad63af405b82451761080e221822883f7055c0594105800a141c2678be481ab140c09b852f02f6035205ec86b0fd2020446840ab826e02aa059c7c7184902b62818533000600e409b80ad02ae32d472340ad8a0614cc003809910b61f744418b410ccd013e02680070c4e189407d404d815a02cc3ed804d000a136c00180070a0e101411480bd020a013c09187b50882111417686330216196c1f683b100f5041600284db009a02b420282290166128c08240b3815a013400284db0006140c0038405050e08a4239847708f2106405e81fb0166111405f838500fa17240fe870d0a5e16e40ae844883f7000c00284db009a02b420280bd0452141c0348a4d020b11140b840b38006001426d804d015a101405e80b303f608a423c86fd08ee11cc0828503000e03e4151827d04ca12420fdc003000a136c02680ad080a02f41148473020a106409b80070a0e0d7c16c8a51088e111433a83e70ac20e7c0358d6704422dea05ec22908f202f20c8c1750b0502f605e80bb03fa1bf2082c0ad000a136c28381230f6a0b3431c40ad8122013202dc2010afd013600280c5020a001426d8507009a0644056805b08ee080c1c382290e8208ea056c2a7021602542d7828a80b7064402682a7015a064402682a709ee001426d805b0882416c114812309f60f3c33a405b8006041409b80370322094c0bd85c1000a136c124822900b6100c0ab8c7880b7001426d8229026e05ec02d889108de100c0fd42498006041409b80370322094c0bd85c10491094e2818b8d174109260268191054e041402d8249044507ee09b817b101222244518b4104b607ea124c137000600dc0bd845d09e60bf412385830162202444488a3168207ee1c18c64835304dc6458235192d06460268105000a140c0d482af03f612ec0c8905b09220b6426d8477011a17445c28bde832301340d482af0c9a001402681fb09b606a440180e7055e041402d85a5032228da09dc003006e140c09b852f02f6099c0ab813a83230abc001800716c2000c01b8503026e27cc0d2852f03ee09b40c841fb809a261c0d4c04d020a001426d85030a0e0a2c0d48473045207ec2da8aa5047718cc16c87b5079e02320fdc28b000a11cc00185030a0e042455284330c6e19dc19b41a9800600dc0028503026e141c2dd810b154a0bdc17a863302ee30142e1404d820a000c01b805b000a136c2818007009a012c03a80730476094c12a85bb035207ec20481a5093608a417a8477163614d20d4c1a903b207dc1244255800a140c283847304520eec2048a9b157e16d420981ad0c622c6c2e885330c09094e0038003009a01cc03a804b020a016c00284db13e60ab40d281d903ee09241ff88028493140c2998003006e04dc13688091112228444887dd08de09341fc89e48477001c001804d00e61c3415241e58a0616cc04a41a9800600dc2818137035214bc08a817b04e106a62818137035a11dc173860680c310ac442402f8a6a00ba026c04d1556018208ac003006e140c09b85010a6a035613680d480c3069c0268105000600dc45982b1184d01360828003006e016c09b8061035a080c08a88170fa6200440a8249052606a40f2804d18122f7440480fd02ee07c441788110cfe0af43c741a9822a069c4064115800604140308203000a11dc01b805b035204541af823b04a606b400180370a06181c12a89f3163614ca12ac003006e22cc45682b11309094e09b85ef034e05ec17588808477001423b81ad00b6320423581a7115e22b442088bb049a0a4c1c44115800a136c23b822907e206b40828503026e001c30485d105b2301404683010c0a16442a88b850b7614545e6857717be2c6c0bb86170852210446381d907820452101c00508ee06b426d8095070e088c2d5835f05da416c2e8808d170a116a0d4c4db08ee) (ReplayFast.packedGroup 6 0x198c0568b8f09b201cc027804d00d6027a05ac0ed16b6165447e409f8006001c114809f05ee07f41ff8077146d01ce0568061009a01cc05a8663171e032a05ac04d015a01cc05b8061000a013405680b500e604540c6847701962b341ca418d8a0e08a41e7813b026e0632039c0b5015a018400281370a0e11e4039823b022a2f2c2b5818d85962e2a08ac4d7000901ce0568061009e013400284d90cd2198c0398228816b001405a811508f2141c319804d015a06340658b5705da19320c6c00508ee2b3403041158a0e18e412c80ad00c2013409b8229054a0bb417b82f5022a16c40bc40b5809a09640568061009e0014334866316ae02d4039c003000e045417b8579079e07c40fe807307fe014c3268b7b190e1034138411596ae186404fc137013e05e2056c09501590416313888c815b001414380ac81db166c5ad40ad809a001405680ed05ee0414326818c820b03b417e80ad009a13cc1458bb081db00140828479022a0bd4076822901c60a2e0018820822b00140828479022a06140ba80610cd2141c15282cb0277100c2b54115815a0414030800508f22e1402680030a06001c28382ef035a2a0c26b822908b60454219864d08260cdc31b83bb15d609fa08ac04f0832416c085827f054a189428185350006001c20183ff080a055c2ab805300f627d465c4105815a0a52076c1050546096206ac2af01d902e620283ff080604ea056c0050ae2000c28180c7007602b4239843308620cdc22682290816102406a40ad80060014063803b00c202b428185710a6a08bc21a8137067202c444288a3113226142cc8b451ada362c18f8d7c815b11145c24061809e00140018503026e02b42b8811505fa097c13080610172041437e822908ea14d413685810b6d02e608a82f50c99018608a82f50c9a013408a82fd026e0bbc0e88059000a02b42b8825f0af609845ea84f305ea2674145804f0006001c28380ed0c662ad413f80b90aaa10c44cb826d00c1045600280ad133a04dc283811505e20bdc1228453055a09cc13f864d0c6212242518656855b02b4002899d022a0bdc152c50715e9045608a8507015a06141648af4852f133408b411585da04dc0568245000a115c2238229018e0a2c2b88e49050e101408a428b800a04dc2838a2904ba245c37f82250bae0aa431940ad815a001426b8003009e001c1458077080a08a423c8295809a032a149c01d18f106ae09b809303a502b6027828b015a0a4c0d5809500a632743008a1e852702b4002828b09ae013c02680b5080a100c02c80530266043413ec8ab04a7237c0a9c54511ad043609b81bf0372322a056c28b000a0a1c0268137000e02b40a9816502f605cc04c810d0a023df460282f105ee1934076410d800a135c143850305ea06b4086852f047e100c1f54173826e07c40bb82ef03a1054e05681370a0e094c0b9827d000a02b400182870a060a2c0a984050806094c2798b81009a001c04c800508b2075c11f8108852306dc708427190ba02043f04253815a000c00282870a06054c202803704d604dc77f817882a7135c143822908ee11e401b81fd035613944d18152815b001426b8287000602b401c86fd080a3002056c00509ae0a1c2818291015a11dc3038229080614ca056c00505260a2c143804f009a140c00385351dfe0a5404c8271054e0abc3b58e4902ae02b40df825284e30a2c00284d7050e013c026810d047e09c214ac1370a0e09f613e81d08527101453042918516001426b8287009e013409b82ef05fa0bd40d681d1021a08fc3cd82718a0614d4003809907d6100c09d8157015a09c43268253037e1daa145c04d000a135c1ff80b484fb0bb432687ec84f7060c4564271854e2dd2046c137011a341a133c02d019509660028507099e2e42129c25303b223320c6c105016b08a4035c4790195013e0028287009a013c001818d007601ac05b81b2809f069c027818d016a001423c817589ae08a2035c1a7009e063405a806b0a06019c002850702ea14bc23b8229099e13644eb863882eb069c027818d016a07e42bf81a7009e06342818005016a27cc082822908ee14d40ba83070ac212f20c6c04f14e6013c12c81a7009e01ac02680050a0604dc02c84d7045211cc23b8479031a028429a826d0006140c19b8899112222541898d79185a099c1ac83e11ae5099e09b8d61037235ea0c6c00300d6140c19b818d026e235c46988d911c220441898d4f1ac230b400e8883198a2c6c21d825f119d09660fc8405017d07a6281813702f62c6c0d6852e816f097c065404f809a001c05b81af013200140278475000611e401b850309e611dc05085350b8207a40fd8ae702ad07ee0db8c2483d30014027847908ea000c01b80a10b82140c23b8535026e31940ab8005009e11d42818477000611e401b80a10a6a13cc57340b7800a013c23a800308f200dc28184f308ee11740d3804b026e02dc0fd81e9060e274a0abc157168102de002804f08ea000c23c803708ee028412c80b704aa15940ab4259800a013c23c8475000600dc05085c10a0611dc29a84eb09e6203c22e81a70096063463581e904b20f6c2b98c7484b307bc002804f08f2013409b8afd019507a62e087e311a62384408888303d20fec12c869284ab234c470851d110507ee0fb84e502f502de44185651681))) (q (q (ReplayFast.packedGroup 6 0x7d481c905c862b057c1ac852520b90c062c3903485d7187c3d042e7883a3f0a16eceed07521f2a12ac41708360c3c2868fdb164e09542f784270aba1c3c1bd852e85b7405459c42d7846a09e409842d3895e3e12166c0470c2d0ac68458a45086a122478342ad8b1a40d2152c0051ea10a5e20f834f063505ae1d5816b13f50a460068290852b162c3ba42939e5241d2148c30d1fad0a3e0df8f3c84ff0f64114427d87ae08a2138d07d010909be046803884c7065c192425996ce14ba12ac5ef164e17741698a5284a7087c0fa425189be03ba125c24301a109260078a0f06d60cd45bc423786a22c1c18a41f582be04f20eec2c50e0507662698a3c839f117c2fd41a9849a08da0c7c309175d017e147805e831b143459a40b9880202e20bec2511afd02d620e80b482a70c345b24145858e0a5a08ac263188104262c68aec820b07d44d740ff80222dfa07bc4d1178503b62868b2881ab0a8c77940b78b16173a047c5ef0a1a16cc1548b28811b069c0fb86d68063103c0188b5c80e71dd434781b480d706dc0a28f57071d01860cb86dd20d9013616a82cf0195001609b85030006001421a806100e613ac239847708f211d42dc804d035e2e7438681250c5a15a42b281cf04ca2f6c5c6825d0bb6055c1f086fd0b82320c63290c718e1013e0018503006e06cc0d585650a5d0136030800500e611dc28184730b6619142dc804f09d611d423c804d1156088c4698811000609945c686fd1106095400e806a809b0184002807308ee140c23985b30c8a16e40268265044501360028073088a0132035c19718a90136002807308ee140c23a853508f213cc026806b011a160c06582fd05e200140398477026e2b34122408d800a01cc23b850300c211cc2dc8479009a04dc283856b1d7a19a4065825d048901ae002807308ee140c23a8535009a11e4035806108e616cc027845d09e616442be880b02ae023442d88811122228c40488a10586076c12d85ed07f21ebc04786f9206e0a34082408d800e01cc27984eb07ca185c002847708ea140c29a804f0afa055c00184790dfa203c1b3808d11660a4c406408d83ba0014039847708ea055c001847909d61bf4281853509e6203c09b818f000a01cc23b880b009a11e403580610a0611cc2d9847508ba164443789391276207c161855304b617b449f87af0c4e1be41468918810304dc3fa82dd189901ce046807f010201cc0278005026e0a1c26b822908060ffc05b80030a060ffc19b84030a66101401c800700ee0f2c1e380d5110222cc45b837f0fe903562818533000600e400380770be6300c0018503066e0354496817d0fd5035609b87f5189a0d4c1a88195182d02360408073009e00140018503000e0a1c26b8229080a100c1ff8077007214cc19b80b307960f3c04640b38a06100c2998003080a00e409b80d503a6220c46f88d30a3602ca06ac0030a060ffc19b84030a66101401c800700ee0f241ef80d5110222cc12587e081ab000c28183370a6600e400380770be603540be8bf681ab000c28183370a0e204c12587ee816f074c13e40af835a148204fc1970c45023605b8197026e220445980b30f8e1f7a040c09f035e01cc027804d000a000c2818007050e135c1148059080a100c1ff80770a660cdc05781d9011a055c30b8081078a116c2e88d25049240da057c003000a0a1c28183ff066e100c2028039009e001c03b804d00b20f2c1e38ebd016e013c09b8197015e220461181591a2102de67f86231a0230741a988b2815f013c09b8197141a2204645815901fd027e0d78073009e001400180070a0e027c26b8229050e101420183ff179a01dc2b58ebd009a013c1388003007206bc0308503036e060c1e180bd0b82189c13785b3144a16d204fc00509ae02dc027804d0452065c202827080e7001426b809f035e01cc0268137000e08a402c80af0c2e035469281b91a2503560038617026e2df205bc1bf026e0a42057c04d013e06bc1148059009e01cc00280030a06001c143840507fe01dc19b808d04e206fc0cd8546811b06bc04680af021a068445b83af0766345a057cd1f141a04ca056c35306a21ad2040c1af00b2000c2818007050e1014201833700ee21e446187f9129a0204028810d0e5d027e0278005000e141c04f80ad0c26125c11480af0806237a057c0070a0e184c4558c4102a502b600284d7009e027c4558073009a08a4056840b0822094a056c0590de61f8c45580030a0604dc003807711ae05f419b837506e605ea04fc07302aa01840278005086a000c2818137000e141c0e981f102e6074417682ef05ae0b2c0bc82590c7208a420083cd015e044c3be8c4100ee28dc0298ca3104a33242ce8cc280e70554002850700e6135c0c682290c66101420183ff0ad606bc1438003009e001c03b80610c8a001421a8137170a28dc0298ca3104a327a039c6630d0e013400284d9045201640278663171e19a40018007080a0ffc1e5807715c6032c1358073030a027c029840d115e22ac13881a8813f01841508109094203da039c003009e001c03b82f7146e0bdc0268b8f0196013c003855504fe014c17b826b0006001c03b8223137a12d2035c12702562012030c07300c201ac17680d480d7193403080730a0e18c432a863280c302b4030804d0cc62e3c30c800500c2) (ReplayFast.packedGroup 6 0x3be09b906881af001408780b9009a0b3c4688059019a120420d8455037237b205cc4d701ae08a4002810f01722344546892b009a01fc0018007080a100c1ff84370fd224944ca805112fe1abc7f2814480a3247409b8051083e22c206bc005021e02e44688a8d1256000c003847901d6035c48282c101dd035e002810f0172234416781128173013403f8005021e000c00381af017213d4064892b132a042c22e847908ee03ac493825b028a1b3c35e80d6822711dc23c84d7050e001408780030a06111c5ab86fd111a14d405840b9835e0134002810f0172206c23c80c5021701640ba40b9800a043c48282bd009a034c095824d01962f3c08f8673125619e40778229079202e425582350286248c44684c50206114c2ed8dbb037206c433087d10df20a240c9835f1161040e0dc8dfc81df0014087813708ba1114223847308ee11d41798927123217140778de31bae09341a98351070503be0d48e5b06a6398205cc005021e24ac09b8dc90aa6100c49240af8626247a056c58f144d02261fc851706610136044814b015a135c02683c50711013604484d70006040c37e8287086a02b42818137009a101420184870b8214cc22980af02ae319463881fb13263fd2026c10309ae022407780cb02460bc41778287009a11ac2838229077e0fb423b80b90ad5040e26b808901de032c09182f105de0bb4143804d08d602b41c58005021e000c28181371efe05e401b8515080a297c11482230216012c1ac847308ee16e4254852f0c922fd44f8871906c213145ad80b51372040c42640ef850e10d40568089000603bc279840508060f14243803708a6044c12f8f7d05e22d5a089c003006e08bc28181370a6617045ca815718ca31c40fd8ff481df135c143804d011211ac00185030a0e08a41ac8445088e11cc23b83ed0ad603bc17e825d04be16e450e80350b8503be26b822908ee11cc2818287045e10d40448137048a0bb417880b9143a055411185b9085a15d405ecf37028d02e604480030a0604dc01b81770a6a160a026c0ad011204dc0e98ec1022601341eb8123045203340658447048902b604480ad017a13b45c480cd1d8204dc02680cb14ae09142ea80b8817b04ec04485a1000a02b45868089017a03bc5a940ad811202b409d814b84a2033209dc4d707120f9a05ec3e704061764411834a815b022423584030676141c2b581d713fe1154002810f08be23440dc846c8113141c05684df0f6a2e2406180c51cc60224248813b03ad022605687b509be031406185df171204441698089090208a421984e11bdd02260028137000e141c50883c7091202246e48dcd0572372c0df83968113001408781b711a23d540438211011102b605e80ad000a04dc0e98b0d02260f5c1148479090a06aa05ec0ad000a000c28182d3017a0ae413c8a890296117c0b38685086608a407b840308020f1419b88d305360e1c1a88df90a662bfc0aa8398817b0014087813711a202f40db8405090210cc6e342d3800a043c09b8cfb19e209e446881b919f20f1c240843319ed02b6002810f000604dc003833b015a0b4c4ca892311a2049c26382c305f233d467d811719e22cf42458fe5037233dc67c868510be0f2c248828719e60fc4202840312321c5c3f4892506ae0d5435a42f9815a001408782d311a202f40db840508aa1a1424842d3800a02b4145849107fe0ae419d827904ee052c46e886105a6235a145c0050d0a20ea0a5c279036e33ea056c005000604dc0d781d3175a3b0424983cb02e20a6c15c80ad0922135c068822f02961d8c802834d00720fda056c2b9000a0a6c09b81d30aa2159419d80030a06141c202840107fe0a2c3f7833710e2204c4a6838704f202b46e18de9032e0e7215cc005026e2c7a145c0050742140c0018401066e0e1c1f8829b026e074c2a88b0d035e0a2c15c8211205e034215cc869122a243c80281270572131c33c861b095e0d3c82f428b880204dc0e981af045e052c802828b179a0be21e5c3dd07961242249c13703a615940028bad021e24942498005021e06bc48e83ff0922135c342845501a23cec117813119e9124e00285410c9624a2248c22907ce11e4241834a890313442404487800a001c28384ed09522842240c005095211be0b3822888db06dc67c446b800a1ed406684f5019511a600282791bfd117e002883a88ab04dc6e3444f94e208a20d5c5d916a505ce00185030a5e14d42b28173035600da221c8d711b20c4c469413982723fea21dc485019510ce00385071d890cee0028aba85e7000c2818339067611d41794431800a2a22216c095000a043c14d873711d10d660b384411df905fe1ac86e902fd10ae2ec8af70bbd107e0f781d105da0692208cb051e5a4102207cc6318f2056c629427d878e09f213fc3c904fd102e226812109f110260028da887ef14dc06843eb845211dc53843d98ca215bc757429b84f23792081c29b096228fc3618102879b066c21643c3826e05ea101c45504050eee758856f1d5909a61da8269066d0ece0d78680876313d450480ca8713111411442e9889e0ba4523436d942a0db41a5438784f237621bfc00516310db61b6822886f71dd41bac1950dbe1f021b7c0ed0a9e2d8a1b5c5d90b3e40d21b3c25b01b10d7e0fb8dc4866b391c72583ef1c990c6e0cb8af883eb)) (q (ReplayFast.packedGroup 6 0x28c22188d30826109c23e8351012a14bc57d833513ea2332051c017009a0f6c23481b90111016e00c8089002e013446f805b07b606e4234405b802e001402d805105360064026833b10be106421a8473068e042c39480c9122201661088fe080a3013400283d507be10f442f40218552079200cc04d080601441148019000e016404c805b0882008202cc04d0806014411480a307b60164220805a80b3005c00280588147100c02880190146001457d8229002e000c28180b9080e0384241847f01be047c73185010a6a0ce42dc80b105360e1c2ff85a28173001457d80cf0ac60bf42bf40a3802e100c02882290882117a044c2b9002d016e22f801680430014010856115f619ba010c2290042059c06640218bb2026c1148017009a0014001850300b60f8422a829b01a208bc07782ef019a120c23f80df023e0a0c19c85b9070e168c1a98021151101461458016803301340288121002e100c00c4051802e01340028051021609fc02cc85f08bd014623b888e80330fac22f4017809a001400c801700a20164335866d079e08a4223816301c9016602880170bb6177c23b801904760132028c0170b7a00642a8804d00fe00140878003000e016416f8051124e022427a80c9125626542668b2c80a3005c002810f0ba60144495408980b2005c00c8005021e17842ec8b0d0ac223440f0892480b3005c002810f0006001c02c892b09ea174c49089270146030c0758017003219ac02683cf045204ac33e80170b7a00642a8804d000a043c1ed856101220cec49287e912460ff404481cf123211ec48f40a3800a043c00b80591256174c27a804d003219ac00380a3019a02e41e780990452158414180df111a0ca405840b98ad20062051c007000a043c001899500b224ac27a89210032013403f824704c203ac05182c30ad22342051c4cb022e1b3c35e871a80b3005c2de80190aa2013403f8005021e000c003864f00a217640648995099a0162028c019009a0014087822f002e16f42a8807f0006001c2ea892109920144090899500b30b1c5964051809a0014028841b082e12ac23e827e80a3013400c8051026e371c0a486e70e0a169c00b80050be22b6c3b4821680a3193c00b85bd003215440268005021e000c09b8507035e0b141e7856b07b60f8c19d82291246131433087cd0f4e014441180fd07d612142fa888d00761bbc2074051800a043c00c804d07c608a41f080170b7a000c2818007124e17641438479101e10fc48c80eb1ba237741a889d8802f00640268005021e005c504892b00a2234426f83cf058a08a41ed809108ba1fa409681df00b2241406485631242217c12381ad04ba36ec49383f501ae23a202cc005021e005c504892b0032141c028804d07b60cec49184c511a202443f481df025a137c1e7822908ba0b142b586790aa204dc02c82350462050c330888d0f9a1f4407e81ff0f4e1be449385eb0bd2145410e817904ca23a202cc005021e005c504892b0032014402683db0676248c26288d101221fa40ef83cf09be154403f81dd08aa17141f5892680a3005c04b804c802f001408780171256014472884d916a50146002810f002e24ac0038003132a006402688d1013201641ed83e30ac21bc419d875d0ce2249422e892305de0bc40f084c7000a043c48288d1058600642a8804d00fe000c00381170d9e1b4435e8701038608c40a1888d05063dfc4d880ea802f001c002810f0006265400c8551009a01fc283864f099a0b1c02880a3028a1b3c36886d30d7a1c043e7865f002e234402c856b07b60f8c19d82291246183449489f31162076c0e180b91242033424283f48173006402683e304521174002810f07c224140018503000e10d4063828708ee1104075880f124e36ec6ee825b01b20c7c6e84017800e00140878003132a013403f813700a2028c48281450d9e1af436982c70cf2049c00c82cf16a6071c1228b57018e0bd40d6825d111a03ac49388e908e20d9c0be8977002e22c442387e900ce068a051c005021e006402685cb0b8a24844938477047501460038005021e000c4ca82c7099a00642a8804d00fe2cb200cc0b9009a001400c805115f6177c58684dd0d360b6402c843b0451014600c80b900a2137c0684051800a043c05c892100322414091892b0b96132433c81130146013403f88231232118409d827f04520cec08183f1080a100c1ff892311a21fa4492891d00a204b40f684af1fcd04ee05c8485019d048e26e866e8227001415982c10d3624aa051c005021e006449380a3103602e449089050b8e093c231804d01a2025c04888d10fd204b4089810303be035c13f811f11d1040e05c800510be040c22a411f88fe2d62089c1371c2a06e472740d78cfa087c10d86ca814702e406980ce8033001408780b9124201340018137000e035c04b809105a223443f4869b0186077c49580eb0cf20b1400c824516ae06b412e888d006a249c1fa88e9002e1c4c10d8c588033001408780b91242000c00380d7018603ac232804d012e2344168869b1256132404887e903be137c03f85bd15f6208c48c83fb0032028c35787490871035e1178005021e02e4490804d00fe000c00389950996035c34d892b058e051436786d30e9a1f3c07785bd15f61984066848504fe0f7c42f84551bba06e480284610871) (ReplayFast.packedGroup 6 0x5ec02685010a2a2e3417a80190b721924050806f01ae0d82037c8e904f6233202cc05b00d2111c002844100a213ac02c8031000611e401b844508e6140c431845d026e14d42e0863f005e008420785c10a0614d400180371122228c40487dd1106229c7ba8ac306ce0fec0ef82c50d7e1c4c34a80a5009606744d98880805f140c017406980a2016c27584f30062005c281834b00be262c06680cf07da15842ec81eb0ac614d450d405f80b600c40018503026e037c0b3847f023e2d2419c85b90a6a02c44518899110a35546b387370b3226144fa82eb1af9014602d80310006140c297805f02ae014401c806902ce11fc08f85b9016222144fa8d5480d301a40288031002e262c066811100dd01a6018800300be014401c81570a0614bc02d84790882170463c405180b60014028806908f2111c1d8406980a2016c275800500d21d7450480d080d300c41a5800500a22c3402f805b09e6005c00180070bba2bec120807102e201e401d8a1d019a02ec17b81f9050201ec563806901f101ee00b8003000e141c1cf80e900f501e6281852f01be059c23f811f0b7202c40f3888480e313ac00b8005000e02444c583db02ce12940b680fa80a3016c028803100be055c281852f00b6005c00280030a0e01c404885bf01262eac03c803b1316032c21a8863045e02ac81b84e90102321405b8c82815702ac63f8e7d0bfe3a4a03cc1570a0614bc06f80b1206e3692038c05b09d613cc018850700e211e406f834b14e615ac1f640718062016c02f80710a0614bc27584f3026e141c0d98a1d14e60bc42b5824507da1114067407189e60bf40708a1c80bf140c018852f00b613ac2798017000a000c09b850702f6037c531803703662f6c12f80cb019e046422383ed141215aa02dc031002e0014001850300b6044408d8119023a08a420183ff080a0cdc03780c501860d2c07285dd056a01c413585030062005c02d811d0452100c297811102321014037800307fe0cdc062834b0186177408d800501ca0ad40388b6f026e017c0bc850703ee07c4029856b19ae336464b8263197901c6281852f000604dc0ab80391c9639ac73f8e97190605642ff406f8a0614bc0028003026e00dc1e181570b8231946428c2503f609e4037405b802e000c003805b05fa0bd400c807f01e603ec1148285080a281451b405b8062005c0018503000e016c03f80f301f608a41428403080a14bc02f803901c6000c01c81570a0614bc19b8017000e03ec00280cd0b823214635827918f2246448e8413015d017e01881370a0205e40d982f716de28da02dc031000a140c09b805b09ae08a420183ff080a14bc02f80cb00e205e417882f7050101c600181f280bf140c29780050006031c164803705020f0c150829f00f2055c2e08053182d016e0028003000e0344164839505021764150829f05461bc452a83ff080a01d41714031802e0a1c20080310de208a42ec811d071a01fa018c287002e00140018007090611ec5c383a51316033408d80b300be097c5ab80310b7a17643178a5500e22594418895b01b2045407880e900ea054402d88551ec21b1447e4071802e0a1c241898b00be03ac0b8847b019a0e9412f803102362d5c2de80050bb229540598b870006140c09b800700e202b408a80f100ea03bc1be817903ee1c3402d80530b72180447940ef88f6120c1e18b1b01de145415f882680e3202c23d8483002e04dc003850701ce03a41cf807100b6256448f88d9104e22ec0f082b7051a28d43898515142d016e23d848308ba0014281813701de00541be817905ee1c342dc8649016a016a077c47b0906001428183c31efa145417b870d0b72192405a836081d713ac09b836d14c605ea06cc80b12ca256c4b8896b0ff60ff40e7405f874a11ec02f80b984ba0084111405f850e0e9400b84831316033408d80b3170e11ec00285030b72017c00c80e705020e5414f85d914aa079c22440b3800a04dc5868ec10bb2091202fc50308f616e400b82870906033408d83a5000a02cc52a85d90ac60bd4324805f0172035e05a8b5b0b2e256a05cc5030b7202e42ec85030b7224841fa8dae8173001413c8db080bf23dc47488f3119a1cd448088ff016a0adc25b805e8167140c23d85b90906005c143898b170e079c46681370442359a056c401002e001409b800701f2275407a801905ee137c0bb817906fa08a2051c685089d022613c80ac80ff005c00384d11289016e40387670eaa231202cc5610cdd013609b83c303e205cc0d681768033001417782f50501005e00c804d012e06bc0448017000a01641a6828701a203341178483200a0f7c14d4059809a006404980a3035e022400b800500062eac14d805b086a20940aa81590072016202dc05b009a006404b8005161a06bc03f80d1019a2d4c2ec82cf090a08a411d84c113a602ca02dc017000a01345d5829b0032024c04b81af0112000c28183e309ae034416784c1020a00e4299805902fe016a051c431002d016e00b800504f237e202cc017000a2dda028c4470bb1006600b845f00b6005c02680050d0a014414d80190676217c20c843508e60d1c114810b0e520f3c0648ae908d2028c2a980591229028e00b8089068e1cb47fa821109f9006600b800500a20a6c00c804d0006140c13f843307b62e1c07b8337070e)))) (q (q (q (ReplayFast.packedGroup 6 0x1846ec80071b6d01fe76e8ee100fd01860308d4081b3163c2c48e0281af065c36f868f027e082c0c440c98b1e41c2027c4fb08a6087c20e804f0835031e2c78df08007000c12a40c5800618d2061c0030b5902f60018a748177000c84240b98006282a05bc00302a502d6001818e807f000c01f40b380063bc2058c0030a3d02be0019020815b000c2f240ab800641aa052c0030f61028e0018f9e8127000c3d4408d80063f6a034c0031f45017e0018ebe80b7000c2854053832e014a018c1b900bd00666a08031007634fc00c86ed05fe016a030cd3f159200ea02dc003061e3d4402d8dd3011a375202dc3a900b6056c0cb89c50a9a0d442b78de080b701a46f940199b6e36f41d480191b720d4472b40318062350201cc74700c100c6018803b1a7e00e401382ff00060c3c7a880930752065c0b0805b1bf500e66db82ff00060ea41878f511b7e06e400c8db9071e017c39d4031807634fc01c8dd1006236ea029c3a906de107416e8fb70c7608644f4403180a637741d4850d0bde065c0b0836f1bda107433186111dda176c21a871f045e00c2029c0030616147c6f68b550372310c0cb89ec8073000c286803b1a7e0c3c7a8802700a600e40cb80a1187e09d462340a1832e05643078e5e8073114c01c841a812737546e7807783722c14038c6f700bf1e045a340538bde36dc6dc83a900e208bc5588f04807734e46a48d3700b2017c01d805300ee3f847678235028e056c6a140918d1a377a029c05f00b234dc01d858d0122014c6f5409180b2024402f403b814200ec1bc80928077352c14a8f390a1e024c0078235028e055429a8c4f007502866a084290332024a04ac32d1bce422a049c58d184e014611a805080df13f4785806f072102468458de7148902362b781b90dc9016602c8d48810306e48128ed11609017e02f8d3a80ff09e4808406f832e2f8436a405f80be01bc7028dc1000f065c003407b843e351a037c05f00dd01de2c2858b1c0501be69f807700de2c546f883a9032e403c36a86151f7101e609c821680ef36ec6e1858b214d01d63a386dc80e3000c28f8dbf0bce06e4344873a80bf34fc02f80591bc637046e58dd700e237dc0ad83a90ee6148c78986e10e4a3b5436f82071e4901c60018dc11bde0c3c1d490710a26147c0348dfc80df163453d82ac80d3065c0b040678b1a41c202fc0590dda37ba029c15b00a5016e534806080b3167469f4053846a3fea028c1591ff5008e067815500450136001830f048614a420d85df009a142a027c36b009b134c31584aa8073000c18782551fb618ac5934037862a1e7c0fa40318e523b3c1a289f7028d00be1f78aa30ee900867de8346803b000c148401987520ba200bc4c313a1002e001800a800f163c13c8fb8800b133c71c4003800a001c017801d000608a402686468007005c01080310006001c00c801d035a001409b83ff080a00e401b80530c960bdc0bb85c1181101365d28018803b007400bc007005e00840188019035a005c09b8507034e0c1c01c822908ee0d2c4c580cd019e0fb452b85630ba617d4573856a8073001c172401d8072001c0178021006200640d6822908ba11dc23e834b019a033c05185630bea17c40d983c302ba02544758815115a23fc42188f3110a095c00e8299096e036a01cc0170006100c1ff840500a1001e003803909ae006423b822907fe100c0278016800f008401880030072135c00c84770452101401b83ff0806140c43181ad000a001c51b822300ee07a429986050c0e114c217877a807300840188019035a005c00280070a0e0d2c06680cf023a039c07485630ba6106c2de80390716284411485f50be201340d9815d044a192447488ff11f2240413b848c809b000c0108019002e00c4066811d01d2001c2838039142208a40d680cf0ac617c42fa841b01ce262c1a5813705ee041c15582a7175a297c01b815d00dd00e600c81ad004200c400b80cd019e158c2e9811d13160d2c1f381d7080604a2010c019050e00844114031800e00c40628017007203d40798019090a0354001800709ae08a41ff840500ea100c02640398032121401884d704520ffc20180170072013e08382ab055e0b8a01cc019090a00c426b8229080a0ffc0d68003000e28dc03b826f01c500c600c8485006208a4010c07f00420a8401740318062005c0028003000e100c1ff84050072013c56e808d00a33e4c171404f8062000c00383ff080a01d401c84030032005c00281370a0e069c029804d0c960bb417b82a31df203cc07c811903b22eb42b58133021a12cc29888de809b069c171403189de0062017c017000e047426880f48043005c002811d00fe03441648280803300c402d801908f20d2c02f401980a20064100805b09e600c4001802f0076064402d802f000600c401d80510032080400b80050a0604dc0bc804f0a2a013408d811914aa061402c80cf08e600842dc864700ce02d406b88f280cf04dc41a8ce9036e35b202cc0c90bb207aa026c019000600c4017803b009e055402d8a63002e140c00380cd019610d42398447088208bc5ab839505da03cc11185b9146e019c2ba806f017a1cda017c01900a2016c0188017070a02445d5898b019611cc220804d017200ba026c25f0a01006602d8031000a000c281813700d211e4239803700b2) (ReplayFast.packedGroup 6 0x90c0118a948273046419f87ba80fb01f46ac40ff89122922077c24308a63ae205fc5850d1901f603e800500fa3554077833d03ae03fc02f80bf1a9a12242508abd0bed03fe07f800502ce01bc211805d014a32746ad8d570b1204e20b3c0a51852337464e81bf013a021435486a70e561bdc1a390c5086a1db46af40ff81fe0012093cc590063163c13c8651006103fe08c805f017e12242508f071abe10d42c782790062092c3288d5c81df01f46a940bf861202f203ecd5900fa35540b18d3680fb35540b381270a1e01741bf816b00820ee400880ef02e203fc1b9822900fa135c50380bf154d05ae6ad8abd0b121dd4347840d0311049e0b3816b00820ee4305817102e616247f0878102ea049c66e41759c9a34342b78a2282e7394c0948d0882e30044520416b9aae356c206856f02d634dc75d8d5e82db17e412c416b860218f42a541679ab235340758d5f03720d8a0b1c49f14890586241898a82bb0114005415b89fa1cb439182368263127c20c841b08e609fa024c1c102fd00ce01986ed1aa900ce024803301420572024c15702b604c437680a5079a01220adc157026202941bd86ed194d04c63768ad31aed00ce1c580330261055e1c5800482631bb4619402f805e31ea030c3ab147500ce01986ed05fe092202bc215042604c2019c6ed02ae00cc0b0806102c60eac0ad80571c8a09e479d81b70372340c1f08e4080af1bb402b878315aa2b6c1b889c702aa05aa0adc6ed02b60324722415b82b605aa0b1c6ed196e33542c782791d9633440b18ccf14da0f8422c8c9105ae334a0b1c58f0db10186376806082c30c2c0578004806700cc0aec6ed1acd054e0ca8188806700cc0ab815320e2055e3768d7680671de454a824300661c2a0a9c6ed0f061bb40a9858d1c85054e376802715a62cda0a8c58d1cf5052e08c80430146262c3dd80dd004a09141678098828f12ac0a2c11909f1050617f8408827712245d1413983361412040c589010104de0d08b828267127c0238ec48257046c6524129837e0d8a093c2790e4d04962c6858f1a69048e2c785891a65047e0df8410823b06bc1b1411b84f2292a08bc58d0b1234c208ac58d0b1e39ba089c42504f903a60128c5c81c338842938e22818b16343ba40619aaa009e07580e1000a009c074814100c20c3c250876d086a02f406280af04d9018601380611b350386030802701d600146cd84a113fe361a05ac4a1017900ae021806e804f042c01584a1061e03a4013805180be02f2013c10b00561db421a84a1061e03a40758051004e02d408980e11859044e3b6843520b6107453b845318761634535402781d2042c01580b5004e0284617410f833e416a028c76d20b6107421a80b500a235d453b8c3080a3360c278805101cb16346cb40e182b203160218119014602e405e806501c2026205ac30f094202cc05e40758f2e0812015c0e90216010c015806f1866056402f8ca7032a2e7c1098e5e805700ac6bb8c3301d636440cb807480a330c40288d968057042c08780c501ca03a40218ca7023200ac05780a7013206bc088858d0b1236846cf80b5031904467f0820f1dc503966bb810300ad031608780e901ca031407440e59aee06541d58d8507c241dc0728d9c821f03ac6c840b58bde010c0a08119013206bc092835d016a198c0e840c59b0a0314653410d81c63fba085c0eb000904162c48ea480c3018436c40e981d203ac002810519ce1db42298cea820b03a42c680eb026a3392081c19500930854106804880af1dd427e86a50dbe1c8c78580568203114c6c640fd88a639d202bc19507562e8c09f8057063a0c64256821f0436040423386c9084103e67988b0481ef0c3c152845309f616a430840f3886a1ce420b8efb0dc503c61d58a8e816b17bc593901d0bb5024e29c809302e202d203ac075037903be287837701fd03b6007803e81d3065c07440eb8a7a0c3404840e98646084c831406d861a08fc25180a300da02e2073c4a3008a046457540e58df63caa071c353215503860d78824817f01f41db80be818f0c3405940018c2e1a0c19384250002113413440c3864e1a0c24e844b078e200a055c58d0b1e3812030c20d04262b8202cc58d046a0a4a00cc3530031001602c8005009a350202cc05900c102560e2907e809b114c026409185fe016a030cd37000a00ee01d80071c09013e36e8707027a416410b403b9a960a5436f868f0f6500c6310839280330d0c7e0872b083a1cf484b40059a72350400280190076018402784fb08a6109420d8031095502067d58252809f018401d804f000a006469f8d370102056c18484fb08a6109420d842b0c56016c2d48a85045e036c7fd40819bea16240484077884601be184800f0015018601d84e30031013e3768d408063134c2154005803200ec69f80311a6e00146f880c700c1001669b8031015600146a38589009d0016214809506e6422c002841880c340d43ba8f1d0d1e065c03781bd0742272462140318a1e0c2469f82a500c2020403b80c30a1e0c24152803101b716246a340319fc234f40188d44818717bc214808f16c603b411180c304ba176a03bcded00ee3772040c86d06d2310c6f68159010101862878309054a36ec6df8369037236e401886f70e761e541c78f2b195a0e841b28011066e27bc3c340198032)) (q (ReplayFast.packedGroup 6 0x2b421a80b502323ea405c806504e602640d790150315007e00f803b1e3e0554017858d00e200b45da831a80e300bc0548108805f00d401d838b00e200d41c58005005e007c04a82790ca6007a04ac9eb1b660ab478e8eea803f1ddc01a838b00261bb400f809700e30014016cf1f039a004c02180ad00e20464814401f806a0e2c00280130dda00d405480c11e3e055438e822f039a05bc3408095008602b408c8099005a05cc7f883cf07c6026c24482730452110406680d307261cec39f869f0e0a085c00f89848183000c7168e311c66039471740a9806a0e2c002802f806a0e2c009830f0a1a016c29f81cd02de1a0438e8095008602b401781191fe205cc06a82c9030a004c18780b3007a04640bb810713763b6414e8bfc806b02a40098141002600d407386ed018216243484051861e1db482d84a1023202d4226844100a20bea073c0131db60f6c00986ed01ce087c2c881090acd039e2c88109000638b47198e3101cb194413c863d0ee21edc30e4035806a36540098edb07b6042437680e500263b6c03f8db081cb000c71740c18006389a01ac0c10069035e1a9876d02e2416a060c0a90182039405480c101ae004c3768d8300261e643ba830f06ea30c40598ca481af35d4009842920b6001201ac0a90182004c3768e271c76000c2c6840901762bc470d815b000a00d44e140c19db6004a054c03b07b602a47bb803b07b6354a01dc03b00260c3c29f8090815316342c78ea88077004c0548131007502a600986ed012f000c033403380663642033c1451c5900e601c8e8e8027004c5598d5480570dd4078402996222c4c38b40139aaa004c0158d910052054406b83a915e500a6014813520e239ea015c00500ce0fa40158197005e06bc76b406d8b3a363201ac1cd159e072c0544013806a0c3401480130166039c6a04013948200a4009806d1a8100d601a802880cf16346d04035806a3502022cfab01f500d6022806f07d2025c017c119005b010c04c8165029d00a6014803307aa3642014c02f000a00a403381cd0d0200bc0164029805e00a43c18d910f72046402180348053072402181190296090c54a8029049605a4133845707ca0ffc2528a9702b9019e08c8043005e059c01acfa902ba03d40838178801b029c0068034805b07345678f1f0e3a01c41168043023205cc04c8067005a262a038cf1f039a010c0c081fd209900be6a083db005d00a6014814a805f367418680c10166052c06083e9061a02cc520802f07d201c46c240fb985e41046c340718f06055c6bb402f861a01c424c83c9045203ec6c28783028a15447f08729027235dc6d186db130600ba09cc50d02d903ee4d48160818336142a88a41018200a43c1827f1fc2037c3948fcb131503060bd8045023203ec24c85511482004c0a58783027208f40b583c905ee030404c81af09ce3f843c085590ab60f641dd417b808a04641cd80fb81f603d41508179953a0a020b9c0fb045603d20b5c28113f1059e03384a509d6157a0aec11900862a4c7d44157a15a366a0a2c5510289052e08c824304962a7c6ed4145800635543768d50824f0c3c0ae410f8b12163c72940ff8b1e38f205ec30f0166114c0a284fa80fb037c223898a80cf133c2524031836e00c4863400380063562024c45304862a5480680ee8043109c53c4003817a000c024838b1aaa01f407f80670042043c229876d000900861c580210009043e6858cfd0062055a033c0bd00920e2c6aa806717920132033c07d1aaa012400180bd01fe019c03e8d55009202f400180ff1a6e00860df86090eda10d416d8f071e0a0d1c01082bb074e043a033c0671a1503fe3048cff037e03fc20d843505b63c1c782834700420aec257810f8e563e1456840ff8716032e2508004817b01240018d5500fa02f456480ca81c3114c52d8a9504960b540b340bd9c4a33fc13c80e101fe0a3a018c7890009000e6aa830f021e02cc00180b51a6d000e024838b000a3554087816b009201f4093830f0062357c13c8d5d08a613ec524898b083a11fc2449027214217dc0018e0e806302cc2de814b086a055c70b8031091202f20abc1b9218d049e6aa830f0146043c0598049005205cc2448d5d0b1a3c42087c16b0092355403e8127021e055a093c38b000a0c3c093817909120e4c783873b086a1ca476787bb0db608bc7648c4a82f3028c0388012824f357c077817709120e4c39d87290db6049a0bbc30f014601c40b9c30f017901260248d52816b0c3c05a4049809235540b98d3682eb114c52d8a491b26092a0b9c49f1492011c30b80cb82f6357a024c049003a35540658d36809301246a94171886a0b9a038c119007a3ea405c82a100ca0a041658098809305ac6aa807d02ee05c40b9817902ea09e417f8db5187a33bc0dc8049167201c46de41798116127c524817882e705cc0be817581d6370a0b9c171008e127c30b8a4902e6163c13c81750e4e342a0b9ce171a1a015c0b9417d84f2163c7658db482ef05dc077808b02e205e60bc817b84f235742938cdc82f3316c72a83530b1a2da20bbcd37002600fa0bac527166232220b9c4ff18b505c60988d3682d701f46a740cb861e127c05e4097812e05aa014c24314b62a54065823900520d2408c81d48197090c54a8029019505ae02384a315d5059e73281688047) (ReplayFast.packedGroup 6 0x38401480010036008c085803720b610741668aaf007200ac2ce8c96807334846478375018900de01b80e11a3500de166859d1a2d00a65218023003600040148037000a2abc838837b194900de01b8aaf1a7500de6ba9047194100a617f80b700020074206807306f632a2011ca430046006c6bb90711b21008e0008d41061a02bc1bd8ca68037008c00d80010052162466d8aaf00ee325408b819515bd00a60118001003600dc5578077013e40d478e8028806f008c66d4029952204fa011c03300460e2c00d8001005216342c4800500ee01143b684531b5d00a600782ff0759008e011801b000201740148005155e01dc01b858d0b12163c08280f71d4d00de6ca821f201606545104029801e00fc016806501b200a2016c511016d00a67d58028804700cc00d800100ba003c0118589005a2abc01f8077199a3a7c75181a1064900b601980010036008c007812f01b5008e007802d007e008c030402da06a3c7403b8029832e01ec09f401b8066000400d800f05fe290c1d6401b9a8200040768d90802f0e7c1eb8b6d14020ed2000c01b000200cc00b8ce70052306c01687990b1a163c024402d800e3472014cc1b01ae338200bc01b002e00040198511005a422c214806d086a416c60d80370072163c09280291a5d00e676e8ee1190e2c24676402d99ce006e0008033003600b434682ff007210240778b16807300e43b684351dd2163410a82db009900e60778b170d1900b600b801b000200cc0168039009e01860038d98809f30c406b8d748073011c30b849f083610d401c404d81de36b201cc0ef162e3ba2016c163085201b482d8d990b1e04aa014c5ef0b66023c325401b8036001c6d1401b8066005c016801b0c12290c4ee877509fa3ba478886ad0e5a130c2578343091e018423083f30ea204b401487170db62efa00dc0bb1b3a006c619402d8066364417f8c330036013200bc02d002e00040198ce90b12008c01c404981de34d201cc589043e40d43b88f1d0e0a04f40aa8ced04f20d8c10b81af029900b60198039002e00b42c4868c805b00cc0008017009200b40778108805b00cc0008017007201240278c39005a35f2027c0011b62029408d8caa80931db421a802305fe085420482db1b5501162c78db0807300cc0008017007236540248589004740bc3b6401799ce00cc022804f1b3e087c6bb8c3306a6043453783a70746005c36e813d02aa2a546d0401786a61cb435087231e160d0414b8a81072610d4261801700461d245f68bef0e2d013e01c8d90808b00e400083091b3e364470e821f009e011403186dd1fde04fc09e819502aa2a5466940638d563c2c1c78393095e329c04e805300c1013e2c4821f009d0186042808303763e12027c197026a03e409f81af0dba3c2c3ca8a5b19a5013605b8d9c808b30540298c7c8073000401c82cd008a012610f8197165e04fc0778f1d055a36ca022c2cd000e36c201cc039008a2cbc6d1404580723acc3b48a6680730c3429e82ff044d006e0cb81b500c600e437a801b1ff900e60df82710369000666d80050066350401c82ff016e000402280490b1e09e43938799188d0126624817501561e62022c0b7067a2dac045832b1a8a103403140018002352c13c8d4505b610d48458d3a8003000469d40399a8200cc01c82ff1a8e087c2c4837f1a9609e461380e3009d00e669d8d4700022cbc6a5400185fe0002019c0390066354201cc03319c601340248033008a001455780391b06363c6518b09032a1bec37a87231e163c748368d8b00ee19646b94049806600e40248d8f162e01fa029cb09032a3cba026c0331b0901160198039008a01046c28d8f1a7a163c24f8ec50a76065c0398d88809303bc6c24045806600e46c78ca30077163c08d4033809a00cc01c803b0dda0f4c6ce403b82521bb46d14039807600e4714814100cd00e601d8ce301d600ec02280490072042c030805d155e39c4741859d00a63a42030cd8300c216741c082431d2101b6008812e8073012402280eb0076360c002806d00ba2abc01c406d808a03ac01d8d83000a018471f803880c303bc0364049808a03ac01d804900c200140388095010202ec0a08c6f013639c2038c00500e202565578d8480e301c4040c1411d1501c60a08c6f01023a3a030c049008a03ac01d806102162abc0388e8a80c3018404a8d731b0e026e0af835b065d0256639826318e1018671f800480930114075803b1d063a140a0804918da2abc0024049823e3a1a022c03b194600ec02280eb05fe00140248d83034e0f040308409015101860ca80610eda416c20e802b0b3a03f2024c2ff000a360c1e080490812026a024c19500920252054c1951ce200e41d588b90161018673880611d19026e0d381951ce20bfc1d588b90549025674583251d1900e601c8e70808b00ec65180eb007601146c1805d00aa30ba024c76d0b3a0402022c03b0092040c6c28077008901c61318e8c809303ac01d807105fe065418482a5214a0122038c5891b1501960898326809b1bb4673403b807600ca024c04919960ebc744404999963a6409b8e9480671bb4019403b85fe0c0a01ac02b06ea10743a1813b083100be009801f0092049c0268049015900b61d4868a803f00d400f802d00261bb4036402d803e00d41c5800500260c3c3b684a10086))) (q (q (ReplayFast.packedGroup 5 0x12004c01f014e0c3c007800d01ba037c00480370232350201bc30f0616034426b845a801b029c187800f001a0c5c70989ab019e00dc004c009048900de06e8548803f012c00a8033061e007c02b8ac0803f0c3c185830d1b22361400f8ce68013002416782d1013100d6091800119be00ce013800a805b00b405a4023804611041da40318eea08d413c868f0e1201e4532402f807a029c063802f209a026409083e507fe178a017c031005e0c8455c8401077900be0f8802e806307bc017c1d105da069455b8320805b0c3c05981191db2110411d402b80fa08ea014c4fb08a6292420581468047127c5b68414803f3b7439e8fe11d9e1a9c39481b720c641d47888ee9071e0d0c17082330986021404383f303c6326a00dc4531db1005e2c78da2802700bc0004011803e0002007c0130001002e66e8d550dda3544001800b002214ec00b8d368017000c00886ed0002003c00584530125002e0058e0b011238f2007cd4d001e00c46ae40118dda025c187801105fe0a92008c6ed002238cc37680110002022470440118002004400d80c3061e0a9401181b700523b8c13980cb125d00a600080110036030c18782a500ae008e7038e0b0d1a0c442c48b0a80370004187801b004606dc1b18e3d0a76016c2288dc28047006c1878e0b0a76024200dc011003606dc01483631c4a0f441d4802320e100a61b18e2506223932011c10f069a1dbc035401b9c2e032470340118dda004470480591c610046011801101d6006c29c830f00520234515868c8053016471183111c95004670a859d0021008e00787771c2e381c13c8edd09fa3b8439e8aef0bce32bc705801d01c6312a00dc0591c75004670582cd1b69003e0db805906c63952005c2b1021e1a32000c00b00023372005c0010046003c00d800b006600146af8d4f0022006c5578001001e00cc2c790ad005200ac08e868080572cec71b40298b1e27741b183b31c6d00466a980191851003e0198001000614ec00d8133000234da005c01b0016008c0198001001e0004005801b00661a346a9400f821e0ac407f400b804600cc0008003005a043c005800f007e0074014400b80560044005830900d20012015c00b0002354c64e80551851002e184802b00220104005402b80660004001853b003600ac00bc047093e005a015c001004600a66e18cad04f22cc2011c01b006600040a0800280373554000c02b004600a400d8001007200dc0028aaf0092163c69180351931012676e90350e7a3bec32c837b191d00de68e858f000a2abc01b4039956600040158029003a04943ba8375190d00de08d8c8c8057008c0a080230002) (ReplayFast.packedGroup 4 0x6400f8d608013004c0018d4d1aca0024006803b1ae2006c6b0400d875600ba004c0090006004c64f400b804235b40288589043e35c4029800f1ac213fc615800d193d000e00a81af061e00b400580510262413c20280250006043c1f184fd0e5a0d1c21a846f131500960d780a3209e01d40ac81430066011408c804309fa1cb41a38435131600940748c770f7203d2019c589043e00cc3ba400b836e002c01a8ce900ea1dd410f814300671b7c384813f0306085a016c015035e00b4010c021209e12544f3402d802a06dc005807502b2306c019800b002a06dc67680090076321a00ac015022208541098ed2802b00540098d4d1856002464f8195030e1bd47708f1d027e083476e4015802a004c01c801b01ae358200dc2cd003e359200ac0a10016000c00a8119005a006c01b8d5d046a3b4a01cc363006e062c37b8ecf002635c40a482131dc500de13c8037002635c201bc215022100c6376806f1ae500767f08729060a127c1d083470f223b7a002c01d00120012017c38f01e63c12011c3d7004500ae2c58030803f007c6b680bf1ade292424485891e21007e00f908b08823104522401fa11610a428882870665003e02f8c9e80130024057400d81660026004830f001e359a004c01f061e003c184830b005e007c004802b061a)) (q (ReplayFast.packedGroup 2 0xac6c740018dda000c6a88a490942363c13c80090002338c6b181b7007100263768a49093e360c2508489008602f40148ca313b600c2001c2ff002600540d780031a9a002c66f81bf0012127c1bf8a49022a35ac29d8305004600746b040098026000c6b280090019003e36f868f131208240a9400d9856) (q (ReplayFast.packedGroup 1 0x2e0038001001e329a004c003004e001a001c0130005001e0008d548007359c000c0011a6e042c0038d4a80031bb40018d51000200446c68d63004e) (ReplayFast.packedGroup 0 0x380030142000461980050002002400580170ee9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30325 : (runProg 6 (evenMask 217) (s30325,get4 s30325 0) p30325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h25 h50 h51 h54 h67 h74 h75 h82 h85 h89 h103 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u39 := (R u103 Z1977 103)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have good : Claims4 f s30325 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4050,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1247 96),Z5316,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6700,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z3100,(R Z7486 u13 13),Z3100,Z3100⟩⟩,⟨⟨Z308,Z4254,Z308,Z308⟩,⟨(R (R Z1514 u85 85) u89 89),Z5597,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),Z6871,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7764,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4466,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1655 96),Z5950,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2509 113),(R Z7086 u82 82),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3540⟩,⟨⟨(R Z1041 u82 82),Z4733,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1866,(R Z6348 u13 13),Z1866,Z1866⟩,⟨Z2891,(R (R Z7256 u10 10) u74 74),Z2891,Z2891⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4084,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1333 u10 10),Z5398,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2159 u10 10) u41 41),Z6739,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R Z3131 u53 53),(R Z7527 u82 82),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z377,Z4298,Z377,Z377⟩,⟨(R u96 Z1548 96),Z5743,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2340,(R (R Z6907 u10 10) u74 74),Z2340,Z2340⟩,⟨Z3357,Z7806,Z3357,Z3357⟩⟩,⟨⟨(R u75 Z768 75),Z4530,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1750,(R Z6044 u13 13),Z1750,Z1750⟩,⟨(R (R Z2650 u50 50) u51 51),Z7150,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3635⟩,⟨⟨(R u54 Z1114 54),Z4809,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1924,(R Z6392 u82 82),Z1924,Z1924⟩,⟨(R Z2971 u50 50),(R (R (R Z7276 u10 10) u41 41) u74 74),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u75 Z1405 75),Z5443,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2219 75),(R Z6784 u13 13),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u54 Z3167 54),(R (R Z7548 u41 41) u82 82),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z405,Z4350,Z405,Z405⟩,⟨(R u32 Z1579 32),Z5785,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2401,Z6962,Z2401,Z2401⟩,Z3437⟩,⟨⟨Z936,Z4588,Z936,Z936⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z6129,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩,⟨(R u54 Z2748 54),(R (R (R (R Z7195 u10 10) u13 13) u41 41) u74 74),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3668⟩,⟨⟨Z1167,Z4955,Z1167,Z1167⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6544 u41 41),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3002,(R (R Z7409 u13 13) u82 82),Z3002,Z3002⟩,Z3875⟩⟩,⟨⟨⟨Z282,Z4198,Z282,Z282⟩,⟨(R u96 Z1445 96),Z5477,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),Z6810,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3236,Z7603,Z3236,Z3236⟩⟩,⟨⟨(R u75 Z601 75),Z4410,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1630 32),Z5850,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2437 112),(R (R Z7043 u10 10) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3498⟩,⟨⟨Z1009,Z4674,Z1009,Z1009⟩,⟨Z1840,(R (R (R Z6206 u10 10) u41 41) u74 74),Z1840,Z1840⟩,⟨(R u103 Z2821 103),(R (R Z7217 u10 10) u74 74),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3760⟩,⟨⟨(R u32 Z1210 32),Z5163,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u103 Z2022 103),Z6620,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3052,(R Z7457 u13 13),Z3052,Z3052⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4058,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u25 (R u9 Z1260 9) 25),Z5368,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R u112 Z2070 112),(R (R Z6714 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3105,(R Z7492 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z328,Z4266,Z328,Z328⟩,⟨Z1519,Z5652,Z1519,Z1519⟩,⟨Z2295,(R Z6887 u82 82),Z2295,Z2295⟩,⟨Z3320,Z7773,Z3320,Z3320⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4478,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5980,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7092 u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3561⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4740,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1870,(R Z6362 u82 82),Z1870,Z1870⟩,⟨(R u49 (R u25 Z2902 25) 49),(R (R Z7261 u10 10) u74 74),(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩,Z3825⟩⟩,⟨⟨⟨Z181,Z4096,Z181,Z181⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5410,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2170,(R (R (R Z6750 u10 10) u74 74) u82 82),Z2170,Z2170⟩,⟨Z3141,(R (R Z7532 u41 41) u82 82),Z3141,Z3141⟩⟩,⟨⟨Z382,Z4312,Z382,Z382⟩,⟨(R u96 Z1558 96),Z5748,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u110 110),(R (R Z6913 u10 10) u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3385,Z7817,Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4546,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1754,Z6062,Z1754,Z1754⟩,⟨Z2669,Z7159,Z2669,Z2669⟩,Z3644⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4901,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1930 54),Z6410,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2986,(R (R Z7281 u10 10) u74 74),Z2986,Z2986⟩,Z3861⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4150,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1414 32),Z5455,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,(R Z6792 u13 13),Z2226,Z2226⟩,⟨(R Z3206 u118 118),(R Z7554 u82 82),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u75 Z557 75),Z4366,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1599 96),Z5798,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),Z6969,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3458⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4602,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u103 Z1796 103),Z6153,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R (R (R Z7200 u10 10) u13 13) u74 74),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,Z3716⟩,⟨⟨Z1191,Z5056,Z1191,Z1191⟩,⟨(R u103 Z2007 103),Z6564,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z3011,(R Z7419 u13 13),Z3011,Z3011⟩,Z3880⟩⟩,⟨⟨⟨Z288,Z4206,Z288,Z288⟩,⟨(R u96 Z1452 96),Z5501,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z6841 u41 41),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3252,Z7620,Z3252,Z3252⟩⟩,⟨⟨Z648,Z4426,Z648,Z648⟩,⟨(R u32 Z1639 32),Z5863,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2471 48),(R (R Z7050 u10 10) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3505⟩,⟨⟨Z1021,Z4690,Z1021,Z1021⟩,⟨Z1847,(R (R Z6224 u10 10) u74 74),Z1847,Z1847⟩,⟨(R u103 Z2833 103),(R (R Z7221 u10 10) u74 74),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3764⟩,⟨⟨(R u32 Z1218 32),Z5187,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u103 Z2026 103),(R Z6640 u41 41),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z3075,(R Z7467 u13 13),Z3075,Z3075⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u25 Z1267 25),Z5372,(R u25 Z1267 25),(R u25 Z1267 25)⟩,⟨(R u112 Z2076 112),Z6722,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3111,(R Z7497 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u103 Z335 103),Z4274,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u32 Z1530 32),Z5704,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2319 u13 13),(R Z6894 u41 41),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3331,(R Z7780 u41 41),Z3331,Z3331⟩⟩,⟨⟨Z724,Z4498,Z724,Z724⟩,⟨Z1712,(R Z6001 u41 41),Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z7099,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z4770,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6372 u82 82),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2946,(R (R (R Z7265 u10 10) u41 41) u74 74),Z2946,Z2946⟩,Z3831⟩⟩,⟨⟨⟨Z186,Z4110,Z186,Z186⟩,⟨(R u25 Z1362 25),Z5414,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z6756 u10 10) u74 74),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R Z3152 u121 121),(R Z7537 u82 82),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z389,Z4326,Z389,Z389⟩,⟨Z1570,Z5757,Z1570,Z1570⟩,⟨(R u48 Z2351 48),(R Z6949 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3394,(R Z7828 u41 41),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4562,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1758,(R Z6074 u41 41),Z1758,Z1758⟩,⟨(R Z2676 u115 115),Z7170,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3654⟩,⟨⟨(R u21 Z1149 21),Z4907,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u54 Z1941 54),(R Z6424 u41 41),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2992,(R (R Z7291 u10 10) u74 74),Z2992,Z2992⟩,Z3866⟩⟩,⟨⟨⟨Z263,Z4170,Z263,Z263⟩,⟨(R u32 Z1424 32),Z5461,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2230 75),(R Z6798 u82 82),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3222,(R Z7564 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4378,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1604 96),Z5807,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 (R u103 Z2429 103) 112),(R Z7018 u41 41),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,Z3464⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4614,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1821,(R (R (R Z6180 u10 10) u74 74) u82 82),Z1821,Z1821⟩,⟨Z2787,(R (R (R Z7206 u10 10) u74 74) u82 82),Z2787,Z2787⟩,Z3733⟩,⟨⟨(R Z1196 u85 85),Z5063,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u103 Z2014 103),Z6580,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z3031,(R (R Z7446 u13 13) u41 41),Z3031,Z3031⟩,Z3886⟩⟩,⟨⟨⟨Z293,Z4218,Z293,Z293⟩,⟨Z1463,Z5506,Z1463,Z1463⟩,⟨(R u48 Z2261 48),Z6850,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3260,(R Z7734 u41 41),Z3260,Z3260⟩⟩,⟨⟨Z660,Z4436,Z660,Z660⟩,⟨(R u96 Z1645 96),Z5867,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R Z7069 u13 13),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3514⟩,⟨⟨Z1025,Z4710,Z1025,Z1025⟩,⟨Z1854,(R (R Z6296 u13 13) u82 82),Z1854,Z1854⟩,⟨(R u54 Z2843 54),(R (R Z7226 u10 10) u74 74),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z3771⟩,⟨⟨(R u96 Z1232 96),Z5213,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,(R Z6648 u41 41),Z2030,Z2030⟩,⟨Z3081,(R (R Z7473 u13 13) u41 41),Z3081,Z3081⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨Z159,Z4076,Z159,Z159⟩,⟨Z1307,Z5383,Z1307,Z1307⟩,⟨(R (R Z2134 u73 73) u121 121),Z6729,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3118,(R Z7522 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R Z347 u67 67),Z4286,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1534 32),Z5715,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2336,Z6900,Z2336,Z2336⟩,⟨Z3339,Z7791,Z3339,Z3339⟩⟩,⟨⟨(R u75 Z761 75),Z4514,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6028,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2646,Z7133,Z2646,Z2646⟩,Z3619⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z4780,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u103 Z1901 103),(R Z6380 u82 82),(R u103 Z1901 103),(R u103 Z1901 103)⟩,⟨Z2962,(R (R Z7271 u10 10) u74 74),Z2962,Z2962⟩,Z3847⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4122,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u75 Z1394 75),Z5421,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R Z6761 u10 10) u74 74),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨(R Z3157 u121 121),(R Z7543 u82 82),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z400,Z4336,Z400,Z400⟩,⟨(R u32 Z1575 32),Z5779,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R Z6953 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3432,Z7842,Z3432,Z3432⟩⟩,⟨⟨Z894,Z4574,Z894,Z894⟩,⟨Z1762,Z6096,Z1762,Z1762⟩,⟨(R u113 Z2718 113),(R (R (R Z7189 u10 10) u13 13) u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3661⟩,⟨⟨(R u21 Z1161 21),Z4923,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1957,Z6535,Z1957,Z1957⟩,⟨(R Z2996 u121 121),(R (R Z7402 u13 13) u82 82),(R Z2996 u121 121),(R Z2996 u121 121)⟩,Z3871⟩⟩,⟨⟨⟨Z275,Z4186,Z275,Z275⟩,⟨(R u32 Z1431 32),Z5470,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2235 75),(R Z6804 u82 82),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3229,Z7591,Z3229,Z3229⟩⟩,⟨⟨(R Z590 u11 11),Z4394,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1608 96),Z5813,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),Z7032,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3489⟩,⟨⟨Z992,Z4658,Z992,Z992⟩,⟨Z1828,(R (R Z6198 u10 10) u74 74),Z1828,Z1828⟩,⟨(R (R (R Z2810 u39 39) u51 51) u53 53),(R (R (R Z7211 u10 10) u74 74) u82 82),(R (R (R Z2810 u39 39) u51 51) u53 53),(R (R (R Z2810 u39 39) u51 51) u53 53)⟩,Z3741⟩,⟨⟨Z1201,Z5091,Z1201,Z1201⟩,⟨(R u103 Z2018 103),Z6600,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7452 u13 13),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z3982⟩⟩,⟨⟨⟨Z297,Z4238,Z297,Z297⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5557,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R u112 Z2275 112),(R Z6863 u41 41),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7750 u41 41),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z669 u73 73),Z4450,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1650 96),Z5872,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),(R Z7078 u13 13),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3521⟩,⟨⟨(R Z1037 u82 82),Z4722,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1860,(R (R Z6324 u13 13) u41 41),Z1860,Z1860⟩,⟨Z2876,(R (R Z7251 u10 10) u74 74),Z2876,Z2876⟩,Z3794⟩,⟨⟨(R u96 Z1241 96),Z5303,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),Z6668,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3092,(R Z7478 u13 13),Z3092,Z3092⟩,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u25 Z1255 25),Z5318,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6704,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨Z3101,(R Z7487 u13 13),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u39 39),Z4258,(R (R (R Z322 u3 3) u5 5) u39 39),(R (R (R Z322 u3 3) u5 5) u39 39)⟩,⟨(R Z1516 u85 85),Z5621,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2286 112),Z6872,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7769 u41 41),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z695 u13 13),Z4468,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1656 96),Z5955,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2510 113),(R (R Z7088 u41 41) u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3543⟩,⟨⟨(R u21 Z1044 21),Z4734,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1867,(R Z6350 u82 82),Z1867,Z1867⟩,⟨(R Z2892 u118 118),(R (R Z7257 u10 10) u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4086,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5399,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2162 u10 10),Z6740,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3133,(R Z7529 u82 82),Z3133,Z3133⟩⟩,⟨⟨Z378,Z4302,Z378,Z378⟩,⟨(R u96 Z1549 96),Z5744,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,(R (R Z6908 u10 10) u74 74),Z2341,Z2341⟩,⟨Z3372,Z7812,Z3372,Z3372⟩⟩,⟨⟨Z774,Z4534,Z774,Z774⟩,⟨Z1751,(R Z6045 u82 82),Z1751,Z1751⟩,⟨(R (R Z2651 u50 50) u51 51),Z7151,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3639⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4848,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1925,(R Z6396 u82 82),Z1925,Z1925⟩,⟨Z2983,(R (R (R Z7277 u10 10) u41 41) u74 74),Z2983,Z2983⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4138,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u75 Z1406 75),Z5450,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2223,(R (R Z6786 u13 13) u41 41),Z2223,Z2223⟩,⟨Z3181,(R (R Z7550 u41 41) u82 82),Z3181,Z3181⟩⟩,⟨⟨(R u75 Z544 75),Z4354,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1580 32),Z5786,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),Z6963,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3451⟩,⟨⟨Z941,Z4594,Z941,Z941⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),Z6137,(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51)⟩,⟨(R u54 Z2749 54),(R (R (R Z7196 u10 10) u13 13) u74 74),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3670⟩,⟨⟨Z1173,Z4962,Z1173,Z1173⟩,⟨(R (R Z1976 u110 110) u118 118),Z6548,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3005,(R (R Z7410 u13 13) u82 82),Z3005,Z3005⟩,Z3877⟩⟩,⟨⟨⟨Z283,Z4200,Z283,Z283⟩,⟨(R u96 Z1446 96),Z5478,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R Z6811 u41 41),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3248,(R Z7614 u41 41),Z3248,Z3248⟩⟩,⟨⟨(R Z617 u74 74),Z4414,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1633 32),Z5852,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2460 48),(R (R Z7044 u10 10) u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3500⟩,⟨⟨Z1010,Z4678,Z1010,Z1010⟩,⟨Z1843,(R (R (R Z6208 u10 10) u41 41) u74 74),Z1843,Z1843⟩,⟨Z2822,(R (R Z7218 u10 10) u74 74),Z2822,Z2822⟩,Z3761⟩,⟨⟨(R u32 Z1212 32),Z5176,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u103 Z2023 103),Z6624,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z3054,(R Z7459 u13 13),Z3054,Z3054⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4060,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u25 Z1261 25),Z5369,(R u25 Z1261 25),(R u25 Z1261 25)⟩,⟨(R u112 Z2071 112),(R Z6717 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3106,(R Z7493 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z329,Z4268,Z329,Z329⟩,⟨(R u32 Z1520 32),Z5671,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2303,Z6888,Z2303,Z2303⟩,⟨Z3322,(R Z7776 u41 41),Z3322,Z3322⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4486,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5992,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),(R Z7093 u82 82),(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,Z3564⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4751,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1871,(R Z6363 u82 82),Z1871,Z1871⟩,⟨(R u49 Z2904 49),(R (R Z7262 u10 10) u74 74),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3828⟩⟩,⟨⟨⟨Z182,Z4098,Z182,Z182⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5411,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2176,(R (R Z6751 u10 10) u74 74),Z2176,Z2176⟩,⟨Z3145,(R Z7533 u82 82),Z3145,Z3145⟩⟩,⟨⟨Z383,Z4314,Z383,Z383⟩,⟨(R u96 Z1559 96),Z5749,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2345 u110 110),(R (R Z6914 u10 10) u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3388,(R Z7819 u41 41),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4550,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1755,Z6064,Z1755,Z1755⟩,⟨Z2672,Z7160,Z2672,Z2672⟩,Z3645⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4903,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1931,Z6412,Z1931,Z1931⟩,⟨Z2988,(R (R Z7287 u10 10) u74 74),Z2988,Z2988⟩,Z3862⟩⟩,⟨⟨⟨Z247,Z4154,Z247,Z247⟩,⟨(R u32 Z1418 32),Z5458,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2227,(R Z6793 u82 82),Z2227,Z2227⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7555 u82 82),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4368,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1600 96),Z5800,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),Z7006,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3460⟩,⟨⟨Z967,Z4604,Z967,Z967⟩,⟨(R (R Z1815 u67 67) u115 115),Z6168,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R (R (R Z7201 u10 10) u13 13) u74 74),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,Z3718⟩,⟨⟨Z1192,Z5057,Z1192,Z1192⟩,⟨(R u103 Z2009 103),Z6568,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z3018,(R Z7421 u13 13),Z3018,Z3018⟩,Z3881⟩⟩,⟨⟨⟨Z289,Z4210,Z289,Z289⟩,⟨(R u96 Z1456 96),Z5503,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z6842,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3254,Z7621,Z3254,Z3254⟩⟩,⟨⟨Z652,Z4430,Z652,Z652⟩,⟨(R u32 Z1642 32),Z5864,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R (R Z7051 u10 10) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3506⟩,⟨⟨Z1022,Z4698,Z1022,Z1022⟩,⟨Z1848,(R (R Z6228 u10 10) u74 74),Z1848,Z1848⟩,⟨(R Z2835 u115 115),(R (R Z7223 u10 10) u74 74),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3765⟩,⟨⟨(R u32 Z1219 32),Z5188,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u103 Z2027 103),(R Z6644 u41 41),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3077,(R (R Z7468 u13 13) u41 41),Z3077,Z3077⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4068,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u25 (R u9 Z1270 9) 25),Z5377,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨Z2110,Z6723,Z2110,Z2110⟩,⟨Z3112,(R Z7498 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u103 Z336 103),Z4276,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u32 Z1531 32),Z5706,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,Z6897,Z2333,Z2333⟩,⟨Z3333,Z7783,Z3333,Z3333⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4502,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨Z1723,(R Z6003 u41 41),Z1723,Z1723⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z7100 u41 41),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3616⟩,⟨⟨(R u21 Z1100 21),Z4771,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u39 39) u53 53),(R (R Z6373 u41 41) u82 82),(R (R (R (R Z1897 u5 5) u33 33) u39 39) u53 53),(R (R (R (R Z1897 u5 5) u33 33) u39 39) u53 53)⟩,⟨Z2947,(R (R Z7266 u10 10) u74 74),Z2947,Z2947⟩,Z3832⟩⟩,⟨⟨⟨Z187,Z4114,Z187,Z187⟩,⟨(R u25 Z1371 25),Z5415,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R (R Z6757 u10 10) u41 41) u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R Z3153 u121 121),(R Z7538 u82 82),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z391,Z4330,Z391,Z391⟩,⟨Z1572,Z5758,Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R Z6950 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3395,(R Z7831 u41 41),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4564,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1759,(R Z6076 u41 41),Z1759,Z1759⟩,⟨(R Z2677 u115 115),Z7171,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3656⟩,⟨⟨(R u21 Z1151 21),Z4910,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u54 Z1943 54),Z6428,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2993 u121 121),(R (R Z7292 u10 10) u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩,Z3868⟩⟩,⟨⟨⟨Z267,Z4174,Z267,Z267⟩,⟨(R u32 Z1425 32),Z5462,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2231 75),(R (R Z6799 u41 41) u82 82),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3223,(R Z7565 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z565,Z4382,Z565,Z565⟩,⟨(R u96 Z1605 96),Z5809,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),(R Z7020 u41 41),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3465⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4618,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1822,(R (R Z6182 u10 10) u74 74),Z1822,Z1822⟩,⟨Z2796,(R (R (R Z7207 u10 10) u74 74) u82 82),Z2796,Z2796⟩,Z3735⟩,⟨⟨(R Z1197 u85 85),Z5067,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u103 Z2015 103),Z6588,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3032,(R Z7447 u13 13),Z3032,Z3032⟩,Z3974⟩⟩,⟨⟨⟨Z294,Z4226,Z294,Z294⟩,⟨Z1466,Z5508,Z1466,Z1466⟩,⟨(R u112 Z2269 112),Z6852,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3261,Z7735,Z3261,Z3261⟩⟩,⟨⟨(R Z665 u73 73),Z4442,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1647 96),Z5869,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2481 112),(R Z7073 u13 13),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3515⟩,⟨⟨Z1034,Z4714,Z1034,Z1034⟩,⟨Z1856,(R Z6312 u13 13),Z1856,Z1856⟩,⟨(R u54 Z2844 54),(R (R Z7248 u10 10) u74 74),(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z3773⟩,⟨⟨(R u96 Z1235 96),Z5218,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R Z6652 u41 41),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3082,(R Z7475 u13 13),Z3082,Z3082⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨Z160,Z4078,Z160,Z160⟩,⟨(R u25 Z1312 25),Z5385,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z6731 u10 10) u74 74),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3121,(R Z7523 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z353,Z4288,Z353,Z353⟩,⟨(R u32 Z1535 32),Z5723,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2337,(R (R (R Z6902 u10 10) u13 13) u74 74),Z2337,Z2337⟩,⟨Z3341,Z7792,Z3341,Z3341⟩⟩,⟨⟨(R u75 Z762 75),Z4516,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6029,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2647,Z7135,Z2647,Z2647⟩,Z3620⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z4795,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u103 Z1911 103),(R Z6388 u82 82),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2965,(R (R (R Z7272 u10 10) u41 41) u74 74),Z2965,Z2965⟩,Z3852⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4124,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u75 Z1396 75),Z5422,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2214 u11 11),(R (R Z6762 u10 10) u74 74),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3158,(R Z7544 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z401,Z4342,Z401,Z401⟩,⟨(R u32 Z1576 32),Z5780,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),(R Z6955 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3433,Z7852,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4578,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1763,Z6100,Z1763,Z1763⟩,⟨(R u113 Z2719 113),(R (R (R Z7192 u10 10) u13 13) u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3663⟩,⟨⟨(R u21 Z1162 21),Z4924,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1963,Z6536,Z1963,Z1963⟩,⟨(R Z2997 u121 121),(R (R (R Z7404 u13 13) u41 41) u82 82),(R Z2997 u121 121),(R Z2997 u121 121)⟩,Z3872⟩⟩,⟨⟨⟨Z276,Z4190,Z276,Z276⟩,⟨(R u32 Z1432 32),Z5471,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,(R Z6805 u82 82),Z2236,Z2236⟩,⟨Z3232,Z7595,Z3232,Z3232⟩⟩,⟨⟨(R Z591 u10 10),Z4398,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1627 32),Z5814,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z7038 u10 10) u13 13) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3491⟩,⟨⟨Z993,Z4662,Z993,Z993⟩,⟨Z1834,(R (R Z6202 u10 10) u74 74),Z1834,Z1834⟩,⟨(R (R (R Z2813 u39 39) u51 51) u53 53),(R (R (R Z7212 u10 10) u74 74) u82 82),(R (R (R Z2813 u39 39) u51 51) u53 53),(R (R (R Z2813 u39 39) u51 51) u53 53)⟩,Z3756⟩,⟨⟨(R u32 Z1203 32),Z5098,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u103 Z2019 103),(R Z6604 u41 41),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7453 u13 13),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z3984⟩⟩,⟨⟨⟨Z298,Z4242,Z298,Z298⟩,⟨Z1502,Z5582,Z1502,Z1502⟩,⟨(R u112 Z2279 112),(R Z6867 u41 41),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7752 u41 41),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z670 u73 73),Z4454,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1651 96),Z5914,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z7081 u13 13),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3524⟩,⟨⟨(R Z1038 u82 82),Z4726,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1863,(R Z6328 u13 13),Z1863,Z1863⟩,⟨Z2885,(R (R Z7253 u10 10) u74 74),Z2885,Z2885⟩,Z3799⟩,⟨⟨(R u96 Z1242 96),Z5307,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z6672,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3093,(R Z7483 u13 13),Z3093,Z3093⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u25 (R u9 Z1257 9) 25),Z5323,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6708,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z3103,(R Z7488 u13 13),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u39 39),Z4262,(R (R (R Z323 u3 3) u5 5) u39 39),(R (R (R Z323 u3 3) u5 5) u39 39)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5643,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),Z6873,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7770,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z697 u10 10),Z4470,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1657 96),(R Z5976 u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2516 113),(R Z7089 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3559⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4736,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1868,(R Z6352 u82 82),Z1868,Z1868⟩,⟨(R u49 Z2895 49),(R (R (R Z7258 u10 10) u41 41) u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3823⟩⟩,⟨⟨⟨Z178,Z4088,Z178,Z178⟩,⟨(R (R Z1355 u82 82) u89 89),Z5408,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2164,Z6742,Z2164,Z2164⟩,⟨Z3134,(R Z7530 u82 82),Z3134,Z3134⟩⟩,⟨⟨Z379,Z4306,Z379,Z379⟩,⟨(R u96 Z1556 96),Z5745,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2342 u110 110),(R (R Z6909 u10 10) u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3380,Z7815,Z3380,Z3380⟩⟩,⟨⟨Z777,Z4538,Z777,Z777⟩,⟨Z1752,(R Z6046 u82 82),Z1752,Z1752⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7154 u41 41),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3641⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4874,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1927 54),(R Z6398 u82 82),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2984,(R (R Z7279 u10 10) u74 74),Z2984,Z2984⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4142,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1408 u89 89),Z5453,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2224 75),(R Z6787 u13 13),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3191,(R (R Z7551 u41 41) u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u75 Z545 75),Z4358,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1581 32),Z5787,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),Z6965,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3452⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4596,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6145,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u54 Z2750 54),(R (R (R Z7198 u10 10) u13 13) u74 74),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3708⟩,⟨⟨Z1180,Z5001,Z1180,Z1180⟩,⟨(R u103 Z2004 103),Z6556,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3006,(R Z7413 u13 13),Z3006,Z3006⟩,Z3878⟩⟩,⟨⟨⟨Z284,Z4202,Z284,Z284⟩,⟨(R u96 Z1450 96),Z5479,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6812,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3249,(R Z7616 u41 41),Z3249,Z3249⟩⟩,⟨⟨Z646,Z4418,Z646,Z646⟩,⟨(R u32 Z1634 32),Z5858,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2467 48),(R (R Z7045 u10 10) u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3501⟩,⟨⟨Z1014,Z4682,Z1014,Z1014⟩,⟨Z1845,(R (R Z6212 u10 10) u74 74),Z1845,Z1845⟩,⟨(R u103 Z2823 103),(R (R Z7219 u10 10) u74 74),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3762⟩,⟨⟨(R u32 Z1215 32),Z5179,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u103 Z2024 103),Z6628,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3060,(R Z7460 u13 13),Z3060,Z3060⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u25 (R u9 Z1264 9) 25),Z5370,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R u112 Z2073 112),Z6718,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3108,(R (R Z7494 u41 41) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u103 Z330 103),Z4270,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u32 Z1521 32),Z5679,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2316 u41 41),Z6891,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3326,(R Z7778 u41 41),Z3326,Z3326⟩⟩,⟨⟨(R Z721 u110 110),Z4490,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5996,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7094 u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨Z1095,Z4768,Z1095,Z1095⟩,⟨(R (R (R Z1892 u33 33) u39 39) u53 53),(R Z6364 u82 82),(R (R (R Z1892 u33 33) u39 39) u53 53),(R (R (R Z1892 u33 33) u39 39) u53 53)⟩,⟨(R u49 (R u25 Z2908 25) 49),(R (R Z7263 u10 10) u74 74),(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩,Z3829⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,⟨(R (R Z1359 u74 74) u82 82),Z5412,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R Z2183 u110 110),(R (R Z6754 u10 10) u74 74),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3147,(R Z7535 u82 82),Z3147,Z3147⟩⟩,⟨⟨Z385,Z4318,Z385,Z385⟩,⟨(R u96 Z1560 96),Z5750,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),(R (R Z6932 u13 13) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3390,(R Z7821 u41 41),Z3390,Z3390⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4554,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1756,Z6068,Z1756,Z1756⟩,⟨Z2673,Z7161,Z2673,Z2673⟩,Z3649⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4904,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u54 Z1932 54),Z6416,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2989,(R (R Z7288 u10 10) u74 74),Z2989,Z2989⟩,Z3863⟩⟩,⟨⟨⟨Z261,Z4162,Z261,Z261⟩,⟨(R u32 Z1419 32),Z5459,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2228 75),(R Z6796 u82 82),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7556 u82 82),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4370,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1601 96),Z5803,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),Z7013,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3462⟩,⟨⟨(R Z984 u115 115),Z4606,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1818,(R (R (R Z6174 u10 10) u13 13) u74 74),Z1818,Z1818⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R (R (R Z7202 u10 10) u74 74) u82 82),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z3719⟩,⟨⟨Z1193,Z5058,Z1193,Z1193⟩,⟨(R u103 Z2010 103),Z6572,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z3023 u51 51),(R Z7422 u13 13),(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z3883⟩⟩,⟨⟨⟨Z291,Z4212,Z291,Z291⟩,⟨(R u96 Z1457 96),Z5504,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z6848,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3255,Z7628,Z3255,Z3255⟩⟩,⟨⟨Z654,Z4432,Z654,Z654⟩,⟨(R u96 Z1643 96),Z5865,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R (R Z7052 u10 10) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3508⟩,⟨⟨Z1023,Z4702,Z1023,Z1023⟩,⟨Z1852,(R (R Z6232 u10 10) u74 74),Z1852,Z1852⟩,⟨Z2840,(R (R Z7224 u10 10) u74 74),Z2840,Z2840⟩,Z3767⟩,⟨⟨(R u32 Z1221 32),Z5189,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u103 Z2028 103),(R Z6645 u41 41),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z3078,(R (R Z7470 u13 13) u41 41),Z3078,Z3078⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨Z141,Z4070,Z141,Z141⟩,⟨(R u25 (R u9 Z1273 9) 25),Z5380,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R Z2130 u121 121),(R Z6724 u41 41),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3115,(R Z7499 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u103 Z342 103),Z4278,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u32 Z1532 32),Z5707,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2334,Z6898,Z2334,Z2334⟩,⟨Z3335,Z7784,Z3335,Z3335⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4510,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6008,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2628,Z7101,Z2628,Z2628⟩,Z3617⟩,⟨⟨(R u21 Z1101 21),Z4773,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u103 Z1899 103),(R (R Z6375 u41 41) u82 82),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2958,(R (R Z7269 u10 10) u74 74),Z2958,Z2958⟩,Z3842⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4116,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u25 Z1375 25),Z5416,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2189,(R (R Z6758 u10 10) u74 74),Z2189,Z2189⟩,⟨(R Z3154 u121 121),(R (R Z7539 u41 41) u82 82),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z392,Z4332,Z392,Z392⟩,⟨(R u32 Z1573 32),Z5759,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),(R Z6951 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3397,(R Z7832 u41 41),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4566,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1760,Z6080,Z1760,Z1760⟩,⟨(R Z2678 u115 115),Z7172,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3658⟩,⟨⟨(R u21 Z1152 21),Z4921,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1951,Z6448,Z1951,Z1951⟩,⟨(R Z2994 u121 121),(R (R Z7398 u13 13) u82 82),(R Z2994 u121 121),(R Z2994 u121 121)⟩,Z3869⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4178,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),Z5464,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R Z6800 u82 82),Z2232,Z2232⟩,⟨Z3225,(R Z7566 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z4384,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1606 96),Z5811,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),(R Z7021 u41 41),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3467⟩,⟨⟨Z989,Z4650,Z989,Z989⟩,⟨Z1826,(R (R Z6184 u10 10) u74 74),Z1826,Z1826⟩,⟨(R (R (R Z2808 u39 39) u51 51) u53 53),(R (R (R (R Z7208 u10 10) u41 41) u74 74) u82 82),(R (R (R Z2808 u39 39) u51 51) u53 53),(R (R (R Z2808 u39 39) u51 51) u53 53)⟩,Z3737⟩,⟨⟨(R Z1198 u85 85),Z5069,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u103 Z2016 103),Z6592,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3035,(R Z7449 u13 13),Z3035,Z3035⟩,Z3976⟩⟩,⟨⟨⟨Z295,Z4230,Z295,Z295⟩,⟨(R u25 (R u21 Z1471 21) 25),Z5537,(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,⟨(R u112 Z2273 112),Z6857,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3262,Z7739,Z3262,Z3262⟩⟩,⟨⟨(R Z666 u73 73),Z4444,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1648 96),Z5870,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2482 112),(R Z7074 u13 13),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3517⟩,⟨⟨Z1035,Z4718,Z1035,Z1035⟩,⟨Z1857,(R Z6320 u13 13),Z1857,Z1857⟩,⟨Z2865,(R (R Z7249 u10 10) u74 74),Z2865,Z2865⟩,Z3774⟩,⟨⟨(R u96 Z1236 96),Z5220,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z6660,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3086,(R Z7476 u13 13),Z3086,Z3086⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨Z161,Z4080,Z161,Z161⟩,⟨(R u25 Z1314 25),Z5386,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨Z2136,(R Z6734 u82 82),Z2136,Z2136⟩,⟨(R Z3127 u53 53),(R (R Z7524 u41 41) u82 82),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨Z354,Z4290,Z354,Z354⟩,⟨(R u96 Z1546 96),Z5734,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,(R (R (R Z6903 u10 10) u74 74) u82 82),Z2338,Z2338⟩,⟨Z3351,(R Z7797 u41 41),Z3351,Z3351⟩⟩,⟨⟨(R u75 Z763 75),Z4518,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6035 u10 10) u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2648,Z7136,Z2648,Z2648⟩,Z3632⟩,⟨⟨Z1112,Z4802,Z1112,Z1112⟩,⟨(R u103 Z1912 103),(R Z6389 u82 82),(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R Z2967 u50 50),(R (R (R Z7274 u10 10) u41 41) u74 74),(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4126,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u75 Z1403 75),Z5427,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2217,(R (R Z6779 u13 13) u82 82),Z2217,Z2217⟩,⟨(R u54 Z3163 54),(R Z7545 u82 82),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z403,Z4344,Z403,Z403⟩,⟨(R u32 Z1577 32),Z5783,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z6957 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3434⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4582,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1765,(R Z6111 u13 13),Z1765,Z1765⟩,⟨(R u113 Z2724 113),(R (R (R Z7193 u10 10) u13 13) u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3665⟩,⟨⟨(R u21 Z1163 21),Z4926,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6540,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2999,(R (R Z7405 u13 13) u82 82),Z2999,Z2999⟩,Z3873⟩⟩,⟨⟨⟨Z277,Z4194,Z277,Z277⟩,⟨(R u96 Z1440 96),Z5472,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z6808,Z2242,Z2242⟩,⟨Z3234,Z7599,Z3234,Z3234⟩⟩,⟨⟨(R u75 Z599 75),Z4402,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1628 32),Z5816,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 (R u103 Z2435 103) 112),(R (R (R Z7039 u10 10) u74 74) u82 82),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,Z3495⟩,⟨⟨Z999,Z4666,Z999,Z999⟩,⟨Z1837,(R (R Z6204 u10 10) u74 74),Z1837,Z1837⟩,⟨Z2815,(R (R (R Z7213 u10 10) u74 74) u82 82),Z2815,Z2815⟩,Z3758⟩,⟨⟨(R u32 Z1206 32),Z5137,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u103 Z2020 103),Z6608,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7454 u13 13) u41 41),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z3986⟩⟩,⟨⟨⟨Z299,Z4246,Z299,Z299⟩,⟨Z1508,Z5583,Z1508,Z1508⟩,⟨(R u112 Z2280 112),(R Z6868 u41 41),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7755,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z671,Z4458,Z671,Z671⟩,⟨(R u96 Z1652 96),Z5922,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R Z7082 u82 82),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3525⟩,⟨⟨(R Z1039 u82 82),Z4730,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1864,(R Z6336 u13 13),Z1864,Z1864⟩,⟨(R Z2887 u118 118),(R (R Z7254 u10 10) u74 74),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3810⟩,⟨⟨(R u96 Z1244 96),Z5308,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),Z6692,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3094,(R Z7484 u13 13),Z3094,Z3094⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u25 Z1258 25),Z5363,(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨(R u112 Z2067 112),Z6712,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3104,(R Z7491 u82 82),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u39 39),Z4264,(R (R (R Z326 u3 3) u5 5) u39 39),(R (R (R Z326 u3 3) u5 5) u39 39)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5649,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2292,(R (R Z6884 u10 10) u74 74),Z2292,Z2292⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7772,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z705,Z4474,Z705,Z705⟩,⟨(R u96 Z1658 96),Z5978,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2517 113),(R Z7091 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3560⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4737,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1869,(R Z6361 u82 82),Z1869,Z1869⟩,⟨(R u49 Z2898 49),(R (R Z7259 u10 10) u74 74),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3824⟩⟩,⟨⟨⟨Z179,Z4094,Z179,Z179⟩,⟨(R (R Z1356 u74 74) u89 89),Z5409,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2165,(R (R (R Z6749 u10 10) u13 13) u74 74),Z2165,Z2165⟩,⟨Z3135,(R Z7531 u82 82),Z3135,Z3135⟩⟩,⟨⟨Z380,Z4310,Z380,Z380⟩,⟨(R u96 Z1557 96),Z5747,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u110 110),(R (R (R Z6910 u10 10) u41 41) u74 74),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3384,Z7816,Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4542,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1753,(R Z6048 u82 82),Z1753,Z1753⟩,⟨Z2665,(R Z7157 u41 41),Z2665,Z2665⟩,Z3642⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4899,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1929,(R Z6400 u82 82),Z1929,Z1929⟩,⟨Z2985,(R (R Z7280 u10 10) u74 74),Z2985,Z2985⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1413,Z5454,Z1413,Z1413⟩,⟨(R u75 Z2225 75),(R Z6789 u13 13),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7553 u82 82),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u75 Z548 75),Z4362,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1582 32),Z5788,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),Z6967,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3456⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4598,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),Z6148,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51)⟩,⟨(R u54 Z2754 54),(R (R (R Z7199 u10 10) u13 13) u74 74),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3715⟩,⟨⟨Z1184,Z5053,Z1184,Z1184⟩,⟨(R u103 Z2006 103),Z6560,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z3009,(R (R Z7416 u13 13) u41 41),Z3009,Z3009⟩,Z3879⟩⟩,⟨⟨⟨Z287,Z4204,Z287,Z287⟩,⟨(R u96 Z1451 96),Z5480,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),Z6814,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3251,Z7619,Z3251,Z3251⟩⟩,⟨⟨Z647,Z4422,Z647,Z647⟩,⟨(R u32 Z1637 32),Z5859,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2469 48),(R (R (R Z7046 u10 10) u41 41) u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3503⟩,⟨⟨Z1015,Z4686,Z1015,Z1015⟩,⟨Z1846,(R (R Z6220 u10 10) u74 74),Z1846,Z1846⟩,⟨(R u103 Z2829 103),(R (R (R Z7220 u10 10) u41 41) u74 74),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3763⟩,⟨⟨(R u32 Z1216 32),Z5183,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u103 Z2025 103),(R Z6632 u41 41),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z3061,(R Z7466 u13 13),Z3061,Z3061⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u25 (R u9 Z1266 9) 25),Z5371,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R u112 Z2074 112),Z6721,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3109,(R Z7495 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z334,Z4272,Z334,Z334⟩,⟨(R u32 Z1523 32),Z5703,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2318 u13 13) u41 41),Z6893,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3328,(R Z7779 u41 41),Z3328,Z3328⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4494,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6000,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z7097,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨(R u21 Z1098 21),Z4769,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u39 39) u53 53),(R Z6368 u82 82),(R (R (R (R Z1894 u5 5) u33 33) u39 39) u53 53),(R (R (R (R Z1894 u5 5) u33 33) u39 39) u53 53)⟩,⟨(R u49 (R u25 Z2911 25) 49),(R (R Z7264 u10 10) u74 74),(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩,Z3830⟩⟩,⟨⟨⟨Z185,Z4106,Z185,Z185⟩,⟨Z1360,Z5413,Z1360,Z1360⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z6755 u10 10) u74 74),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3151,(R Z7536 u82 82),Z3151,Z3151⟩⟩,⟨⟨Z386,Z4322,Z386,Z386⟩,⟨(R u96 Z1561 96),Z5751,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R Z6946 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,(R Z7822 u41 41),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4556,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1757,Z6072,Z1757,Z1757⟩,⟨(R Z2675 u115 115),Z7162,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3651⟩,⟨⟨Z1148,Z4906,Z1148,Z1148⟩,⟨(R u54 Z1934 54),Z6420,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2991,(R (R Z7290 u10 10) u74 74),Z2991,Z2991⟩,Z3864⟩⟩,⟨⟨⟨Z262,Z4164,Z262,Z262⟩,⟨(R u32 Z1420 32),Z5460,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,(R Z6797 u82 82),Z2229,Z2229⟩,⟨Z3211,(R Z7562 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4374,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1603 96),Z5805,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),(R Z7016 u41 41),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3463⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4610,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1820,(R (R (R Z6176 u10 10) u13 13) u74 74),Z1820,Z1820⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R (R Z7205 u10 10) u74 74) u82 82),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3722⟩,⟨⟨(R Z1195 u85 85),Z5059,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u103 Z2013 103),(R Z6576 u41 41),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z3025 u51 51),(R Z7444 u13 13),(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z3885⟩⟩,⟨⟨⟨Z292,Z4214,Z292,Z292⟩,⟨(R u96 Z1458 96),Z5505,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R Z6849 u41 41),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3258,Z7632,Z3258,Z3258⟩⟩,⟨⟨Z658,Z4434,Z658,Z658⟩,⟨(R u96 Z1644 96),Z5866,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R (R Z7068 u13 13) u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3510⟩,⟨⟨Z1024,Z4706,Z1024,Z1024⟩,⟨Z1853,(R (R Z6293 u13 13) u82 82),Z1853,Z1853⟩,⟨(R u54 Z2841 54),(R (R Z7225 u10 10) u74 74),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3769⟩,⟨⟨(R u96 Z1229 96),Z5211,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u103 Z2029 103),(R Z6647 u41 41),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3080,(R (R Z7472 u13 13) u41 41),Z3080,Z3080⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨Z158,Z4074,Z158,Z158⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5381,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6725,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3117,(R Z7500 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u103 Z346 103),Z4280,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u32 Z1533 32),Z5713,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2335,Z6899,Z2335,Z2335⟩,⟨Z3337,Z7785,Z3337,Z3337⟩⟩,⟨⟨(R Z749 u11 11),Z4512,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6024,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2645,Z7129,Z2645,Z2645⟩,Z3618⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z4775,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u103 Z1900 103),(R (R Z6376 u41 41) u82 82),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨Z2959,(R (R Z7270 u10 10) u74 74),Z2959,Z2959⟩,Z3843⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4118,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1385 u11 11),Z5417,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2206,(R (R Z6760 u10 10) u74 74),Z2206,Z2206⟩,⟨(R Z3156 u121 121),(R Z7540 u82 82),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z398,Z4334,Z398,Z398⟩,⟨(R u32 Z1574 32),Z5776,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),(R (R Z6952 u41 41) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3399,Z7838,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z6092,Z1761,Z1761⟩,⟨(R Z2679 u115 115),(R (R (R (R Z7188 u10 10) u13 13) u74 74) u82 82),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3660⟩,⟨⟨(R u21 Z1160 21),Z4922,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1954,Z6533,Z1954,Z1954⟩,⟨(R Z2995 u121 121),(R (R Z7401 u13 13) u82 82),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z3870⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4182,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),Z5469,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2234 75),(R Z6802 u82 82),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3228,Z7588,Z3228,Z3228⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4386,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1607 96),Z5812,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 (R u103 Z2432 103) 112),Z7025,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,Z3488⟩,⟨⟨Z990,Z4654,Z990,Z990⟩,⟨Z1827,(R (R Z6196 u10 10) u74 74),Z1827,Z1827⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R (R Z7209 u10 10) u74 74) u82 82),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3739⟩,⟨⟨(R Z1200 u85 85),Z5072,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u103 Z2017 103),Z6596,(R u103 Z2017 103),(R u103 Z2017 103)⟩,⟨Z3044,(R Z7451 u13 13),Z3044,Z3044⟩,Z3978⟩⟩,⟨⟨⟨Z296,Z4234,Z296,Z296⟩,⟨(R u25 (R u21 Z1477 21) 25),Z5549,(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨(R u112 Z2274 112),Z6860,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,(R Z7748 u41 41),Z3264,Z3264⟩⟩,⟨⟨(R Z667 u73 73),Z4446,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1649 96),Z5871,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2484 112),(R (R Z7075 u13 13) u41 41),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3519⟩,⟨⟨(R Z1036 u82 82),Z4720,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1858,(R (R Z6322 u13 13) u41 41),Z1858,Z1858⟩,⟨Z2872,(R (R (R Z7250 u10 10) u41 41) u74 74),Z2872,Z2872⟩,Z3793⟩,⟨⟨(R u96 Z1238 96),Z5283,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z6664,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3088,(R Z7477 u13 13),Z3088,Z3088⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4082,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u25 Z1316 25),Z5388,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2150,Z6735,Z2150,Z2150⟩,⟨(R Z3130 u53 53),(R Z7525 u82 82),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z374,Z4294,Z374,Z374⟩,⟨(R u96 Z1547 96),Z5739,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2339,(R (R Z6904 u10 10) u74 74),Z2339,Z2339⟩,⟨Z3352,Z7805,Z3352,Z3352⟩⟩,⟨⟨(R u75 Z767 75),Z4526,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1749,(R (R Z6036 u10 10) u74 74),Z1749,Z1749⟩,⟨(R (R Z2649 u50 50) u51 51),Z7148,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3633⟩,⟨⟨(R u54 Z1113 54),Z4804,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1922,(R Z6391 u82 82),Z1922,Z1922⟩,⟨(R Z2970 u50 50),(R (R (R Z7275 u10 10) u41 41) u74 74),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4128,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1404,Z5429,Z1404,Z1404⟩,⟨Z2218,(R Z6783 u13 13),Z2218,Z2218⟩,⟨(R u54 Z3166 54),(R (R Z7546 u41 41) u82 82),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z404,Z4346,Z404,Z404⟩,⟨(R u32 Z1578 32),Z5784,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z6961,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3436⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4586,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1786 u33 33) u39 39) u51 51),(R Z6115 u82 82),(R (R (R Z1786 u33 33) u39 39) u51 51),(R (R (R Z1786 u33 33) u39 39) u51 51)⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R (R Z7194 u10 10) u13 13) u74 74),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3666⟩,⟨⟨(R u21 Z1164 21),Z4945,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6543 u41 41),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3000,(R (R Z7407 u13 13) u82 82),Z3000,Z3000⟩,Z3874⟩⟩,⟨⟨⟨Z281,Z4196,Z281,Z281⟩,⟨(R u96 Z1444 96),Z5476,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z6809,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3235,Z7602,Z3235,Z3235⟩⟩,⟨⟨(R u75 Z600 75),Z4406,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1629 32),Z5848,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 (R u103 Z2436 103) 112),(R (R Z7040 u10 10) u74 74),(R u112 (R u103 Z2436 103) 112),(R u112 (R u103 Z2436 103) 112)⟩,Z3496⟩,⟨⟨Z1005,Z4670,Z1005,Z1005⟩,⟨Z1839,(R (R (R Z6205 u10 10) u41 41) u74 74),Z1839,Z1839⟩,⟨(R u103 Z2816 103),(R (R (R Z7214 u10 10) u74 74) u82 82),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3759⟩,⟨⟨(R u32 Z1209 32),Z5158,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u103 Z2021 103),Z6616,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7455 u13 13),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z3988⟩⟩,⟨⟨⟨Z300,Z4250,Z300,Z300⟩,⟨(R (R Z1513 u85 85) u89 89),Z5584,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z6870,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7757,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4462,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1654 96),Z5930,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2507 113),(R Z7085 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3536⟩,⟨⟨Z1040,Z4732,Z1040,Z1040⟩,⟨Z1865,(R Z6340 u13 13),Z1865,Z1865⟩,⟨(R Z2890 u118 118),(R (R Z7255 u10 10) u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3813⟩,⟨⟨(R u96 Z1245 96),Z5309,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6696,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨Z3099,(R Z7485 u13 13),Z3099,Z3099⟩,Z4046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30325 ok30325)
