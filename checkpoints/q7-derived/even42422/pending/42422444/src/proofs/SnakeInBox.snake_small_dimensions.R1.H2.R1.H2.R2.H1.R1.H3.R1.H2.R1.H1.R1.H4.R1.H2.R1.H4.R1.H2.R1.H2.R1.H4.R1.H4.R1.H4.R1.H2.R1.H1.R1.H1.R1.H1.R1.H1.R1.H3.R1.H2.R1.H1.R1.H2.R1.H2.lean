import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s29508 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 128105521160359) (lf 6862999529118679597084) (lf 128105521160359) (lf 128105521160359)) (node (lf 128657491869834) (lf 675618011645919246) (lf 128657491869834) (lf 128657491869834)) (node (lf 13429788191944845393964) (lf 747675606019424270) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 112710479126669) (lf 837748700024881168) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 9298140884738121613342) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262711230484) (lf 11006148641) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9372058511608756486326) (lf 115455969345556) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650343447) (lf 1135002771931029550) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451705696443) (lf 8855337970971087274030) (lf 137451705696443) (lf 137451705696443)) (node (lf 12765696389844770185298) (lf 76974940848136) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105593) (lf 115455969345562) (lf 2105593) (lf 2105593))) (node (node (lf 52228882882575) (lf 8855401004873196158992) (lf 52228882882575) (lf 52228882882575)) (node (lf 581699) (lf 9372081009808703979598) (lf 581699) (lf 581699)) (node (lf 1826977) (lf 9395404812) (lf 1826977) (lf 1826977)) (node (lf 3260711) (lf 9076897071433748742214) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40134926082057) (lf 3375473) (lf 40134926082057) (lf 40134926082057)) (node (lf 7181017099) (lf 8043735265026314502172) (lf 7181017099) (lf 7181017099)) (node (lf 1504253957957607438) (lf 17247191060) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16846315731) (lf 9002902898769591320590) (lf 16846315731) (lf 16846315731))) (node (node (lf 43433863667727) (lf 774704902311346204) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 9371783751342576058408) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907479) (lf 945864784204152902) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979451) (lf 10066542614) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118208171532435) (lf 1135026961187029059) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 9371765743541136310324) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 675614718144200712) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795))) (node (node (lf 270365) (lf 6420178589958019465240) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 137449759055994) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1044912086343434252) (lf 1925351) (lf 1925351)) (node (lf 3391797) (lf 135255500439656) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900803498022609028) (lf 3309943) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103365905588388) (lf 8043555122140730982430) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436416017) (lf 88520752578582) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461493) (lf 1125977980356362254) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187857) (lf 918821190502998046) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 9150395803058917769260) (lf 12819292327) (lf 12819292327)) (node (lf 135804116066455) (lf 14093918290) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084845) (lf 9002902903167637831702) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 32437673631771) (lf 6420169578360718196752) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 9372080996614564446262) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 9002902895471056437256) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 137449960325156) (lf 3490065) (lf 3490065))) (node (node (lf 125906229502117) (lf 9371765728147973521432) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1157562552315494408) (lf 1646665) (lf 1646665)) (node (lf 1108013067185733798) (lf 108861046964236) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3375433))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780697969049742) (lf 8043618172535514284062) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1522263958689046594) (lf 10805411866) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204444672231) (lf 945846087204503572) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 6493974569610265067656) (lf 927836086473351212) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639157) (lf 9298122878036193493036) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 16375881844) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634616894) (lf 945846087204503578) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 51131384569877) (lf 6346436645261274316816) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564861) (lf 9372062984415078187066) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 7305550241306580729868) (lf 14967038111) (lf 14967038111)) (node (lf 3293467) (lf 945864780647383110) (lf 3293467) (lf 3293467))) (node (node (lf 126455515512999) (lf 7895918118056491204636) (lf 126455515512999) (lf 126455515512999)) (node (lf 14027399305) (lf 945844441829752844) (lf 14027399305) (lf 14027399305)) (node (lf 9150666052579048063144) (lf 135249326424076) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277139)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 8043600157037493141532) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285802504204) (lf 747686058359308302) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 111225898279994892218925104) (lf 78072573542414) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7526974222789667537028) (lf 981863889644314640) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550856885) (lf 9297933724652820332584) (lf 12550856885) (lf 12550856885)) (node (lf 16443416787) (lf 1157562554194542628) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950943288) (lf 884756) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1252030385236410391) (lf 1144016568389754938) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124061) (lf 8855364992568851546158) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 639585915622244360) (lf 138003542139091) (lf 138003542139091)) (node (lf 3219847) (lf 1126015363751493658) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614550798358) (lf 6198808653873847435288) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13758963845) (lf 9150666042126304673878) (lf 13758963845) (lf 13758963845)) (node (lf 1810593) (lf 6051207673089068548108) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 9003056058540317540434) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188989886728962057) (lf 3482023) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1342130966160048138) (lf 9150566931048665137180) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 114912858267791) (lf 108862456250388) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867093) (lf 945833994321805326) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96216999387275) (lf 918820090991370268) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058213) (lf 9371864816135868874792) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415315) (lf 108862456561734) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204713140459) (lf 7305649325995941199894) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 963870386419859607) (lf 1144052852273938499) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091037) (lf 9372080995515052818484) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 74774038659080) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 9224119724561060380708) (lf 3227913) (lf 3227913))) (node (node (lf 1319069) (lf 7895918115857467949080) (lf 1319069) (lf 1319069)) (node (lf 1468216364308684866) (lf 141296371138568) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16443580645) (lf 1107962482066145292) (lf 16443580645) (lf 16443580645)) (node (lf 3375425) (lf 1126034055449444460) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 846773498580074636) (lf 7895990176750040891422) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948559) (lf 1157540563022135318) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618382004) (lf 82465117093908) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 26939175854089) (lf 1134993975838007326) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642742935) (lf 8043618180232095678508) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 141302814310504) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852675792889672658288700) (lf 115458787917846) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738724379) (lf 9371648630159615164432) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 8043708259921224646714) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 115457848393736) (lf 6376087583) (lf 6376087583)) (node (lf 3293461) (lf 9002902911963730853926) (lf 3293461) (lf 3293461))) (node (node (lf 1026919682362613892) (lf 8855401009271242670104) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527527676485877768) (lf 88520081440780) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 8560235083095773691916) (lf 62129453998121) (lf 62129453998121)) (lf 3490121))) (node (node (node (lf 9887652997286160605194) (lf 3359103) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703087) (lf 9371783745845017919518) (lf 7583703087) (lf 7583703087)) (node (lf 118211795902611) (lf 141303619682330) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775308983) (lf 1044926379994693652) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252833928) (lf 1080958476085649452) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 9298239971626505338924) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 16778215457) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118619870) (lf 1044926379994693658) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 120957017759884) (lf 6862963493724590800912) (lf 120957017759884) (lf 120957017759884)) (node (lf 2105535) (lf 9150512912042392404040) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 78074720927756) (lf 778329) (lf 778329)) (node (lf 3359007) (lf 9224317901636362715206) (lf 3359007) (lf 3359007))) (node (node (lf 22542605918217) (lf 9297870667660967264284) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 76973061971980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052578913616040) (lf 78067070566414) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424597)))) (node (node (node (node (lf 1122437) (lf 3342691) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 8043618171436002656284) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1810637) (lf 1157552657113350158) (lf 1810637) (lf 1810637)) (node (lf 1153054011328954544) (lf 738668411462385678) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7527046286980976582788) (lf 774702703288090648) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12550856851) (lf 8855220874082240544808) (lf 12550856851) (lf 12550856851)) (node (lf 1761367) (lf 91270270517286) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 16509747220) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1252047979033116695) (lf 1135019264605519939) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094009373) (lf 8855401021365870575662) (lf 4094009373) (lf 4094009373)) (node (lf 16846151899) (lf 639585921125171208) (lf 16846151899) (lf 16846151899)) (node (lf 3285391) (lf 1108013059601661978) (lf 3285391) (lf 3285391))) (node (node (lf 122606218043535) (lf 6862891440528599253016) (lf 122606218043535) (lf 122606218043535)) (node (lf 15369674957) (lf 9372081016405773746266) (lf 15369674957) (lf 15369674957)) (node (lf 2105553) (lf 675616917167456268) (lf 2105553) (lf 2105553)) (node (lf 3162411) (lf 1126015363751706706) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92919001325701) (lf 3277173) (lf 92919001325701) (lf 92919001325701)) (node (lf 3020201997) (lf 9372080982320913285148) (lf 3020201997) (lf 3020201997)) (node (lf 999913480378695822) (lf 10805411860) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675407239156768852) (lf 9224317870850037137422) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 113811198713999) (lf 1080949679992627228) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 9150548923247225389096) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631495) (lf 1107994370789785670) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578660539) (lf 9002749780780306956310) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107210772) (lf 6346364587667236257808) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309039) (lf 9371864823832450269238) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 7748371176069194350600) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 108862657576996) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 6641584554839210524696) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 1157533965012746248) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547813) (lf 7305658327697637818380) (lf 16443547813) (lf 16443547813)) (lf 3506497))) (node (node (node (lf 1812062219) (lf 3539321) (lf 1812062219) (lf 1812062219)) (node (lf 3154436111) (lf 8043600158137004769310) (lf 3154436111) (lf 3154436111)) (node (lf 14027432081) (lf 1157560354231730198) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 82470620020756) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072136) (lf 1080956277062393896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655861) (lf 9150485875051465343020) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 1108013062487457896) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 127553416003606) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10404369013426366930954) (lf 6641539514444890226704) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516145) (lf 9150548933142830039098) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 9127690248) (lf 6375989279) (lf 6375989279)) (node (lf 3293463) (lf 127554489745446) (lf 3293463) (lf 3293463))) (node (node (lf 161631833489447) (lf 6346391615862070296604) (lf 161631833489447) (lf 161631833489447)) (node (lf 15638012103) (lf 141296639623180) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 9076743917160580661260) (lf 132506789404841) (lf 132506789404841)) (lf 3490125))) (node (node (node (lf 95117487743115) (lf 3506559) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703081) (lf 8043699237328807100446) (lf 7583703081) (lf 7583703081)) (node (lf 981902380739747986) (lf 747687708901818404) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204310323383) (lf 945864778902454292) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29139004497941) (lf 819750794189783086) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 7896026214343152943150) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 1126034058066739316) (lf 14564368537) (lf 14564368537)) (node (lf 1153061708849987774) (lf 945864778902454298) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1302559) (lf 7527055287578597376016) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 9372062992111659581512) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 675616911396077580) (lf 1056857) (lf 1056857)) (node (lf 3195173) (lf 9224416980828165046342) (lf 3195173) (lf 3195173))) (node (node (lf 89462576903014139050622984) (lf 6862963500321660567580) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15772377293) (lf 17248124940) (lf 15772377293) (lf 15772377293)) (node (lf 1007723) (lf 9529622542) (lf 1007723) (lf 1007723)) (lf 3391835)))) (node (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 9371783744745506291740) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14832738445) (lf 1107974028549603342) (lf 14832738445) (lf 14832738445)) (node (lf 2007283) (lf 7748524301755060109326) (lf 2007283) (lf 2007283))) (node (node (lf 43432789811215) (lf 1116976278525206552) (lf 43432789811215) (lf 43432789811215)) (node (lf 133053122248850) (lf 7379535391378320605224) (lf 133053122248850) (lf 133053122248850)) (node (lf 52232641470487) (lf 1107976778603741222) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854496202495295672) (lf 891795194289274902) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100615985504407) (lf 1135020364117164099) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107373) (lf 9150666020136072118318) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 891787497707831304) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 16375513114) (lf 3350935) (lf 3350935))) (node (node (lf 999903581619609742) (lf 8043483061248158040088) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 116561924391044) (lf 9372081032898448162936) (lf 116561924391044) (lf 116561924391044)) (node (lf 23757406274) (lf 738667307118837772) (lf 23757406274) (lf 23757406274)) (node (lf 3309867) (lf 9224480037820018114642) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110511187435657) (lf 3211639) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 8043537107742221467678) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465169) (lf 141303619682324) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028053) (lf 9076842997451894620174) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927828394321764490) (lf 774706001822973982) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 65424633159703) (lf 7527055302971760164908) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1157562556476244038) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372081034554964132026) (lf 9224119716864478986262) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 972878685320454294) (lf 7600743184681767469072) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341855) (lf 8855401025763917086774) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 7748524298456525225992) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 115459727441956) (lf 3293455) (lf 3293455))) (node (node (lf 160532187676709) (lf 7600842268271616311320) (lf 160532187676709) (lf 160532187676709)) (node (lf 117661570236615) (lf 10805641224) (lf 117661570236615) (lf 117661570236615)) (node (lf 15638257831) (lf 9224119711366920847372) (lf 15638257831) (lf 15638257831)) (lf 3211591))) (node (node (node (lf 1155211) (lf 3277179) (lf 1155211) (lf 1155211)) (node (lf 855780697969049742) (lf 7379535385880762466334) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1728595) (lf 108856349040666) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 213012) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015049) (lf 810742495423397932) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639541) (lf 9150539918246993887276) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 141303619682412) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606779068) (lf 134150485868566) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 33537051025429) (lf 7822131135164449013776) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 9371927876426256826426) (lf 466993) (lf 466993)) (node (lf 17114587355) (lf 639588114242846732) (lf 17114587355) (lf 17114587355)) (node (lf 3490073) (lf 134151559610406) (lf 3490073) (lf 3490073))) (node (node (lf 127005875314855) (lf 6862900449926877265948) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906183) (lf 747686058225090572) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 1098955282677858316) (lf 136905372803241) (lf 136905372803241)) (lf 3539279))) (node (node (node (lf 112711552835723) (lf 711647910458277904) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702673) (lf 8043744273325080887326) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 1044925284308811812) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 1098987168514752532) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1243039678521868309) (lf 963865983540813870) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4228341787) (lf 9297996778346138517550) (lf 4228341787) (lf 4228341787)) (node (lf 1794139) (lf 7305541231908302716936) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 1098987168514752538) (lf 1056889) (lf 1056889))) (node (node (lf 34636696870927) (lf 8043618164838932889616) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 9372062994310682837068) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 891789696731086860) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 1126008766681940038) (lf 3326245) (lf 3326245))) (node (node (lf 101716168335525) (lf 9371720694350722990108) (lf 101716168335525) (lf 101716168335525)) (node (lf 128657491869900) (lf 1125988426924900364) (lf 128657491869900) (lf 128657491869900)) (node (lf 68727060930605) (lf 8559964868217642598414) (lf 68727060930605) (lf 68727060930605)) (lf 3375457))))) (node (node (node (node (node (lf 17314627594) (lf 3514795) (lf 17314627594) (lf 17314627594)) (node (lf 128104447402121) (lf 8043591149838238384156) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 88520215707662) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 891790796242763790) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 918813493921603600) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653521) (lf 9371927861033094037534) (lf 11879653521) (lf 11879653521)) (node (lf 14564368595) (lf 11007172644) (lf 14564368595) (lf 14564368595)) (node (lf 2039929) (lf 14093533204) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 1144009971319988270) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548349) (lf 9150485876150976970798) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 9224002615577585745928) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105585) (lf 14093533210) (lf 2105585) (lf 2105585))) (node (node (lf 52231030431767) (lf 9372026932528314974224) (lf 52231030431767) (lf 52231030431767)) (node (lf 680003) (lf 9150548947436481200212) (lf 680003) (lf 680003)) (node (lf 1810649) (lf 1098955282677137420) (lf 1810649) (lf 1810649)) (node (lf 3309863) (lf 9224480031222948347974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188972293469110281) (lf 3408241) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3959808011) (lf 9298122869240100470812) (lf 3959808011) (lf 3959808011)) (node (lf 12322848423588720590862) (lf 90170758299668) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 2056435) (lf 9076689875064563744782) (lf 2056435) (lf 2056435))) (node (node (lf 9961593097067841052682) (lf 783712101566103580) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11363716799950966136868) (lf 7600959370658021179432) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426780905495) (lf 945864782056669254) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 1098960780235325462) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 118209782210711) (lf 1117024657037197379) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 8043618184630142189620) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 82472499068936) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 7748380198661611896868) (lf 3547567) (lf 3547567))) (node (node (lf 270361) (lf 6862900447727854010392) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 725156514947497992) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 76973061914636) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 16375513196) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900812294115631236) (lf 3342711) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 96768634421388) (lf 9371720695450234617886) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965201) (lf 738672804677034006) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 134149948997646) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9346855575561) (lf 927828389891956766) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282290327) (lf 9297969755648862617644) (lf 12282290327) (lf 12282290327)) (node (lf 9076798002144061571270) (lf 17248698450) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366109) (lf 9224263832052555104278) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50029859676187) (lf 6862891436130552741904) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 8043681238323460374586) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 9076689871766028861448) (lf 6376087639) (lf 6376087639)) (node (lf 3522833) (lf 7748524314949199642662) (lf 3522833) (lf 3522833))) (node (node (lf 810742502202318980) (lf 8043618169236979400728) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535120453641) (lf 639588115115261964) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 9002902897670079692812) (lf 1908841) (lf 1908841)) (lf 3408201))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 104465350049934) (lf 8855274911780210950174) (lf 104465350049934) (lf 104465350049934)) (node (lf 1522266157712302146) (lf 17247862810) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140204444672215) (lf 90167201529876) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7674566190327676371080) (lf 954857684640227372) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639145) (lf 9298140892434703007788) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 17248977012) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893577273406) (lf 11006148634) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 85837127663781805736280084) (lf 6420223621556246741008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 9372080998813587701818) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 7748272099076415275020) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 115462009143366) (lf 3391773) (lf 3391773))) (node (node (lf 126456052383911) (lf 8043492070646436053020) (lf 126456052383911) (lf 126456052383911)) (node (lf 15638143177) (lf 1157540562351046668) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 137448349712396) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293523)))) (node (node (node (node (lf 9799024772) (lf 3228003) (lf 9799024772) (lf 9799024772)) (node (lf 128104447385737) (lf 9371765730346996776988) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285802504204) (lf 891801246435426318) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 140753663492304) (lf 9529671694) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 7527046280383705464964) (lf 1080943082922860560) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405011) (lf 7379481348182792060968) (lf 12282405011) (lf 12282405011)) (node (lf 16443449557) (lf 891803996489564198) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950812216) (lf 134148204101652) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1252047977422454807) (lf 1080973869248479299) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107771) (lf 9150512897748741242926) (lf 8389107771) (lf 8389107771)) (node (lf 16846135515) (lf 7305550239107557474312) (lf 16846135515) (lf 16846135515)) (node (lf 3227907) (lf 127550597431322) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550798350) (lf 6346382606463792283672) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15369674953) (lf 9372026971011221946454) (lf 15369674953) (lf 15369674953)) (node (lf 1777873) (lf 6124994649384040972300) (lf 1777873) (lf 1777873)) (node (lf 3457321) (lf 14093746258) (lf 3457321) (lf 3457321)))) (node (node (node (lf 84122371432581) (lf 3506545) (lf 84122371432581) (lf 84122371432581)) (node (lf 1342130966965354506) (lf 9298140883638609985564) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 14966972615) (lf 141300532297748) (lf 14966972615) (lf 14966972615)) (node (lf 68727597867061) (lf 115458251046926) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113809185431691) (lf 954848888547205148) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443220149) (lf 8855364989270316662824) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748119) (lf 13288128545) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140411) (lf 7748371183765775745046) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 963870386419851410) (lf 5756068777307456864272) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341815) (lf 8043618185729653817398) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 9127018504) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 7748524313849688014884) (lf 3293449) (lf 3293449))) (node (node (lf 1319065) (lf 8043492068447412797464) (lf 1319065) (lf 1319065)) (node (lf 1468220762355195970) (lf 88519813054472) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1908965) (lf 1125976880844062732) (lf 1908965) (lf 1908965)) (node (lf 3408193) (lf 137455329034356) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 6862999530218191224862) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 1157552657650221078) (lf 14027448465) (lf 14027448465)) (node (lf 9150688575524852891828) (lf 738672804676943892) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 44531361882121) (lf 774711499381112872) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802505322663) (lf 9297996777246626889772) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 15570575464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 9002956946363166375958) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738740763) (lf 6198817656675055681552) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 8043735281518988918842) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 9002956938666584981512) (lf 6376054863) (lf 6376054863)) (node (lf 3326229) (lf 9224263840848648126502) (lf 3326229) (lf 3326229))) (node (node (lf 1026919682631049348) (lf 9372026936926361485336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101532535098593320968) (lf 141296639574028) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66527500509225) (lf 945832894810177548) (lf 66527500509225) (lf 66527500509225)) (lf 3539273))) (node (node (node (lf 9887797121270329483274) (lf 3383707) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288702993) (lf 7600959365160463040542) (lf 3288702993) (lf 3288702993)) (node (lf 120410819158163) (lf 135250735710234) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204310421719) (lf 91266713174036) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237139) (lf 1116987273641484332) (lf 1237139) (lf 1237139)) (node (lf 12416622745) (lf 9372026947921477763116) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 16778535034) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619838) (lf 11140382746) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 120958896832669) (lf 7600833256674315042832) (lf 120958896832669) (lf 120958896832669)) (node (lf 1548473) (lf 8855401035659521736776) (lf 1548473) (lf 1548473)) (node (lf 778273) (lf 9002650696090946486284) (lf 778273) (lf 778273)) (node (lf 3408159) (lf 1044943972449714246) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241189) (lf 9371657643955939688476) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698537165) (lf 88520082161676) (lf 14698537165) (lf 14698537165)) (node (lf 1925227) (lf 891790796242714638) (lf 1925227) (lf 1925227)) (lf 3539285)))) (node (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 8560081976655523119240) (lf 8855274910680699322396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679501) (lf 9529729038) (lf 1679501) (lf 1679501)) (node (lf 16577896691) (lf 90169483231246) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 783709902542848024) (lf 1171471) (lf 1171471)) (node (lf 16308986039) (lf 9150368779262130241576) (lf 16308986039) (lf 16308986039)) (node (lf 48934106587207) (lf 11141390374) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812360920) (lf 16778215444) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 87421443301523) (lf 1144026463994478659) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107757) (lf 9150548926545760272430) (lf 8389107757) (lf 8389107757)) (node (lf 16846119123) (lf 78074452492296) (lf 16846119123) (lf 16846119123)) (node (lf 3293443) (lf 884762) (lf 3293443) (lf 3293443))) (node (node (lf 855771900802154638) (lf 7379400274593406222360) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14295867525) (lf 9298276037806919712880) (lf 14295867525) (lf 14295867525)) (node (lf 1712289) (lf 82472767504396) (lf 1712289) (lf 1712289)) (node (lf 3195179) (lf 134154512400466) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110511187370117) (lf 3309941) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234853) (lf 6420223629252828135454) (lf 7315234853) (lf 7315234853)) (node (lf 1712209) (lf 17247862804) (lf 1712209) (lf 1712209)) (node (lf 1675405039931916340) (lf 1044913186124136462) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 96217938911371) (lf 1116978477548462108) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 9372026945722454507560) (lf 1499191) (lf 1499191)) (node (lf 135804653068499) (lf 1157560357452955718) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034555501134042) (lf 7305658333195195957270) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 84628054252200188107210760) (lf 6420151563962208682000) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 9371873831031705026614) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 90169080578056) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 9002902910864219226148) (lf 3260685) (lf 3260685))) (node (node (lf 1315079681447624741) (lf 6715371531134182948888) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127008023060679) (lf 945844441561317384) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 7748380185467472363532) (lf 1876133) (lf 1876133)) (lf 3522881))) (node (node (node (lf 122891) (lf 3187075) (lf 122891) (lf 122891)) (node (lf 4228243471) (lf 8855256897381701435422) (lf 4228243471) (lf 4228243471)) (node (lf 16174948553) (lf 90170758299674) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511255) (lf 10066509844) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849055752) (lf 1116985074618228776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 7896125292435443646508) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 1157560359734657128) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606975708) (lf 10067214358) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10404369013426501148682) (lf 6862900443329807499280) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516129) (lf 8855419042361449857082) (lf 516129) (lf 516129)) (node (lf 8523603999) (lf 1125974681821478920) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 9224416963235979001894) (lf 3408153) (lf 3408153))) (node (node (lf 161631833538599) (lf 6420178592157042720796) (lf 161631833538599) (lf 161631833538599)) (node (lf 13490512009) (lf 738667307118895116) (lf 13490512009) (lf 13490512009)) (node (lf 128108608430249) (lf 1044912086612508684) (lf 128108608430249) (lf 128108608430249)) (lf 3359055))) (node (node (node (lf 112709673787531) (lf 3539327) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703057) (lf 9371864810638310735902) (lf 7583703057) (lf 7583703057)) (node (lf 1089988771796639890) (lf 891802890870751265) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310192311) (lf 1044943972181000212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190542357) (lf 900815587818102830) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622809) (lf 9150404811357684154414) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 1126035157578367094) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 1044943972181000218) (lf 2105473) (lf 2105473))) (node (node (lf 17044242358287) (lf 7600842263873569800208) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 9372081006510169096264) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 76967558938636) (lf 729121) (lf 729121)) (node (lf 3227941) (lf 13288439878) (lf 3227941) (lf 3227941))) (node (node (lf 89464347826477860678582280) (lf 7895981168451274506268) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14698520715) (lf 1098966829160628236) (lf 14698520715) (lf 14698520715)) (node (lf 2056427) (lf 675618011176157198) (lf 2056427) (lf 2056427)) (lf 3490139)))) (node (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959808045) (lf 8043681221830785957916) (lf 3959808045) (lf 3959808045)) (node (lf 1695823) (lf 1125988427059118094) (lf 1695823) (lf 1695823)) (node (lf 16846348531) (lf 8560181040999756775438) (lf 16846348531) (lf 16846348531))) (node (node (lf 43433863553039) (lf 1134990677303123992) (lf 43433863553039) (lf 43433863553039)) (node (lf 133053390684306) (lf 8043618178033072422952) (lf 133053390684306) (lf 133053390684306)) (node (lf 65426781003847) (lf 1125991177113255974) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 945838390623027222) (lf 2056315) (lf 2056315))) (node (node (lf 118208171548823) (lf 1117009263874179139) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107357) (lf 9372026949020989390894) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 9126969352) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 16509747226) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843072142) (lf 9297861658262689251352) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125358017413252) (lf 10805583892) (lf 125358017413252) (lf 125358017413252)) (node (lf 1892581) (lf 747674506507796492) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 15570141288) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261177481) (lf 3228023) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390243469) (lf 6862963501421172195358) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965261) (lf 135250735710228) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028021) (lf 9224416950041839468558) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927837190414786698) (lf 783713201077731358) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11437512784544570728470) (lf 7600842279266732589100) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804116164759) (lf 1157552661676752978) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298289549712696230074) (lf 7748524306153106620438) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7969822190145161576584) (lf 8043465042451602014224) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325111) (lf 9150548930943806783542) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 8560181037701221892104) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 9002956954059747770404) (lf 3408145) (lf 3408145))) (node (node (lf 99517413531813) (lf 7896026202248525037592) (lf 99517413531813) (lf 99517413531813)) (node (lf 126457663258823) (lf 17248092168) (lf 126457663258823) (lf 126457663258823)) (node (lf 16577781959) (lf 7748524300655548481548) (lf 16577781959) (lf 16577781959)) (lf 3260743))) (node (node (node (lf 1171595) (lf 3375485) (lf 1171595) (lf 1171595)) (node (lf 104465417232550) (lf 7527109338470707314718) (lf 104465417232550) (lf 104465417232550)) (node (lf 50033618231379) (lf 108862456250394) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537923154006) (lf 134148203429908) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 114908697059465) (lf 837764093187670060) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825541145) (lf 9298113870836938735660) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 135250735710316) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609204125884) (lf 135249997512726) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 51129237069845) (lf 7895918111459421437968) (lf 51129237069845) (lf 51129237069845)) (node (lf 466977) (lf 9150666026733141884986) (lf 466977) (lf 466977)) (node (lf 14967070879) (lf 5534662810227242549260) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 135251071254566) (lf 3522841) (lf 3522841))) (node (node (lf 127005875364007) (lf 7379409283991684235292) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125705) (lf 1157516373094875148) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789159081) (lf 1107962482066817036) (lf 132506789159081) (lf 132506789159081)) (lf 3162451))) (node (node (node (lf 86321394720901) (lf 756683906732064784) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686383) (lf 8855401012569777553438) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158293) (lf 1157552658589745188) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372063017957968232630) (lf 1107994367903711252) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1243039680132481045) (lf 981880382318731310) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8254873627) (lf 9371783754641110941742) (lf 8254873627) (lf 8254873627)) (node (lf 51133398278171) (lf 7748263089678137262088) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056881) (lf 1107994367903711258) (lf 1056881) (lf 1056881))) (node (node (lf 52228882915343) (lf 7600959357463881646096) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 9372081008709192351820) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 945832893064839180) (lf 1827033) (lf 1827033)) (node (lf 3162407) (lf 134153707094086) (lf 3162407) (lf 3162407))) (node (node (lf 92919941079177) (lf 6862972507520915324956) (lf 92919941079177) (lf 92919941079177)) (node (lf 119860593524874) (lf 1157562552583929868) (lf 119860593524874) (lf 119860593524874)) (node (lf 62129722466349) (lf 82472901722126) (lf 62129722466349) (lf 62129722466349)) (lf 3408225))))) (node (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 97318121808009) (lf 6863008536317934354460) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495254456089575501) (lf 141296773840910) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 13577380161132188794928) (lf 945833992576516110) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 112711552966797) (lf 927820693310562320) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686377) (lf 9372026940224896368670) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 17248321572) (lf 14832804051) (lf 14832804051)) (node (lf 66528440393833) (lf 1098993765584617492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447000599) (lf 981886979388497978) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124085) (lf 9371864819434403758126) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185242) (lf 639585915219591176) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3162371) (lf 1098993765584617498) (lf 3162371) (lf 3162371))) (node (node (lf 86440483642843358226989070) (lf 9372080975723843518480) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 14295867593) (lf 9372026969911710318676) (lf 14295867593) (lf 14295867593)) (node (lf 1810641) (lf 1107962482066096140) (lf 1810641) (lf 1810641)) (node (lf 3326247) (lf 1044950569519480914) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989885655154697) (lf 3441009) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7181033483) (lf 9371909845535072895004) (lf 7181033483) (lf 7181033483)) (node (lf 14027448519) (lf 91270269943828) (lf 14027448519) (lf 14027448519)) (node (lf 1990867) (lf 9224263827654508593166) (lf 1990867) (lf 1990867))) (node (node (lf 9961593105864873598986) (lf 819740898585133084) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93091568025198314593222676) (lf 7896107275837910876200) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 1157540566243360838) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827243499579) (lf 1107967979624284182) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 819742003801809042) (lf 1135039055815114819) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12684992669) (lf 9371864822732938641460) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 945830694041632776) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 747687705345048612) (lf 3178761) (lf 3178761))) (node (node (lf 270353) (lf 7526983234382605828120) (lf 270353) (lf 270353)) (node (lf 12027664488512367419458) (lf 1157502079175065608) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1990891) (lf 9395453964) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 16509747308) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294652502148) (lf 3375481) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103365905588364) (lf 6862972508620426952734) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448525) (lf 738678859641421846) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618513108) (lf 135249460641806) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26939175854093) (lf 981871586225709086) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388711) (lf 9371765739143089799212) (lf 16577388711) (lf 16577388711)) (node (lf 8191327264458147414166) (lf 1108000967859552338) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 8560235088593331830806) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 32437539397643) (lf 7600761199080276983824) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819292319) (lf 8043699252721969889338) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 8560235080896750436360) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 891803992932794406) (lf 3178773) (lf 3178773))) (node (node (lf 1026919682631073957) (lf 9371864807339775852568) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259986953) (lf 725157614727577612) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 9076689873965052117004) (lf 66528037642313) (lf 66528037642313)) (lf 3424585))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 9150422816960100646942) (lf 1450033) (lf 1450033)) (node (lf 1522266157846519874) (lf 1318938) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204444672183) (lf 11006148628) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7674638256168252850316) (lf 963864884029186092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 9371927868729675431980) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 16510099574) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893308837950) (lf 891803990382395418) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 85837127663781805736230924) (lf 7600815242275805528080) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564849) (lf 9371864833728054919240) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 8559928838321111941132) (lf 14966972575) (lf 14966972575)) (node (lf 3440925) (lf 9002956972751445442630) (lf 3440925) (lf 3440925))) (node (node (lf 126456052433063) (lf 8855148809891132719132) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270217) (lf 1044923633632083980) (lf 14564270217) (lf 14564270217)) (node (lf 9150634525732254580904) (lf 9224470992137856385036) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342675)))) (node (node (node (node (lf 9463472261) (lf 3260771) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 7822257242551085383708) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712333) (lf 945844441963970574) (lf 1712333) (lf 1712333)) (node (lf 140753663492272) (lf 1107963581577773070) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 7527046286980976582794) (lf 1134986279256612880) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308953269) (lf 7600842277067709333544) (lf 16308953269) (lf 16308953269)) (node (lf 16443482325) (lf 945847192018108454) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445145505848) (lf 137447141638164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1252047979033067543) (lf 1117002666804314179) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074909) (lf 9298086850338686091310) (lf 4094074909) (lf 4094074909)) (node (lf 14967070931) (lf 7748272096877392019464) (lf 14967070931) (lf 14967070931)) (node (lf 3252619) (lf 15570108442) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550765582) (lf 6420169582758764707864) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14295834757) (lf 9372081014206750490710) (lf 14295834757) (lf 14295834757)) (node (lf 2105561) (lf 7305586270103599759372) (lf 2105561) (lf 2105561)) (node (lf 3506473) (lf 1098993765584830546) (lf 3506473) (lf 3506473)))) (node (node (node (lf 92918464454789) (lf 3539313) (lf 92918464454789) (lf 92918464454789)) (node (lf 1342130966965370890) (lf 9371927859933582409756) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 13893165199) (lf 141301337702420) (lf 13893165199) (lf 13893165199)) (node (lf 66528305913909) (lf 9002956941965119864846) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 96217938927759) (lf 963856087936163868) (lf 96217938927759) (lf 96217938927759)) (node (lf 16443154597) (lf 9150512894450206359592) (lf 16443154597) (lf 16443154597)) (node (lf 135804250415303) (lf 13288874054) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067032763) (lf 738672809508896790) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1253401) (lf 5829855753602429288464) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 8855274924974350483510) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 1098953083653931016) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 8560181053094384680996) (lf 3326217) (lf 3326217))) (node (node (lf 1319057) (lf 8855148807692109463576) (lf 1319057) (lf 1319057)) (node (lf 1468220762757849154) (lf 747686057956655112) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15638241445) (lf 7305649320498383061004) (lf 15638241445) (lf 15638241445)) (lf 3440961))) (node (node (node (lf 1812045835) (lf 3473785) (lf 1812045835) (lf 1812045835)) (node (lf 3288719375) (lf 8043591150937750011934) (lf 3288719375) (lf 3288719375)) (node (lf 14027432137) (lf 10805755926) (lf 14027432137) (lf 14027432137)) (node (lf 9298262528114529304756) (lf 747680004065902612) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82209907356971112272592904) (lf 783718698635870248) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135801968320663) (lf 9371783753541599313964) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 17248878696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 9224317875248083648534) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10404224882845128286218) (lf 6346391609265000529936) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325151) (lf 8043744288718243676218) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 127552476479496) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 115459861659686) (lf 3211543) (lf 3211543))) (node (node (lf 1368103) (lf 9372080980121890029592) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1157507577001721868) (lf 14027399367) (lf 14027399367)) (node (lf 1621357445551554600) (lf 115458116829196) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391821))) (node (node (node (lf 9887797121271134789642) (lf 3408255) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7583703085) (lf 8043681222930297585694) (lf 7583703085) (lf 7583703085)) (node (lf 133605361377491) (lf 137449758998554) (lf 133605361377491) (lf 133605361377491)) (node (lf 135805995245751) (lf 11140382740) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14161207443) (lf 1135001672419401772) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 9298276000423524368428) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 17249026170) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099733975230) (lf 1098969576328445978) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282853224588) (lf 9371720687753653223440) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 9150548940839411433544) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 9076437672385918910476) (lf 761945) (lf 761945)) (node (lf 3522847) (lf 127556637229126) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241161) (lf 6862945485923151052828) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278989) (lf 141296640294924) (lf 15772278989) (lf 15772278989)) (node (lf 8255283307) (lf 945833992576466958) (lf 8255283307) (lf 8255283307)) (lf 3359063)))) (node (node (node (node (lf 1155205) (lf 3211625) (lf 1155205) (lf 1155205)) (node (lf 8560118005452542083208) (lf 9150422815860589019164) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832738445) (lf 10805690382) (lf 14832738445) (lf 14832738445)) (node (lf 16846332147) (lf 7748380186566983991310) (lf 16846332147) (lf 16846332147))) (node (node (lf 17043571204107) (lf 981868287690825752) (lf 17043571204107) (lf 17043571204107)) (node (lf 102266796671122) (lf 7896026211044618059816) (lf 102266796671122) (lf 102266796671122)) (node (lf 48934106587159) (lf 17248337958) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 1126034055449444372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100615582834835) (lf 1080977167783411779) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107741) (lf 9298122879135705120814) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051474) (lf 9002650693891923230728) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3318163) (lf 134148204101658) (lf 3318163) (lf 3318163))) (node (node (lf 999887088878010510) (lf 7600761203478323494936) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 15369609349) (lf 9372063014101892137072) (lf 15369609349) (lf 15369609349)) (node (lf 9445732885817342951584) (lf 9002686724887965515788) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244331) (lf 135254024044626) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261111941) (lf 3342709) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234829) (lf 6862945487022662680606) (lf 7315234829) (lf 7315234829)) (node (lf 5436465225) (lf 1318932) (lf 5436465225) (lf 5436465225)) (node (lf 1675407238955171892) (lf 127552879132686) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 113811198828687) (lf 1134992876326379548) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424767508503) (lf 9372062974519473537064) (lf 65424767508503) (lf 65424767508503)) (node (lf 122609976631447) (lf 1126008766681628705) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372081034555501134010) (lf 7748380190965030502422) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 84628054252200188107194376) (lf 6641512492847125954576) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341879) (lf 7896161326730020814902) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 7748380183268449107976) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 8560235096289913225252) (lf 3293453) (lf 3293453))) (node (node (lf 160531650773029) (lf 7895981166252251250712) (lf 160531650773029) (lf 160531650773029)) (node (lf 127008023109831) (lf 1157552656710696968) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 747674511205515276) (lf 16577798375) (lf 16577798375)) (lf 3547567))) (node (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 97318524477583) (lf 9150404802561591132190) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 141298250317850) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511223) (lf 108856348983316) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 79724190736521) (lf 1134999473396146216) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639543) (lf 9150503889449974857772) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 1126027460996972648) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975676) (lf 1098960780235997206) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1286173) (lf 7379409277394614468624) (lf 1286173) (lf 1286173)) (node (lf 499761) (lf 9150566947541339553850) (lf 499761) (lf 499761)) (node (lf 14967070935) (lf 135249057988616) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 11140956198) (lf 3424537) (lf 3424537))) (node (node (lf 100617059377319) (lf 6641539521041959993372) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 738678858970333196) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 127552744914956) (lf 128108474212521) (lf 128108474212521)) (lf 3440975))) (node (node (node (lf 95118293049483) (lf 684626312694005776) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702701) (lf 7896161313535881281566) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970819895442) (lf 1157533966891794468) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 135805189939383) (lf 108858899480596) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801155093) (lf 918829986596020270) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 7600896323561772761134) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1157562559697469558) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 108858899480602) (lf 1056895) (lf 1056895))) (node (node (lf 34636696870935) (lf 7895990169053459496976) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 9371900864724097204300) (lf 1515681) (lf 1515681)) (node (lf 663585) (lf 738667307118788620) (lf 663585) (lf 663585)) (node (lf 3260709) (lf 1098987168515063878) (lf 3260709) (lf 3260709))) (node (node (lf 89464347826477860678565896) (lf 8043555121041219354652) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15772377295) (lf 1157559254048997388) (lf 15772377295) (lf 15772377295)) (node (lf 68727060930667) (lf 7305586271203111387150) (lf 68727060930667) (lf 68727060930667)) (lf 3539291)))) (node (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154485259) (lf 8043699236229295472668) (lf 3154485259) (lf 3154485259)) (node (lf 44535523106831) (lf 141297310679060) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880275) (lf 891790798793261070) (lf 16577880275) (lf 16577880275))) (node (node (lf 43432789794827) (lf 1143997876692082712) (lf 43432789794827) (lf 43432789794827)) (node (lf 133053390700690) (lf 8855274917277769089064) (lf 133053390700690) (lf 133053390700690)) (node (lf 47834326425623) (lf 1157562554328760358) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979499) (lf 1044917583901573142) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 118209782161559) (lf 1080983764853276739) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091067) (lf 9372062977818008420398) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 675614712641273864) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 16778215450) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 9371648634557661675544) (lf 1318945) (lf 1318945)) (node (lf 125358554284164) (lf 141302814277665) (lf 125358554284164) (lf 125358554284164)) (node (lf 1925349) (lf 891789696731136012) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 1099005860212736104) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460010125) (lf 7379472335485979164702) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448785) (lf 141303753916436) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 9530343438) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 927837191354318991) (lf 810734798842003486) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639143) (lf 9150368781461153497132) (lf 12416639143) (lf 12416639143)) (node (lf 135804653068487) (lf 115455969345569) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372076526007534436538) (lf 8560181045397803286550) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 972878685320454280) (lf 9297843639466133225488) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325103) (lf 9372026953419035902006) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 891787500258377736) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 11006738468) (lf 3440913) (lf 3440913))) (node (node (lf 99517145063557) (lf 8855256894083166552088) (lf 99517145063557) (lf 99517145063557)) (node (lf 126458200129735) (lf 1157559253780561928) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781927) (lf 8560181039900245147660) (lf 16577781927) (lf 16577781927)) (lf 3293511))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 96768768655502) (lf 7822257243650597011486) (lf 96768768655502) (lf 96768768655502)) (node (lf 12470404365078758056002) (lf 115459526115354) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1684412239320891446) (lf 135247849275412) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 97316510998665) (lf 900814488306475052) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 8855401020266358947884) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 137449758998636) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 137449020801046) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025421) (lf 8043492064049366286352) (lf 33537051025421) (lf 33537051025421)) (node (lf 401441) (lf 9372026955618059157562) (lf 401441) (lf 401441)) (node (lf 14967038159) (lf 639588114645499916) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 137450094542886) (lf 3244315) (lf 3244315))) (node (node (lf 100067236446375) (lf 7600770212876601507868) (lf 100067236446375) (lf 100067236446375)) (node (lf 128106595147913) (lf 891789696731193356) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 1125976880844734476) (lf 136904835670185) (lf 136904835670185)) (lf 3195219))) (node (node (node (lf 112709673787525) (lf 774698305241579536) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686313) (lf 8855419026968287068190) (lf 11879686313) (lf 11879686313)) (node (lf 12544200349672429731860) (lf 90167201529889) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9150697582724241866934) (lf 1126008766681628692) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1243039680132513813) (lf 1080959575597277230) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16845873339) (lf 7600959373956556062766) (lf 16845873339) (lf 16845873339)) (node (lf 52232909905947) (lf 8559919828922833928200) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105599) (lf 1126008766681628698) (lf 2105599) (lf 2105599))) (node (node (lf 52231030431771) (lf 7600977371862391160848) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 9150666037728258162766) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 1044912086343385100) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 135253218738246) (lf 3211559) (lf 3211559))) (node (node (lf 128104447402149) (lf 7527055294175667142684) (lf 128104447402149) (lf 128104447402149)) (node (lf 128656686547082) (lf 88520215658510) (lf 128656686547082) (lf 128656686547082)) (node (lf 68726792233005) (lf 9002686725987477143566) (lf 68726792233005) (lf 68726792233005)) (lf 3440993))))) (node (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 7896026204447548293148) (lf 128104984289445) (lf 128104984289445)) (node (lf 1495245659191222284) (lf 738678859104550926) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 13577380161131920359472) (lf 1044913185855062030) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 6346382602072256233604) (lf 963849490866397200) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 9372080983420424912926) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206611) (lf 1125990077601628196) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950943320) (lf 15570108436) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 47832447049751) (lf 1135009369000796218) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124077) (lf 7896134300734210031662) (lf 4094124077) (lf 4094124077)) (node (lf 14832853203) (lf 5534662808028219293704) (lf 14832853203) (lf 14832853203)) (node (lf 3195139) (lf 1108000964973576218) (lf 3195139) (lf 3195139))) (node (node (lf 86441664234464075638292494) (lf 5829873772398985314328) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 15369609417) (lf 9372081013107238862932) (lf 15369609417) (lf 15369609417)) (node (lf 2105565) (lf 675616911664529420) (lf 2105565) (lf 2105565)) (node (lf 3408169) (lf 127557442535506) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1188989886728896521) (lf 3457393) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1342104577880981514) (lf 8855419025868775440412) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14027448463) (lf 141298384551956) (lf 14027448463) (lf 14027448463)) (node (lf 2007157) (lf 8560235084195285319694) (lf 2007157) (lf 2007157))) (node (node (lf 87420906365067) (lf 837755297094647836) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416622757) (lf 9371846801737359360040) (lf 12416622757) (lf 12416622757)) (node (lf 119311441748167) (lf 1157552660871446598) (lf 119311441748167) (lf 119311441748167)) (node (lf 13946297033705294348346) (lf 1125982378402201622) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 963857191877664914) (lf 1135043453861691459) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091053) (lf 9372026952319524274228) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1044909887320178696) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 91270471270436) (lf 3211529) (lf 3211529))) (node (node (lf 1319071) (lf 7600770210677578252312) (lf 1319071) (lf 1319071)) (node (lf 12027664488512367419458) (lf 725157614459142152) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 133056612319460) (lf 1098955282677186572) (lf 133056612319460) (lf 133056612319460)) (node (lf 3350935) (lf 16778215532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652559497) (lf 3408249) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103365704188044) (lf 7379481342685233922078) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027448521) (lf 1157515274254319638) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618513076) (lf 137448483930126) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 44531361898509) (lf 1116979577060089886) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577388695) (lf 7527109346167288709164) (lf 16577388695) (lf 16577388695)) (node (lf 9076798002144061571222) (lf 1157560358258262098) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419772) (lf 945838392368316438) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50029725442059) (lf 8043483056850111528976) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325175) (lf 9150503897146556252218) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 945830695786921992) (lf 8523604059) (lf 8523604059)) (node (lf 3277077) (lf 108862791794726) (lf 3277077) (lf 3277077))) (node (node (lf 1026915284316102788) (lf 7896161310237346398232) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12101460473106039095304) (lf 1157503178955145228) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 66528037642281) (lf 9224263826554996965388) (lf 66528037642281) (lf 66528037642281)) (lf 3457353))) (node (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719377) (lf 9297996769550045495326) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 2105370) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775440087) (lf 891803990382395412) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7674638256168252850312) (lf 981879282807103532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 9150666019036560490540) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 17248993398) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889951) (lf 945847186716147738) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 103364831715468) (lf 6420241635954756255760) (lf 103364831715468) (lf 103364831715468)) (node (lf 1564833) (lf 8855365006862502707272) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 639588120148426764) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 9076743949046417866822) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 9150296715071022415900) (lf 1384489) (lf 1384489)) (node (lf 15638012041) (lf 1157552656979132428) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579047833768) (lf 675618010907705358) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391829)))) (node (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 7896044218846057807900) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432077) (lf 1044923633766301710) (lf 14027432077) (lf 14027432077)) (node (lf 140753663295664) (lf 7305649321597894688782) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7527046286980775231620) (lf 702645109250031640) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550840467) (lf 7895990182247599030312) (lf 12550840467) (lf 12550840467)) (node (lf 1098999269854716114) (lf 1044926383820439590) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955257345633878072) (lf 16375513108) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10256777044239291973655) (lf 1080976068271767619) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8389107765) (lf 9371873826633658515502) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 8559928836122088685576) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 1099005860212703258) (lf 3260675) (lf 3260675))) (node (node (lf 105014031999119) (lf 6641530511643681980440) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369576581) (lf 9372026973210245202010) (lf 15369576581) (lf 15369576581)) (node (lf 1777825) (lf 7748308127873434304524) (lf 1777825) (lf 1777825)) (node (lf 3522857) (lf 1108000964973789266) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110510650499205) (lf 3178869) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 9372026939125384740892) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 141302814277652) (lf 14966972559) (lf 14966972559)) (node (lf 68727329169461) (lf 9076743918260092289038) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113810124972175) (lf 981870486714081308) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025317) (lf 8855401018067335692328) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 17248600134) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578791611) (lf 90170020102166) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 13745439023113) (lf 6198790635077291409424) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341883) (lf 9371846809433940754486) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 1107960283042889736) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 891802893421166628) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 6420223625954293252120) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 891801246032773128) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007269) (lf 7748371178268217606156) (lf 2007269) (lf 2007269)) (lf 3473729))) (node (node (node (lf 106507) (lf 3506553) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 6863008537417445982238) (lf 4228243495) (lf 4228243495)) (node (lf 16174948557) (lf 17248206870) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040562678857908) (lf 945838390622994452) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 82209907429036952849072140) (lf 900812289283219496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 7896107278036934131756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1157559260223012968) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 1044917584170647574) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10404368998033204142090) (lf 6420178585559972954128) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 516153) (lf 8855401027962940342330) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 9224416946743304585224) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 9002956955159259398182) (lf 3277079) (lf 3277079))) (node (node (lf 161631296618535) (lf 6198817663272125448220) (lf 161631296618535) (lf 161631296618535)) (node (lf 14564270279) (lf 88520081489932) (lf 14564270279) (lf 14564270279)) (node (lf 1621361843598065704) (lf 9002956940865608237068) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3457357))) (node (node (node (lf 86321394720907) (lf 3473791) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288670225) (lf 7600977379558972555294) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954121427) (lf 141304022384666) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310323415) (lf 1125991174495322132) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1728659) (lf 1144008871808360492) (lf 1728659) (lf 1728659)) (node (lf 12416524441) (lf 9372080991117006307372) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 1157560360539963508) (lf 16711885013) (lf 16711885013)) (node (lf 1153061709118423230) (lf 1125991174495322138) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 990895282853224588) (lf 7379481334988652527632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548449) (lf 9372026963314640552008) (lf 1548449) (lf 1548449)) (node (lf 761889) (lf 9224011624975863758860) (lf 761889) (lf 761889)) (node (lf 3178789) (lf 9003056051943247773766) (lf 3178789) (lf 3178789))) (node (node (lf 57727112224777) (lf 8043537106642709839900) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214347) (lf 10805673996) (lf 13893214347) (lf 13893214347)) (node (lf 893035) (lf 1044913185855012878) (lf 893035) (lf 893035)) (lf 3359067)))) (node (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 9297996768450533867548) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432077) (lf 17248141326) (lf 14027432077) (lf 14027432077)) (node (lf 16443662547) (lf 91268994875406) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603766799) (lf 1080947480969371672) (lf 25840603766799) (lf 25840603766799)) (node (lf 133053390700724) (lf 9371765736944066543656) (lf 133053390700724) (lf 133053390700724)) (node (lf 65427317907539) (lf 1098969579348983846) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302006923448) (lf 738672804676976662) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 118207768879251) (lf 1117005965339246659) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107381) (lf 9371909855430677545006) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 9224011622776840503304) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 135247849947162) (lf 3326211) (lf 3326211))) (node (node (lf 999903581619609750) (lf 7895909108658213191704) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 125358554317000) (lf 9372081028500401651824) (lf 125358554317000) (lf 125358554317000)) (node (lf 876611) (lf 9224047653772882788364) (lf 876611) (lf 876611)) (node (lf 3260715) (lf 137453047332946) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92919001391241) (lf 3162487) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 7600815249972386922526) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 2105364) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576213) (lf 9003056021156922195982) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 783713206245908618) (lf 1144000075715338268) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 34638307581975) (lf 9372080988917983051816) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164807) (lf 1126008769299300422) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034555501002938) (lf 747680008763654166) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 828750302635278472) (lf 6862873421732043227152) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228243487) (lf 9371900852629469298742) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 9224119709167897591816) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 945846088949710884) (lf 3244303) (lf 3244303))) (node (node (lf 160532187643941) (lf 7379481339386699038744) (lf 160532187643941) (lf 160532187643941)) (node (lf 1035945575865450695) (lf 141296371859464) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638257863) (lf 91268860657676) (lf 15638257863) (lf 15638257863)) (lf 3162439))) (node (node (node (lf 9597722763) (lf 3244411) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 9371765731446508404766) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948497) (lf 91270269943834) (lf 16174948497) (lf 16174948497)) (node (lf 66528440148023) (lf 127550328356884) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697059469) (lf 783720897659125804) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639449) (lf 9371864818334892130348) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 2105452) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 1125982378402873366) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15944730714125) (lf 7526983229984559317008) (lf 15944730714125) (lf 15944730714125)) (node (lf 499745) (lf 9298140900131284402234) (lf 499745) (lf 499745)) (node (lf 14967070927) (lf 137448081276936) (lf 14967070927) (lf 14967070927)) (node (lf 3473689) (lf 1125991174495895590) (lf 3473689) (lf 3473689))) (node (node (lf 127005338443943) (lf 6715326497336932417564) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455614601) (lf 1157515273583230988) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 9396125708) (lf 136905372803273) (lf 136905372803273)) (lf 3457359))) (node (node (node (lf 112710479093899) (lf 702640711203520528) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702697) (lf 8043735266125826129950) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970954113170) (lf 945846087204503585) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9372063017957968363734) (lf 13288128532) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1243022086335823893) (lf 954858784151855150) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094124059) (lf 8043618181331607306286) (lf 4094124059) (lf 4094124059)) (node (lf 16711884953) (lf 5239505895649074839560) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 13288128538) (lf 1056893) (lf 1056893))) (node (node (lf 52228882915351) (lf 9371765723749927010320) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 9372026965513663807564) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 747674506507747340) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309861) (lf 1107994367904022598) (lf 3309861) (lf 3309861))) (node (node (lf 97318121824421) (lf 9297933718055750565916) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698537099) (lf 1107974028415385612) (lf 14698537099) (lf 14698537099)) (node (lf 68727060930637) (lf 7748308128972945932302) (lf 68727060930637) (lf 68727060930637)) (lf 3318163)))) (node (node (node (node (lf 40134926016521) (lf 3285391) (lf 40134926016521) (lf 40134926016521)) (node (lf 7181033517) (lf 9371864809538799108124) (lf 7181033517) (lf 7181033517)) (node (lf 1504253957957607494) (lf 10804740116) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 2023667) (lf 108861181181966) (lf 2023667) (lf 2023667))) (node (node (lf 43433863536651) (lf 711654507528044572) (lf 43433863536651) (lf 43433863536651)) (node (lf 1482805) (lf 9150422822457658785832) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 945864778902454305) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 82470620053526) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100615985488019) (lf 1117012562409111619) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 9372080992216517935150) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 7748308125674411048968) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 1108019656671526938) (lf 3482023) (lf 3482023))) (node (node (lf 270367) (lf 6346391613663047041048) (lf 270367) (lf 270367)) (node (lf 125358554316932) (lf 17247862817) (lf 125358554316932) (lf 125358554316932)) (node (lf 1990885) (lf 945832893064888332) (lf 1990885) (lf 1990885)) (node (lf 3506477) (lf 134155988795496) (lf 3506477) (lf 3506477)))) (node (node (node (lf 756688309946753156) (lf 3277175) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 846773498580074636) (lf 7895981169550786134046) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965257) (lf 137449758998548) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461525) (lf 1107963581578444814) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 927837191354310794) (lf 837756396606275614) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 101717107859607) (lf 7822230229749414133804) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 14094180434) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 108861718052886) (lf 2072701) (lf 2072701))) (node (node (lf 17044376608779) (lf 5829873768000938803216) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325087) (lf 9372062982216054931510) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 108860778528776) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 135250937036836) (lf 3457297) (lf 3457297))) (node (node (lf 99517413499013) (lf 9150404799263056248856) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200178887) (lf 1125988426656464904) (lf 126458200178887) (lf 126458200178887)) (node (lf 15503777959) (lf 891789699281633292) (lf 15503777959) (lf 15503777959)) (lf 3342663))) (node (node (node (lf 15944059559947) (lf 3416479) (lf 15944059559947) (lf 15944059559947)) (node (lf 104465417232526) (lf 7896044219945569435678) (lf 104465417232526) (lf 104465417232526)) (node (lf 12470404365078758056002) (lf 141302814277658) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1684415537855774774) (lf 891802890870751252) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 114908697043081) (lf 918828887084392492) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639513) (lf 9150548925446248644652) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 141304022384748) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893577470014) (lf 891802890870751258) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 51129237069837) (lf 8855148803294062952464) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 9298276008120105762874) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 6051171644292049518604) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 8560235114981610897478) (lf 3277083) (lf 3277083))) (node (node (lf 1035927981531660455) (lf 7822131141761518780444) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15638077641) (lf 891801246301208588) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 134149814779916) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227987))) (node (node (node (lf 95118293082253) (lf 783705504496336912) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 9150566932148176764958) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 141298250907684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372063017957162926262) (lf 1044950569250865172) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1237015) (lf 1116988373153112110) (lf 1237015) (lf 1237015)) (node (lf 16845889723) (lf 7896107279136445759534) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694811) (lf 630578721870413832) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105597) (lf 1044950569250865178) (lf 2105597) (lf 2105597))) (node (node (lf 34636696838159) (lf 9371864802941729341456) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 9372026966613175435342) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 76973061865484) (lf 2105567) (lf 2105567)) (node (lf 3227943) (lf 137452242026566) (lf 3227943) (lf 3227943))) (node (node (lf 128104984289447) (lf 7600842270470639566876) (lf 128104984289447) (lf 128104984289447)) (node (lf 128657491853450) (lf 141296773791758) (lf 128657491853450) (lf 128657491853450)) (node (lf 13429734148749316948012) (lf 9076473702282449567758) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p29508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25dc0d1844320962cc429385f7212a0174069873b215f1c6c3e68408a12b1bf43818b3d0dfe2d042fb8bed00c642d2825c6fd0e062cf43808b3f214e171c54b803b12ee00f44e090af215a42cc1c28387209642545628061216b422c50550958dfa1c0c59e8701167e171c54b86ff06f60dc412490950376193a825c6ff0dfa2d043808b3f166e18a43818b3d06f60dc45f68bf50bf2193c8258ac4a1671bf43818b3d08861c0459f84e30346161c1be837100ba034c39e873f0e3a1c7c3aa87af0ffe04cc0c190a982d6282a0c1c0ff0dfe1bf45a086f30afe0df41b4852b062a15dc1af8183032e295a853d0b12152429a858c6fd0e022cfc2c6837d06ee0b7c857909aa14f1bf43808b3f166e136c37f8b410c521c0c59e90a70bee2cc42fc8ac50de60dec1b8868f10921c7439e90b1176a42645de89770b5209cc3278645214a168c12481bb0bc142c637e8701167e2cdc26d86ff168218a4379868f109a1c7c3c588490e3a1cf43818b3d214e17dc59885f9158a0dec1b890ad214a09241c383e7035e333c0fa864f03762a5a852c05d010625dc0d290a4a15f0b7416f8a97007a2702856c27104e62a5c01d8976a15716341be8377027942a637e8703167a1bfc5a08385166217dc853cbb707ce3322852c44301a5428e18786cca0cf419c50550a1908e427e42f885ca13b42644bb801b213704f44e050998b220df41bd808301d111fe23f8801108d424e8498b20a12f024c12f50958dfe1bf45a08701167e2cdc3148c68a12706ec15850918e461d6a847cc3d0d0a30ba599cb330aa2295a846c853100d31fe5f6823118fd31a65fa86fd211631a4505508b8b0e0df41b8816e98d331a40ab8c38a11316c47f2c6191fc91f86232870f80061f8440f870ea02f3efc3ef4705800600a4382872590a61c923c2c785202e0eaa843c2a10371421619f819893ef4214185830713ed42164f88313142d420e37c84d50a8615da840c3690afe066283fc5770dc221a43fc507d835205aa83dc09b0132268283cc275048941de276848ea0eb111c2ab8afd0b2a0fac276839e8c231c0c2298610a0e71c0c3084afd8a5a14bc1cf49a7934e025c4dc4a6b8f560d7a523ca6b013602645234a6b94d6025c57e5071841e0864837c5b903c94186830835e8cff06ec10c467b8cf6168c33f506d8c3e0a6a835c723100941a638e8848a0cf02140b650658aee11f43fd880190be1f9a390c721100215da831c3130f3f149c2fe823908161e7c3e8c8030fa141863d4886990d621a23a6c8550e99417e2798696a0bb1f7c3aec83d0eb9416e2d5839ca0b30bfc31182c1052d415e17f82c120ab188c14e50538bba1a62828c27d063e06ec827cbd717aa0dfa826c27d063e412e0dd823e9913321c644837e8ecb059415287650f47212c3d150498c36169a823c5b90b4d04de0d581368327069c0c95045984a309c1bf50438a761b6a820c75f103e1e5a09dc1ab027540fe19e8300a07b069c19f8192893320f439b4495893212542bb46e58dea1b9281dc6f70a560d7c0b287ab2073217c3b150378df6181c1af882710521eba81ac85f104540ce41e8856a0630f441db502f8c3e169a3f6c86b0fd91f4e43587d2a05b1e4440cc853103140ae7f881cea05320242cc4d7b81de35ea3c0c7810e9f207c3a750278b0e15fc1be83690a2a03b40cb500d8b0e15fc0778514953f13fc8064a9d86f60dc400b801504912a663818701153e2a642e28a9c8f7b1fdc3de47198f0a119438c87e4a04b014c128822ca0473f9c3bd50218e161d7280fc0571fdd2e26381870117111e6e38c879aa03b1c4c3cc501b8e321e1280cc785075a405e38c87bea0170e0c805501587023f1a809c3810e061c042ef85e10782079c1d481cf0f7a1fdc3c150118e1e000a807c011001540361c1900c971317242e58b88a01b126c805c3ad08ca40263dc88550fb91c4637f86fd0be61c4431186b28f2b1c14001470d8f2a06d438687728ef31c643bc4fcd8be6401a388c7110be63f34803c6230b4d3f362f9851319861bfc37e859f0d6a335c17a85b3070617bc63380551f6e3f32388c5130e22330a7f9c01508260e7a388c5f30dfe1bf42d186b505ea166c38087110c8e3f9414f8ff2a00b0dec1b88059002a104c120808e88c70e0c2314ff398ce321466b80550bde3f3411981b9101b3f9c3c84711870613e46718fff08c61f84388880d1fe5400e0268fce9fa3000c7e881b88e8b214c3a25001809a055c0a84fff88f630da7fec7f70fc53fe67fc85989ff716642318ff9901a3fde40f87e09feb0f442ef4ff38b3217bc66b4ff18b321df442a88089fdf00540054fed82ae03f27f5c7090efa07427f4c80d0b313f9e429876e8e5f214c397470b907a1c2a58ec65916393f9638086ff055a191a7f1c7930e121df40e74fe18e16000a7efc05701aa02ea7eec0ef05393f6e0e98fc59f8a1df27ecc5eb0e2b166440787138e2a1c4c0014fd781d6002a7eac1b71fa7000c7e8c76f10a61c127e7c15700d93f361158fcb846632127e4c3ad1f8f1ee47e2c7090e0f1c1c0014fc390123f0642a87b89f6b16647da822c9f7f20f43ca4fbd8e1a202e40585989f7719dc16384c49f7312e423b4fb78b323ed63ca883d10153ece3c98fb190aa1df27d7c5bd0cf1117e1c1845e9f5b10fc13885c90c0d) (ReplayFast.packedGroup 6 0xdf41bd8091011e015c0734765967e004c02e81af0e021bf45bc86ff16f616442c6837d06f60ddc5db897f01ce015c5e08a1f011e14ac18a81bb164a0b643b280f116411d960d0876497830df42c3837102d52ede59f80130b0e0df41b880c1176e06ec0b58090976f1bf42c6837d06ee2c945908a738dfa161c1be837114e603c40b58a1e94e71c0437e8b7909c60b6437f8b7b061e1c0c5bb844304e6069459f805d035e1bcc2bf837d06d20a943d0871b0e761d4c3d580cf02620d7c04980ff02fe066c5394b3f86f60dc412286fd0e022de43818b77167e17145b285c715522f044bf86ff16f6161c1be837115ae17e45f68061176d2f062c8837d06f600ec0744b3f8dfa161c1be8371167e424c5dbc16f143d2cfe84a86fd0e021bfc5bd87030b2216341be837b06ee2aa42f38b3f07ce03a409e897f138a006c5db87110d822f0259fd0950e061c0437e8b7915520b742f381af0dfa0df42c68377213225fc84e8019167d427638186fd16ee110c13886f303ea1e2438e909b904a181a84cc7030dfa2ddc138870116f21bcc2c8837d06f603a400c803903ea27143c584e30e3e213434750938dfa424c59290950dfe2dec3818b770b220df41bd81bb037a082c56b80e90bd225fa84bc5ad0e061c042dc81fd0bc1424e38086fd16f21bfc5bd862b2126422466c50938dfa1bfc5bd870316ee0dec1b89092a12b0dc41bd86fd0e062ddc37f8b7b1992424e2fc824515ad2e7e4038598967f006c5904b3d8e021bf45bc86ff16f60ddc1b886270c560ac45924b318ec6217c3a94b2f8e3e209a590c13d13892b161bb83710c4e0ac254ec00d04912a5e1bd8371048117a60aa822f0bf201840488bec8bcf17a42cd85e694171a3c4bbc3cb0f8f2134327c8290f8d1926327859f0c91208e006800a8f5f0dec1bb83558422085c042c00f001501e638187010dfe1bf43798b41167a2cfc1aa8b2f087e137c2e28085158a09b42fc8609104a1c743e283cb0f5e017437e807913820d54597859106fa0dec00c801d01d225da3d7c6fd0e062cf41aa8b2f087e1c0459f85c50dfe2d040428ac50bf21bcc136860910461c6c3ce8b9f19b218ac590831306ee0dc411c840b835e0ac2042c6fd173e1c0c59e8701167e0d5459785c50dfe2d041bb8371153a18ac5908085166217dc66482b103071c0c38081c1037617a2042c6fd0e022cfc03c89c105be068c1aa8b2f09be1c0c59e843f08162a5c0428083141625dc13990a50e7a1cfc38e871f0eaa1ebc3ff818302652a5e20586fd0e022cfc37f8b41153a18ac590807913820b7c3818b3d06aa2cbc2e284df087e0dec1b88249035e06ec1e58a970f9609c40fa8c698e461e3a54ec6fd0e022cfc03c89c105be2e7c3818b3d06aa2cbc2e284df087e1bfc5a086f319b21a3c2fb884d16621c7c3e383cb08171bf403c89c106aa2cbc00c801d213225da03cc6fd0e062cf437f8b41173e425466c85f71662424c205858d0b0e0df41bb848f02722a74076800b00f231a284ad093173e0d5437e8701167e1bfc5a0837b06ee0dc43158b2105622a742d98b33073601e41225093973e1bf43818b3d0e022cfc1aa8b2f0b8a1bfc5a0858d06fa0ddc1b88ac50bf2332466c862b16420ac409e90678b56004410581c6973f1bf43818b3d0e022cfc1aa8b2f0b8a10fc37f8b410de6161c1be83710c4e2e7c562826d0bf20c4c30488230e362174366852b21512e7e5cf85a90e021bfc38183550bbe168c32385e920970dec1b88bbd83760902599c58d06fa0ddc5994b9f8dfa1c0c59e86ff16821c0459f8355165e171466485f71662104c37e8703167a1c0459f8355165e171437f8b41199217e45628b3786f60dc4122440b8dfa1c0c59e8701167e0d5459785c50dfe2d0459b8629173e005454e8c69158a102c2fc8cc8973f0e7482d85af199d2cce00580eb0271102e38187010dfe16a432285a30bbd0d562c88bbd0032163459983e90b861bf43818b3d20962cc421d86ff168217dc2938701167e1bcc1bb8371212a017420587cd0f9e1c6c38f882310c618241aa826d04e21b345628a970c4e18ac8494b338dfa1c0c59e86ff1682412c59885f7173e10ec2938bbd00321c0459f86f306f60ddc1b483d11992171c54b82170b7e079484a805d0816419c3e6871b0e761fec2bb8b3312ee09cc84b80ce96671bf42c8837d06f6039c05880ad1665425637e904b16622ef400c859106fa0dec074909512ed412e1c286fd0e062cf48258a97177a006437f8b410b1a0df41bb909b0bf24274562509b8dfe1bf45a08701167e2cdc3148703167a412c54b85c7199233642d4909aa0972ef400c86fd0b1a161c1be837706e2412c1c28b37186604f44e080f32151426e38086ff0c321912833cbbd00321bf43808b3f0b1a0df41bb84e32135412e37e8703167a1bfc5a085f9158a42c45de80190e022cfc379858d0b0e0df41bb8371070a2cdc31484db0a46412c2e1868f108e1c6c3f38481027a27040799066a0971bfc37e8b41070a2cdc3808b3f0c520e1c3818b3d177a00642fc8ac506f60ddc10c81bb0c9e338a5dec6fd0e022cfc3818b3d0dfe2d041bd8377214e170c2e38a9720962edc10c85f90bee16cc5628b3103760e14590864f0c562ef2825c6fd0e062cf43808b3f214e171c54b86ff168242b401e803b1382)) (q (ReplayFast.packedGroup 6 0x24c6178be702ae0612066ca1f0e061bf4137826b1566413457540c98e061bf401c803d130609bc55940c58f561dac3a986ff0dfa1c0c5cb83150342287c3808b950de616441be837b05b22cc44e580cd0ad2135426f8b8b16de301408d811d150a01e4199835f031a024c072898301921c0c37e858d06ee0d4413780c51566063401e8a85023604ea064c6fd0e061c045ca80cd09be2dbc26a8b8b0ad21d4c59889cb05b21eac3b586ff172e0c540d08a1f0de62f3408d811d150a01e4199835f031a09bc0648ab3007a2e92066c6fd0e061c045ca87531662272c16c86ff172e18ac14f88470e76068450f86f30b1a0df41bb868b0d1e04f409c80190066045c00581870c92260c3e18bf5019a034a3e1ca1f04cf10f45bf86c4819b006450f87030dfa0dec1b8836904de09ac1338ab315d62c6c01e8b6f047e110454b80cd01260962324c03700722a9a0c3c37d06ee1bf43818701172a1d4c59889cb0b1a192409c82d90dfe2e5c31586f3108e1a2c3d5876b062a068450f859106f6055c0638b8b023604745428079066606141af8093018a1f0a063c7fb0ed61bfc37e8703172e14ac0d08a1f0e022e54379859106fa0dec32b807902322a142a78577030e024c06387c381ca260a08bc6fd0e021c0c08b8b948c931bf43808703172a0b6437f8b970c561bcc423868b0d1e1d4c59889cb053e16341be8377199204f461c80330c91045e08b81151716195c03c4033806600c455346498dfe1c04324837d06ee163409e80190ca21fec3e186fd0e062e5c29581a1172a1bcc2bf85af091230b466c838516de2a9c01b8983088215dc1e384970742130c5c54cd98dfa1c0c0e0839b00c600e44c14cc9943e2f2a598c2d90342138c0788130943f1bfc37e8703172e1c045ca805d1992272c0d184e305be287c5938cd917822cc266cc7030dfa33244e58fef150a040c5c580ff143e2c9c00a8cd90b1a161c2bf837d06e2428c26380ef0016015c84a80f1184205cc5ff4a1f8dfa1c0c00a8cc913963364851891301d603bc1459093143e01e2847d08f1871428e38086fd0b7a0b1430f86788f1720a43c54a1f8dfa1c043818b950b1a15fc62884c7143d426638086ff0912185c322475590961d527f7d0991fde42762bf837d06d203ac0cb4b31945e14ac0788b3f166204c23d6c7ad06bd42661be80572101336600a8cd900b23f5a66cc6fd0e0633244e58c4f00b2005400586ff172e1c045ca858706fa0dc48498b270c56336461c80f1212b05ac5174cd99992313c37e87031396016400a800b21261c0437f8cd90b5e191a66cc7030dfa16342bf837706d2184c30b82cf098e3362849c7030dfa15fc1be8369051601e40cb81011509422e2d585dea06f1c0c37e837b06d2024c12c8251163540d60d1813501a63f0e3aa884b0e7933665c5810500f1332660280eb1992244a3d2c86b0f4933262c6837d06ee003409e4c0586fa0ddc2c6813896ff1c0c37e85910b0e0df41bd837107e6016c1f78b8f01ca05b48408b7f130628bc5428099028630125bcc84f16ef200c3ac460984d218225bac05b001529ce2e48a7296cb047409d4b3f862a059256bc62b21452a9e38186fd154e171456b4aa78e061bf45538b6e8cff0dec1bb867e874b171c1d24b3d8eaa212c3fe471f8e3e1cfa3fac7230fe92c9643587689073215441c4a9783f62aa23dcca9704731c0c37f86fd04721ee45cb4b0581d2260a56bc5cb15652aa62d881c8954f171c5534a73803e2ed250fc6571715271638086ff0dfa2e6432b8b8c8f7317ec57742398e061bf411c47098e061c042f386fd172a272c5598b6f0b9600845da42398bee17f457541c183821bf43818b770dfe2dec11c85f9152e2b5a11cc1c10e1208e43dc8b3d19b216a44bfc3e70735244e02c800a90131c0c38085b9040617823dcc6c50e1207042c3837d06e22a5c849479d805a00bc2f347658e461d0a384c0150d8b0dec0e086fd0dfe2dec3818b7706e2092456b85e98bf231fa1d2c01b176908e60e08a9703821bf43808b790dfe2dec3818b7706f60ddc56b85f9199217142e38b651552086401d803512fe17a450f908b00b2022a0e0c6fd0e022de437f8b7b0e062ddc59f801304722aa42e381c115ae071c2fc85ad1991070684481c086270e94127cfc30b3107060e087010dfa2de43818b7704722aa42e38ccc83831bf43808b790dfe2dec671862916ea0c4c0e0870316ee08e448985e10b4216dc66b85f50d821b142cc88090e121ee437e8369212e0dec12d8b050e061c0411c85e707822de45bb8aa90b8e09c416e8b3f0b1a161c1be8377091e0f9c09e89c503461d9464a824f086e40da3b2c6fd122601641ff8513075232e2189c7010dfa2de43818b7704722aa42e38b3f00261bfc5bd8b25039218ac2d885ad199d08e659f805d035e1bf43808b790dfe2dec3818b770de61d945b284df087e171411c8ad703762c94315830f05b21a3c423871b0f420a8a11cc26d0bf20c4c11c8609206a1e723b2cb3f00ba06bc37e86ff16f61c0c5bb8765003200ec4bf81a504e6110c069873b0e361e745398b2503762b5c2fc8313047129ce37e8765007a271401d897f0e022de437f8b7b0c5629ca3b2cb3f00261bf43808b790dfe2dec2c3837d06e21d943158b250376424e0b58b20976f03bc0054b218b22) (ReplayFast.packedGroup 6 0x3142063c37106d2031c16cc7110601099e2d785a682c7058c5168a19029627aa0b1c16314d2050c5ac423997ce317c0ab8c2e818f0b6413386ff0dfa186406385f30d69061e01780e8818f0dc41bd9089047e161c1be816d0dfa15fc28a900d00160cc40e080c70472061c4fc4331872a426216cc37100661bfc37e837b05b2422411f833109aa2d8c2f48acc89ab0dc41bd9089047e161c1be816d00661bfc37e84d5172217a457244d586e20dec11f86ff0dfa0ddc1b48149146227e43518bfb04623222198c37106f608fc37f86fd17a231bc62a823115de2b943518acc85b31bfc37e86150d6d0a8e391876c84cf016c2c3837106fa05b42c8837b06d2039459b811707e60fbc12f8cd70b0e0dc41be816d00661bfc37e8267146217e44fc426786fa42042c8837b01ca00cc37f86fd04ce17e44c28b1f1702018404d8bc684cf1bf45218ae50286319a08bc1c10472045a0c3cc6317da055c619418587a6010a0c1c0330e021bf45b085c71541058e0a48141150504ee17d822a822f1bf41bd837117da091408b894900ce25b208bc06300ca27e2019c7030dfa161c1be8371143e00cc0b78a2e81970f4c02040c984722fb2019c03301fe287c38186ff0dfa15fc1be8369032e2a140648b8f028615245e881851396040403c80cb01e22c9c08b8c6f0be60a2435c41178dfe1bf43818b970d460a245ae40cb8dfa1c043818b9505be138c37f8b97062a14ac0d08a1f0de616441be837b02c61d8c38d87530ff604d42bb801901962c12064c03301fe1bf4381858d06fa0ddc09d80c90dfa1c0c1b4857f006603fc1be8197150a1bfc2c68587020604045c58079022e060c5c284670a2a131c2f9866d0d69045e37e87030192045c5c2818381e63082064c6fd0e060da42bf803301fe0df40cb8a8506e205045ae8183170a06144e580f301921a6c1804185806603fc60241838dfa1c0c1b4857f006603fc1be8197150a05045ae858d06ee045c09dc1391395045e37e870306d215fc01980ff06fa065c54286ff172e1c045ca86f30b1a161c27182df020604045c5807908ce131c28a86510d36045c3158289164d045e18a852b0d92428434540c98dfe1bf43818b97062a14ac3808b950de618a426d86c910c21c743f48480818f0dc41bd823f038208e463f40c586e20da42f983008067031450f87030dfa0dec1bb837106d209245758033018e08cc82740c780661bf43818a1f06e20dec0628249019100ce37e8703018a00cc38d885d0dfe2e5c18a852b0e022e543798ad70d9a2b1459340c5818e031400780330e361f9c37f86fd0e062e5c2958a1f0e022e541bd8371022e0e142d98b850c52136c24080f3139600f412281c6822f070450f837b06e204ec08b8bec8277287c38186fd06f60dc4033813a822f091411c40c7818a003c06380cd8b660e72063c1af00661c6c3d086ff0dfa1c0c5cb83150e022e540638117019a2c9c31582d9054504ee1228aea822f287c38186fd0e022e5455385e717ce055c62f40cd818a1bf438181bb03f6082c57580cd211216342c3848f01de016c3d740cd8dfa1c0c50f859106fa0dec072898300c22f6c81b8bc6818f031437e87030e022e540638627019a082c38086fd0b1a161c60e848f211e12ec163867a819b1c0c3808aa70bce30ba063c6fd0e061bfc5cb80330e361c045ca83150f4206bc0638b27019a060c0dd8aa7185d033637f86fd0e062e5c18a80330e36217429586f30d9a06843b18b3f019308d457540c78c560b6415240c58e061bf4019871b018e2e143b180cd018a1bf4381837d06ee163409e89cb01e22c9c2c8837b143e03a44c18b6f0e1203240dd806115d5033637e87030b220dec1be8a1f01d2260c37f8b970a56068459f80630d8a0e145b786fd0e0616441bd837d143e03a44c1858d06ee04f45d4801d1395031e37e87030fce1bfc5cb852b0e022e5431484db09021c0c37e858d06fa0ddc07980c681931bf4381859106f60df450f80e9130616341bb8ba5003a031e09e89ca818b1bf4381859106f60df450f80e9130600cc38d87cd0dfe2e5c29583850382018c21e840680671bfc37e8703172e0c540d08a1f0e022e542c8837d06f61d4c42380c5164e00cc4e584e305be04cc098801901e603a45c28983003600745598b6f018e06bc0dd8aeb00c209ac1c281c1087a1e7a063c6f306f60ddc1b882b10432189c2e1868e806716341be83770272211c50f86fd0e021c0c5ca86f30b220df41bd80c917161354019898301d2192401b80391566179c16e8be7185e1a340ab80c680671bf43808703172a03245c580c5164e033401982dd022e2aca019c6fd0e06031459380c917161eac0d086ff0dfa1c0c5cb83150de6211c3808b9509aa03341af87fb0b1a0df41bb8371027a04ec00780330562189c347413b96661bf43808703172a135437f8b970a56068450f86f302762a142a782670aed04ee38186fd0afe0df408c807906560cc45ae8b1b0166421208bc37d06ee163409e80190dfa1c043818b9509aa1fec39d86ff172e14ac0d086f3007a2dbc220857701a2153c04990811509032637e87030f561bfc5cb831503421c045ca86f302360474542807905aa0ccc1af86fd0e060314593876b0342287c3808b950b2216341be837b06ee04f406480cd130600dc07286490bce))) (q (q (ReplayFast.packedGroup 6 0xd40738985092b425c24a461397962ea40618bfe887f1bfc37e837d0afe0da421f8199150d174e2098059011110fe37f86fd178201742c8837b06fa00d407389850e022e64019858d06ee04f44e6801503022dcc1f485ab087e006c55b85d302fe2ffc61580970132404c6139097200910fe01a8bba8303138c2218273034a171400e80d307961d0c0b0c7b50f9500d637f86fd0e022e64019837d0b0e0dc400c843f0b8a171c5b98ab7094200f401d8035139a26140d182df09c6110c30980d3206a1d043a1873f10061ed441487b1100a1d5c099816102d605fe06386ff0dfa0ddc1b88a3101e603c45c38b29070a0ac40dd809082c31bfc37e857f06d20df407f819b150e1bcc2c38371178e05bc0bf818114620d7c0b085768c271bf437f80330e022e6421f85c516e6171c55b803b130a184c0fd84948c27017401986fd0dfe1c045cc843f0b8a2dcc2e38ab7007a27342e1837b06ee084424b80c70dfe1bf43808b992146423a24bc0c70dfe1bf41be858706ee0dc40b782b1146203c4594443f887e0f9c21f84a100661bfc37e86f306fa16441bd84970c0e110c21d898516f6104c0724497887e031c66784a100321bfc37e870117320ddc1b88827105a20a43da878f092e273401e8ab705ba07d40d78609985e0ac41508b28892f1d5c4268b9d194e1bfc37e870117321bcc2c6857f05be138c34681330ca2128c07f8496894300cc37f86fd04e209cc55b803b130910fe00c86ff0dfa1c045cc80330de62dcc21f84df094227341e587c9100620ac3038fad04e62adc01b8984892b16442bf837b06d21252250c4a101fe1bfc37e870117322dcc26f8033087e00640d182df02661d6c3da87cb0795128637f86fd16e600641be857f06d2066c5438c05139a18242508c4a8c131bf437f8c05139a2dcc00c87030e02179c10586130dfe1bf43808b9905be031c01986f306ee0dc41588b290c121e7a309c6fd0dfe30144e6857f06d20df40cd8a8716e600642508c468c131bfc37e857f06d20df40cd8a8705423074250c6ff0dfa1c045cc84df0066171421f86f30b1a15fc16f8103171a132c32889770d19125621882610dfe1bf45c08b1f0136305a198c8030e81033e1398443019d031e063833107ce125224bc4cb1719125624a85af018e0cc440485c30c4e1bfc37e8701173200cc379837b06d22dcc21f84df092e12844e6804105be0354347826110922c7c42582692135128602c8b32892f0dc406383310e061c042f3820b0dfe1bf41be858706f605bc5188497139a00dc4c2823f0dfe1bf4577806117da08cc5eb449786621c0437f86fd16e600643138b9900661bcc16f879e892b0044198c6ff0dfa1c045cc837d06ee163409e89cd09c60b7c31380c70b861bcc347884f10061d640d1833101fe04cc24a884710be1f342c8858706f60dc424b838516f612840b780e914622614598801b00c62ca455b904d01911286019843b0dfe1bf41be858706e201740b58a310a52101a24bc6ff0dfa1bcc31380c70b860df41bb858d027a27343808b99066203fc336858706e21d8c5c34331818e0cc41e884948663125437f86fd0e022e64313837d06ee163409e89cd05be031c2e186f309c61a3c424884b104a16bc01987030afe0da436284c51fca1864322838516f610ec24b833116820b3c2dc85e103aa2c7c3dc8608892f1c0437e85b50ced12563808377018e16bc381837b0bce177c2dc8fe5041d031e1be858706e205ac0634359874a2ada16ac2391461031e37e86ff0ece2ca451881a10c4e1c045cc80330de60df42c683770d8a031c5b9843f0b8a137c6178cbb092a00643cf83cb069e0d6416a82dd05be1f043e487c516822adc4e6886b1006212c01b81390ed2213c39e898501fe047408c868701a62e345438157092e062224ac0330dfe1bf43808b990b8a0df42c8858d06f60ddc09e8bb5139a008400e8ab7130a086433f80e9037a104c59040c78dfa1bfc3b38b291462189c3808b9900661bcc1be858d06ee125409e89cd018e0b7c271805d002a104c5bd8b21087614a433f8ab70b8e1a3c423885f0f9a101a24ac6ff0dfa1c045cc849505ba0b7c55b803d139912561e980190d8a189c37f86fd0e022e6401986f30b1a15fc30989cd09c612542e38ab70076261413984430d121a2c32884c3171a12845bd8385170e03cc61687a1185512860d0852900c6034c3a1873f0f6a20a440287570aee128409946898066110c13986ff0dfa1c045cc84e303422124427884b10061cf43ac80d3026a018c0798b7b070a2e1a24ac6ff0dfa1c045cc8613139a138c1e980190d8a068431380330de616342bf8c2f19761a3c0798849109e2e1c4258803070a1ff43ac8b7b026610ec29480ff092a13145c6461387a6006436281a10b5e189c37f86fd0e022e6401986f3007200f44c28ab704e6110c2e38cbb194e1e8466986890c262124322884b070a1cf45bd806301a51e8637f86fd0b1a15fc328849b09862e323cfc43f0b8a137c50547678b5e1c0437f829f0c32191a3b1c0f302d628c239dc6130b521c8e2da85a68e3b174c2d3471b94e62dca384c4b9024d032606481c08d9b00441e9839a8d8b16bc84c43318dfe1bf44e28331171919b60d182df09c604c45bc868e8c93200c3b345e98e061c042db85e089ab0f4c0224331820a) (ReplayFast.packedGroup 6 0x3bc3d5847709221ee23d5c41b0e061c0437f83eb0f56335c3dc865316be2d1c2fb8b5a8f8303ac07784c48f3b05b42d087030e020df42c8837b08020ff480680bb001601f43ce80e88f730e047e447ab806600d40e085f719ad1e867fc84648f3f3fc40e8478f801e3f5a3c2caab155a171455146878e021bf45538ab48caf0df42c6837703d607b46428bbb001e04e402240798e021bf434380790caa194c57840798dfa1c0434380790cae2c5a3b6d01903a51da62e28ab08ecf20442cc476382da16442c6900f07d11d6e35286a300691d662cd8015073505b637f85a10dfa168c0b686b30a26016435a82f50092335c3a18cc30bde08ac1c18fb682db1d6c3ac837106fa01640498369060242043b183f30b0e0dc41be816d18ce1cfc3a189f11476050c564476386e20df4049837b0b2203941b483010b0e0dc41be816d0e7e2fc43a18ac713e2018c4b4475b80b6305a3acc37100b20dec122474397e208d466b474195921a84571473f98ce0bec676473792e225f405089568e37291c4bd470b82e60294001870b0e6d1bce0d080f305b604d20b0c135079205843ad46d7803a09ac03090348c6f18dc31f85a68d8b09fc07246898ab21bc2343caf3163a2c4a33fc00d02d119b6226852f0b29181e37d86068c27115407246098c8614dc36b45e98dfe0bb431d869482df06a40b7451b84fe0912281c61f094303bc23b4497862a1b2a24ac0110b5625fa21fc11d05ca031a1d2c4e70aba111c2ca4189834215240a181070312140c3fa876c86b30694031852902c90b560d0831100c2059211cc003204205320c0c2df09c615dc59e8130822f01641fd40c789d604e201ac035018e016c08b40c7818e1bfc37e870117320df42c8858d0b0e0dec1bb83710022005400b816f01d20ac409e8a31130a2ca44e680f118722ea4316801d170e0e345b94117822e002a0b5c78503a1045e0c08117018e1bfc37e870117320df42c6837702d630e41f3813d139a0b545c3862d16520a2c075909d168230740808a868303045c37f86fd06fa16341bb816b07ce04f44e682d5170e03cc5e08a3082d7045c2d580c70b1a161c11c839c822f00d404986ff0dfa1c045cc803306fa16442c6858706e205ac0c08b8709b6045c2e285c716e62adc1f4803b007a00642508985139a069422180d105be1cfc41487570ec604d208bcc2f0dfa1bfc0c08b87018e333c08b847b087e32ec00b8bb68303045c0c082d5087e005c00542d5818e16342c3823981de123a0c0c11702d600d404980c70dfe1bf43808b99006616442c685870b8a171c5b98ab707d20e141c6803b003212845bd800b130a10ec0d280d10e861ed4402848f08d211ac5c68b910a36420a08bc16b006a024c37f86fd0e022e64019837d0b2216342c3837100ae05b451881a1030217142e38b73156e0fa401d8019094200f44c289cd08860b7c27180d10e7e20a43ab813501e603c424b8b8716520e140dd811683031bfc37e8587006a015c1b8837d047105ae01a86ff0dfa1c045cc803306fa161c1b8816b16e617140c0901f047305b416a4181830200cc37f86fd0e022e640b58b730b8a031c2c6858701de10fc24780cc8303004400b823882d71bf437f8701173200cc1d285c7156e0f4c11c8017018e0df42c6858706e2060400480ef1666123c1ac816b139a2e1c0798a3083030f4c1bb837b0dfa1bfc3808b9900660e942e38ab7006a0df42c8858d0b0e0dc480f80e902da28c409e8359139a03cc0788b8703022ca21d2c3d30472005c37f86fd06f60ddc1d28ab7042e16fc5da80350dfe1bf41be858d06ee30bc09e89cd025e312c07582c30016049405981e4874b08e42d98017006a031c37f86fd0e022e64019837d0b22161c1bd81e7038e42ac4e683a5130a03a4041901f073e03bc83b42398dfe1bf43808b9900660dec1bb8219156e171c21f40c987a2422a01ac03504720f4411c80c9006a1bfc37e8701173200cc1bd8377087e171c55b83d3043108e606486ff0dfa1c045cc803316e6171411c843f818e333c63d86ff0dfa0ddc1b8860884731c0401a87030b6e422a0c0c3850cfe045a0bfc2dd03e9032601a80c70dfe1bf41be85910b1a161c1bd80c9130a039c072800f07a616cc066839b091e01cc5db40c9806a03241e986ff0dfa0dc42c3837d0192003c0bf816f146200cc060870117322dcc02185c5041608e20bfc0190066110c13981a5006a0e8437f86fd0e022e6402e80d30e861ed43e5817f16e6171426f83c882ff0f4c01a40c9806a1bfc37e837d0b1a0ddc09e89cd01920174009818116e605fc5d4801b156e0f441acc0c70dfe1bf43808b9906f60ddc84790a3042d05fe37f86fd00ba06045b9837d06ee163409e89cd018200d43808b9900662f041e8817f06b1060637e86ff06fa0ddc2c6813d139a1c045cc81810065032637e86ff06fa0ddc2c6813d139a06bc01a80330b0e0dc40b78613146203cc0788b87165216cc064806100c62bbc5bd81bb070a2adc2f4871a81931bfc37e8701173200cc1bb8369174a060400d8b73156e0e1482880c8806b1bfc37e837d0b2216341bd8377006a039c4c2843f027a273430984970cda12541f4466d887e1bf437f859106f60df401a80e7130a1c045cc803316e617143368c11176a030c5f3466d8dfa1bfc2c8837b06fa)) (q (ReplayFast.packedGroup 6 0x66a0cbc1a7032d183e381860e8c1b1c0c306460b8e06182a3b1c6fb1f5904f60d5813c827306ac09c46db8dfe1b6a34cc7010d311bc637e86f08d2f1c0434b46958e021a52349c7010d2506560d381948333069c0cc46ef8dfa1bba376c6fd0dd91bae37e86ea8dd31bf437446d98dfe1b6236ac6ff0da91b4e37f86d2887f06ac21f473990961e22385c35f0aee41ac3d946878b32204440346558f520d7a2c8c35f0f6a1eca131c05701aa022a12ec25d06ca098a0b5c38102d511767e0877082db01e438086fd0b1a15fc0b643a98702093a1aac5ed19ad0b667e383a8830f1fdc39c418389460eb20b6c61f1f7619e203cc18700f205b42d1837b06ee03bc0c185b903b2002c14c81bd002208620c1c07901de061c0b6837b06ee060c2db83548307060c049816d0b4216442bf843108ba10043d582d90fea0acc3b6445d830621742bf8591012610c437f836906f6098458686fd161e0dc43d5830115ea11743508abb0fc6337a22ec07901de168c1b883690f560c0414d904b030d0df6028870a830f1eac0c3807901de1d8c1bd83690306024c12f85b90f82061c2dc8ccd030e01e407787630b7e15fc2c88183012610c42de837d06e20da4343878501421cfc67390810602195454c85c914b1061e0c3845d0b6e333222ec18310ba15fc2c88093086201e4077837b06d209642d186ff0dfa0dc43d587c3060216d414e82b30eda2c3c5868af508ba1a8467a476d8306217464a81d30efa21543c98ced06e20da4180837d0126420439f885d06f60da404982590dfe1bf457c8afb148a1a7404e822c88bb1bfc37e8b0f161a2bd422e86a1193a1db465c418786f60da40c1809304b201e40b685a301de20fc42e81870766002c1c68472907f170c1bd83690306024c12c885d0f851d8e2df85b90ec5209e342865c8f0b1c0c3c288270b96171c5b348278e061c045be85c916d11f0e03c80ef0ec61f060c38ccc8f571f0c03c479d8dfe1bf43e04769903e20fa33ac81f10b1117638086fd161e194c5854079830611742df885d0cea1244049836906f609842dd8ce7192a330c03c838300a60acc7ed46758306024c22e85bf0b7616dc2c6857f0cea1eac3b48849098d1da60c185bf10ba024c1b4837b04c216dc3b4879c8f570df484047698306024c2df836906f6098442e870116261c0c58885b707622bfc2e28ccc8ceb060c22e85bf10ba05b42d185a10dfe1bf42c3857f0cea0ed420082d90f5519d60c180930b7e0da41bd82610b6e19d4666445d88ba16f43d787688feb1bf42d185a10dfe1ad4806829c8ed315fc2c385a10b22060c049843102da100437e85a30dfe1da43d5c6b50a291da60c1845d0afe024c2c685bd09860dec1b4825f0b72168c2cd87010dfe1da40ec87f50f551da60b685a10afe16440c1809308620ff42dc8ccd0ed20e24005829103b91ebe3d78ce68f1f026c050895a830f1c040c347858e061c043c2445d830616342bf845d0b6a21744138491098a32542d0857f0b22060c049843102da100427c8861194e32941c18719039e07b40f58bb10f1e31d2430c16d0702330c6668719039e07b40f58bbb0f1e3212413c18308ba2174049836906f609842bf8591086216d438086fd06fa19ec163819b0f3a209c65742d986e20da416c479d81261c0c380837d0b220dec5838b111626292404c8ccd12ea19d42e280e700762bfa22ec45d19cd061e0c3879d15261714545445d8b1a15fc261818301260dec1b4825910ba1ebc22e47e38e061bfc58485f91619117603c82b30afe16440c18093086205b42d185a10b361c0437f88f9162a2c4c64a8cc303a61e0c3fb84010fc613e422e84790c521914671485d84a23252424c16d06f60ddc108878f042d1da6380876910911ebe657849b19851da638087af17121da242bc381075121263d78b6d0b8e2a92423c1b90edf1664846876e8edb0e043b6482799861274627481190a61dbc0da48099f7a215a0c3c7030e02061a3fac28f213a03ac32388090b1a161c2478701199a32bc6618c3719c61fd423d8685170520262c68587091e0df41bb81390afe130c6598cc7187a3144677847b093a29d459a8101138d1fd624d84a318911ebe38187ae8f5705b400585a306f60ddc14c81dd037a1eaa3f4c0550fc11f9e24e87b883071c440c147c38dfa168c2d086ff0f83144c35947af955e2e245b546878e021bf40198aa70d0e17245b847ab802241c233ac7030e0219d23cec5c70b922c0a0c3cb191522172c580418386e20da4180879d030e33b42de85bf0b86168c380858d0afe319c6578ce70e7e1eac3b1829d058607642658c4f03062a6425186550b8e2d423d5c16d0b42403407784011986106c54f46558e061c042c6857f16b619543298b2d169e0b0c265467596262a3c2e38b108caf128c3dc41878f3a061c2dd8ced06e20da418087ab0e7e0b1c33a8caf18ce313c32b900d01de330c27f849d1699195e64a85c302da1ebc3b1865715311eae2dd85a30e021bf42c6857f0cf61f0414e418786f60da412d879d0b86170460b816d0b420df42c885870afe0dec1b4842d08020ff405d80bf0a2a065c81384b900160ee403e81868f3b1e742dc8ccc8f3b1e742da8ccc8f3b0dec1b4825b182e33b466685b70f3a32bc673841b06e20da418085a318ce1cfc02a8a9f1986) (ReplayFast.packedGroup 6 0xe1c6428ad102db17240da403396f6335c2f78b7307061c0c38086ff00662bb457385f715aa16cc2d78391190a338c5a78ad8806700cc2d58ccc80672dcc0198b7b19ae17bc1c185b30b5e338c40985c306f60ddc3148a8921460842019ccd716f216740b6849100f22dcc2cf86fd0e0219dc67383bf085a305c0298cd70bde0e0c37f83690ca600cc0e0880b07d63efc3598ae504561d6c676436982da0dec1b4849100f22dcc38083bf085a097c60b83bd0782335c2f78383157a21745cf81e10f66079c2ea85cf199905b63ce816d0e06335c3ce8ae10b1a15fc26187af16f62b742fb8ad30b561c0456f870315ba33341c385c5159d2b863ce8b7b02da1bfc2c6857f09861ebc5704b7b99ae2de611985b319092dce3ce8cc2806700cc2fb803496e3016c05f4b6d87021c523cec59d0f3a0dc41b483010b3e0ddc1b88b6c80fb01f40744b6f80b2208a5b6c5b30b5e0ac45664b6b80b2104c1fe43138ca60c4a5b4c00f03f601125b0c00f16c12abe557860096cf1ed45cf4b6383d6073a5b0c1fb038d2d7e80e8b3696bb0a840db4b5b83d606d481181ce96b30acc574c29f05312a2638186ff1512171c5744b5186e20da4180465b8d0a196a3cec6210f3902960b980a4969f18bc423470d8e1a08aa0dfc007037e0a6a5a3d09f0f512c563428ce294a70e0c58a49bd937a040c5294977809625da425c04b10952d060da8feb0ee12cfe81487c10b9d1cb639687be90df2cbc4374b3d83f6078259bc04f04511a1e118868685cf0b9c34b4b35800a0394071828300892cce29c831b02dd2cc600b839a965b09ec3074b2984ba2c9e12f827703c52c861a48198963f00f4177813c963b16bc24583cf002a0e7258dc0bf01722c6613c80e8962f0a2c0e14b15893e269a589c6c9213e29aa588c49f08c12c3e3988fe0939708bc4e54b0d84fa09120a7d0110ebe053a585c197017d2c2618f827506fd2c1e5f18be106fd260e31182a913052c16278813896070a043074afb8b722bea580c49b07552bfe2b08121098d2bee0fe81e095f341843714af5855a0a62579c23500d52bc62cd83ba950716dc1dd409187ce2a0a046c091000a0232577cfd303692bae35d86b5068e1a22571c6bd0d660c7436d4ad785ce1a52566c0ef05352b1e3b98fbf04552b1623a846f000e12444b84abb8b560f441cd4ab78b5e12241cf464f8c9e1ec255acaa308e92ace68a90871a09143e284850f0b292ac635d86db06c21bc2557c819173d2ab62d7839a95573f9c5424aa789122a962398aa3800e0e7a550c62108ed08062dc8201057e078a54fc4490c1d07fe0ff81e0953311ec2304a978c2a16a42d3497b9f7e25ea0c3c1870f312a4e0088042952300441e9839c951f0b7c3854a87879a0eea35cc5b707a20eea35bc6b90b4a1ada542c1e903692a0e008905a94d316dc5344a75883605c405f4a7384a2074a3ebc7d70f6129a61e883bc949311e41cf4a4585e2290e2748694946313e42324a2f901a08a2516c5ab0b4d287e1e084790739286614f82f5052d282e128822893f308cc0dc49f18cba196c37a833510521b8a3b6c3230ed927361e283aa9397079c0e349c783f6070a4e2c6850c65204e4098598934f04bc08689858e9e40424c1c2fd05350abe15781f9155125fe2d9880e92fb14fc194816e92f70bd4115441988320e7a4bbc0c300d525d6119886a92e30e744b6c3c1075525a609780f692930a7c325486b83de06d2430c1e70369217e7f087951f7e3f9c11587fd83720bd43fe48599ffa1dda42ac7350f31214e0f281e30496079c38682289097030c7f0873100d5212631180eb05860a7241fc1e704960782133c61504cd20f63429029106320e432e482f86320912414c72110e1207e2d9839e903716cc00b839e902b0e0c00148139ffa1182407c0170395201e1e084030735201638388039f820eaa3ffc29f03711ff614f829a8ff7181459787b08e330e0c38c416189c2058236bc4410dad06060d181808313147c0c447f9834240ea3fbd07b134d1bce26e86f289ab004426a41858022061224bc6f7092d1fd60d08b3e8fe71c04829468f8df21a3a346c6f90d1905960d081648dc31bd437046e38dea1b8a36fc6f50dbd1a2e37c868a8d8f1bdc36343a787020e9a1d5c3810755034e0d280d2826b068c09a4131834604c2099c1a302651b2637b86c88d971bdc36546058df618123e4c8030fe51e9e40187c880071e9c001474b8f4e1d2a396c7a70e591d863fb87608ea31fdc3a847498fee1d2239ac7f70e691cae3fb872a8faf20a43eb47cf90521f3a3e2c84b0f891fc642f87f08f9b217c3e647ef90d61fba3f1c81f10611d7e40f875e8e8f207c3a347c3907a206a398c83d0e611f0642a88148e4f215439347b590a620ba3d9c8531025166640785988aef20142bb47b18ffe15da3d5c7fd0aed1ea63fd85768e2f1fe42bb435f8f620d7a001c717000511861c1846088cb0e0c232418b833e062a068c1a501a10eb61c083ac831b067c0c6467f835219fa344c6fd0d11182637f86088f131c0482f46c5835a1b12309c1ad0c25174e00a85d2818f06ac06340cd802e03323c2c31920f1033e0d280ce8efb069c842476d8dfe410a074c1ad01d1038e0d680e281c306b407040e7835a039a072c1ad01c905a60d4816882cf06a40b3419b834e)))) (q (q (q (ReplayFast.packedGroup 6 0xbac278813ca033136c314868aa0270bb431e8698a01b09fc074500580a2000a7ffc48b091a0dea7fdc05500053fe61de8447077d3fc61ff844508013fbe00883989fd711248394fe587a60ef27edc5670dd9309e29780cd089a309a5d4c2ad0c32193220cc01508312e0620983fa95c717cc5714aa987ea0fac1fb881e95430cec0e58ba91551165622286210b2a18845508b8108e93f2e241905a9f9308c47f681b91f871d1c3ba4fbd8b6a28b27ddc3831ff53eb62db83d10b56178a68ac25b016d2ce61568aa894f7011c020800f042127260d381ab167229ec08089c89a0b32dc6548cf58bda1662677c04f00a62f12676c1ad034e339e21680b899c70f040204241835a069c0d4804900a6338c02a804f179e09040098ce7011109061b78379048206b40d381a9011a339e1f580b899c701546014709834e06ac076870899bf1b045574cd98eaa1eb266bc5530672062a669c3150d91333e2c785810b7a16fc2654ccd883602e2664c2e503c502c622580b085d30ba417081e2998f13fc2324cc38a6605ba65dc3dd0775091e075812b024a13ac261862505320c5c7ee424384860db41234cb986e60dac1708cb3848a070a266c045007e139c22a837a826709cc221860681a30b7c27181331f860342264c4cd0af61322657c4e70985329e04b833703193296171827703aa085a64ec2df0d152e960778625174a0a7464ad03d067e066425a8c94974b18940778345174a066464ac55b08ed322627f84628eb3104c3ac4c858b4a16840f281e305320a7419e827705d20aac1aa4c7f89da13941de423d8d0219e42568698847708ec11e835498f70d1c2af86730de11826191860898eb016c21683fc984b0ebc6128b310a6a0332637d09f0f0d319e02d80ba98c716f48244c5f89d21a4a62ac725004d0b2616481e498a312742304c4f88aa039a625c4490c1531260f1834305c200ca623c5b303912fc65f881c8987b1b5436d85790a621bc435e4c39869a159c0cc4c378a621b62619c1bd03c130be0f0859b038d02c613c80b101c930b627984ef01992f6e1a58bda98571adc35e86150db5158e2b183470dd9309e2aa837b09ce13940664c25874a157406684e506f5207e00b85b3103e0ffc59884ed0aae14b4223837a98430eec1df83a78aaa0e9a5a3cb470d9120ce41989c4983b13942654c178186009a608c00f03f62ffa602c53506f52ffe0e3831f03912fee0fe85b903c52fd65b081fb17e3166c0f149c7801e271a5f6c6790d0213a434c4be78ac61bba5f1c31b010d2f6e2b186f097af0bbc0924bd18b7e0792014c12f00512f363428b890b9d2c7e27a8b1e9797177410c4bc78aae157423b4bc1864e0d525ddc51315410e9e27383a6976b0c6c83e4bb188220f3c1bd4ba985c62e625d2c345024615840cd4b9d818202ea5ccc27d06320d525cbc1fd0b7217925c8c1ad03562e425cacc5702ae30925c8c00f17210da60d381ab06d12e460fd803e8e2316ec3884b8f8fca1182555c05300051dee0f481cf15561dea5c6c62508e52e2e13d907297131ef440b4b878b7e0eea5c2c4530c152e0e2b08194970313945bfc55d06f52df607582c70cf61ac414e4b7b8a260ffa5bcc62305352dce19f855b032d2d461568296969f188c14c4b45864a41f258ac05b0be60ffa589c66915ad2c26274869695cf139423384c695cb15b42b885730d420cbc5894ae181da12ec30e84728fe70bc43f94ad5823204e2567c55f159d2b4e2b08123068a065a567c3470ce61bb2565c5ef166d215619386d88f4313dc179813c8e870a1c074473f8c320aac14b471d89ee04e22eac5d50e391c4626083be8e0308d45798855166d1bfe27b8698838b16b40e2466d87c61792318c3ff001211d22cac52f0a6a11d22c3c08f011209fc073403380662c22287c0330a1d0e9e019866c874b00cc1d2437f806641d21bdc0330b290d56019837e806b126c1d340338e2200cc30c8ced06aa00d41bd8cd686ab00cc30f858719da0d5467386310e861bfa318c0330c621864671463199ae161c1c18ced06aa1b045cf87b51ffe18c237fc3830ca61e822c3c0330c4a330a1bdc6c119c50dc61bb8a80818b050c50b407980961c4a019ccd719da00cc38086ff0bda1cfc03c86c119c6191c844829f1f9632140dc87731f7e08ac02a8c6680f31cfc01980790b4e0dec1b8858704823f2c37f80c51595161e39f8ced0bda1bfc1bd8371159e161c12280590026002c5a880ef16ae330c3a1c4ff18cd161e2c3840315a6104c3a14ad38dfe23b45574587a112338c019858717e21d0c027822b0f221ed400b839f039611e414f86348b0f161c1b88059002641f40474acf806601e42d3873f19da17b427c86a7206603145674ad18842062c15187d8959f1bfc483880a90673ff44194abd90b2118a544c1fb03c529c62098494948310b42004a3b8aa60ce483f4a1d93c204044cb485d943a29c40a08b448f672744520814914751ebe0f681ce8f57005c0e3479d85f608b23adc23303691c0e1e088568dfb1e6c115458d9fa62a122bfc23310a50dde5ab81411455029602880a486d30b0c0924263801a098a0e0d0690f5500ce019837b06e216cc12040338066339c0e085ab0b5e2c5466641c196e6335c2f783830b562e7c7f38b7b0e021c0c57386ff15da17dc56a8ccd0b66) (ReplayFast.packedGroup 6 0x5fa0b2c2db04de006c1af852306620b520a2c37105b606b40d3814112ba09bc00d8309033a164c1bc86f5065e148c1af81570662034c22181648267069c1358141035a25741b88313033a06a41b78589054a05141a782d305be0b5c5288a7f149a176453e844305f2058c09986510cd229e42a686e110e21c8434e85e98c761b6a099c1a7028206b44ae83090b1e0dd42f4869715ae1a7454085c30c4e1b244318b2f02650be62c083670cca1bc20a2c2f902890cb61bc836704b505161358141035a069c4ae859306f205141398164828b09ac0a082a5035a069c4ae830906e20c4c2c7819d0b221eb41af88670eaa0cc41828a6d028a29341968a7f0fe6189c31d869d08fb1b24540432d84d605040d38145149a0dc40d6895d033a0a9418487ad0eaa0d7c198830514da0c1c53e85910fd6219c1b78589065a1b6c313864314ee14941ac4145833a09ac0a082a506121eb43aa837101e2051409a435981e61202196c26b0612050418981a703520dbc1bc869d1502125c364862b0bf229345de87b2860f164c1bc85db20e50c1600e8441026a0b560ab80d2854b069c37d86f914fa176453f4145834e09ac0a0859306f2051437d81658c1e29f20a2c26b034e05044628371035a25740a280030fca007453680f1061206740d485910f5a0d7c3f587550c9204c41ac885d02ca0e1453b416586b206b40d3852505aa05944258bfd00b6339c23e8c29093a1192135c37106ea06b40d3819d03520dbc2c4837913c6251c196826b14561b6c31383070c7618e45018a21060a0b5c07a84dd1736148c4f785d9144e09cc3d687550f4604d41528019003a06bc5e58a1a8a47006c1378cd902690c1e2c4836f035209ac51586db0c4e069c4f1832d035a251c1b8859306f228a416f84e30a4641cc513827308861b1c39d8307060a27d4501874b13de006c2e3868f109a0ab438f824900ba034a3a5c36f06f22ef239dc1a9035a251c13984e305be1be43138581033a0d9c2c8885110d91b1e0d4826b145616241b785a98db21b6c30a85f30d79148e0d48a290df216241b786d90db6185431381a713c60cb40d68947033a164c1bc85c30b521a3c3078851144e09cc2c88307060a27d450182bb0d7a16845de85e0857716041b386a90e761bc2135c1a70352278c19681ad128e0dc42c9830b057628a416f84e30a461b1c2e1826b0d7e1adc27182df0dee16040ce83670b2221443a546c78d7e0b7c27185230d6e1bdc0d481ad128e16040ce859306f20d9c8398a2704e616441af885106622ddc363874b8f4a1a32363c8670d7e1adc189874b0d8e1a1466d88af8c3617cc35d474b83520de42c99073144e219c42881ad128e110c27182df0dee22bc0d389e3062606742fa8a090d9215dc314862b02f605dc3b380cf02621d2c7f64a0989c616041b386c310db32743d2c6510de1148e37b81a9035a251c0d389e3062616040ce859306f20d9c66e85230dda058c2a987a50b8641cc513827315f11e960d381a913c6154c37b81ad128e067436f8a2704e6110c2c8870b10a21b0c34746df8b260de430745238dee06a40d68947033a164c32885230b861a34428859104d709ac13989f51606289a291c6510626337437b81a9035a251c0d3819d0b260de48398cd5144e09cc2e285f70b22286c42e885120320e1451045038c3e03bc14e86730a050aee18586f70d7e069c0d489e3065a06b44a383710626163c1ba819d0b260de415d86b702c61e9483986970d32289c328862704e61b7c4368873213e164436482d70a46280c31e8a208f4b0c4c66e81a9035a251c3d28a270bf227d45048bbf003a006c50d85dd13dd28261f381ad06de0de40d580470082082c54e47a5835206b44a381ab0bb2175c4f7804700362efa15dc58106ce1bc418586f7034e06a44f1832d035a251c1b8819d0b260de4328866514120404169860f144e09cc32a87a5057528560d681a712a609cc53149ab834e06a45328143142903160d381a9018920a60d381a9035626440a189a286271a6c2c083670dde0c4a3a0c0cf02ae04c234ec1410a562a021b8c1a7035206ac4d581411331070637c82df09c6070434643138b120dbc34d86d9035a069c0d4859302c60dc48298979062609ac139874116062d4a189c1a9142216241b7869b0db22d5c2958315034e29842a983390356270c0d689790dea06742c9837910520d7c2c8887310a21b94328905f16a641cc2e1831316aa175c5a1844109c21c2a189c1a9142216241b7869b0db22d5c295869d034e29842a981ab138606b44bc89050dea067432984e3169a1c84347844108721b045a1831316920ebc654505f833a164441681ab138606b44bc858f06ea110c099870b0b86138c34b8b549053069c5308553067206ac4e181ad12f21bd42c78375033a0b6c16982df05ae2a6c5958b55164617645a9844320be1a5c80986510cd22d2c3728b4d09a220a282fc5c30bba181c5a1882b09c21c822ecc59306f217648394371834e06a435286a106e1414e0d381a90d3e03160628a66a0a3104c00a8b6b07fe0dfc1cd504d85c20b3a825c49b1531410e00485f30a262dec2378535207b31fc1bd503b869609842de86f0a06f14cc5a250338e1e118a813c2310369282e0298a0a93b706840d2819f127e00e44ed5023834206940278068a043)) (q (ReplayFast.packedGroup 6 0x6b40d38149127e1b7c4f2844304e61bec0d58987033a0dbc2c486d90c2a034431d86430c82279c4ef85a705be138c28c86a90e42058c19782f706bd03462c4836f0db2033c02e814b029204cc0d481a713aa16241b786d90356261c354863713be03d461a40c5819e01740a581a9034e05242c0836f0b120d9c2a1854713c2058c37886ef0ce619ac33785f30b4e1aec36d8641052d01760d681a70b260de4068895300ba110c3078a6280bb069c06880cf0352276402e8147117e0c4c1b7858902021b647ec8c2a80bb033c414805d1356138c16f8131034e06a406889d9028e147c45f83130b0206741b785930b120de41b380f10e42213c432860f0de2298c328868b0c4e1b6c06284970bea1c52078c0cf00ba26ac0d381a901a2276428f88290a8613f452f84e3034e06a44ec858106de16241b386f10dde1944337866b0be61aec2d386db0c82189c31f8a4b193a2974078847e81a71b6c35d405d8262069c06880cf03520504069805d0a86151c52f816502c504c60d380d1062606a41b785930b120de437d86f50dee2e84531816314ce41cc15d86da81a7069c06881a913b2033c414858f06ea137426b84e114ba297c52c816502c604c450a814501a61a5c34c90130cd218e45258a4f018a0c3c07882d7066a1fe2069c131142a069c5318141035a254c2e185dd146a006c06983311056181a0a2c1a7035a254c0d489d900c60e1452d41318b260de40984141834e06b44a9859306f2110c2208a6314b204c62eb907280bb033c0d381a901a2276428f81ad12a620a40ce859306f21c843d4857710ca1e3481c88010eca424402e8a6320e617642eb8a3514b209bc16d830480bb033c0d381a901a2276428f81ad12a620a4189858f06ea0dbc2c4860304e604c431386db0d321a5406285c30b6a125c2fb85f914b61ecc0a08a5d00ba292c16b8305070a296202ec1a7035a254c1ba836f028a0174069801b056206ec51a414586de0de412485ad03760e142f14141834e06b44a981a913b20dbc1bc80f30c5e1fd4525805d049206bc0dd8a3500360b6c0fa4131834e06a44ec836f0b12334c53386db0c720d6452e40d186de162406885a9026104ce2f98c2a8263034418981018d6e33aa068c1a9019e050c2c9837901a2183c50940d1819e050c0d480d113f606b44a18549105216041b7858906ce1bc437781010ca226ac27181330a3a285c36d86a90c4e04c464e866f0ce221145078a05164a041c65340d181a2033c2a48143105216040d4836f0b120de41b386f10dde194408089ab09c604cc28e8a170db61aa43138131193a19bc81d8671108a283c0498a05164a041c0c64133819e20a427182df035a06a40a18943088609cc37d80d10a9206741b7858906f2070438587210b8e213c4f6868b0c4e1b6c06289f7061e2ef450041018352050c41481a703560be40b28a0502520404626413183520dbc2c4851d0a32285c50686370db503460d681a9019e050c4a18829034e0d4419c817902ea0cdc199816313f6281436f82f9142626ac22180d1003627b40ea832c819f04cc2c98379028a06ac09989c302822d5427182df02fe06a450881ad12f2069c530819d06de16241bc8273088605ec1bb86d90db604c4067830d062205640ae8b23159240d400d8bbd153504c60d589c3035a25e40d38a6103520ce40bc8175066e0ccc0b180d115ee2cac15d80190036329454d40cf82ee110c139870b06be056c0af833116ee033c0b9813082ef09cc0bb417b84e6138c16f8315030205de0be817b02ee0d7c1988b770e81060618a852b088609cc27182df0e1615dc0bc81750eca033c0ab8180828305fc09981ab138606a450881ad12f2069c53083130b1e0dd40ce836f0b120a940a082db05a60b5c54d8b2b1646176417c8b5302c6110c2a9826b0db61a543f983770ca22d0c29584e1147509ae0d589c3035228440d38a61033a189c31e863b16960ddc29284dd168d05fe099859306f21bec0a2c60f16a5050609982d5054a05040d589c3035228440d68979034e2984189858f06ea06741b7858906f20d7c53587ad06622ddc0bf909f0e722d0c1358a9b00361bcc5a581450db61a641bb85c30bae14ac24b81f516a606bc22185f901a62b2402e824884d704cc16a82a5028206b44bc83130bb209ac2218b5285ab069c53081a906720ccc0b182f916550a960d481331422069c530836f0b120c3418a8b230bd20dda135c1ab138606a450881ad12f2069c530858f033a0d7c5358b77213e05fc5a187f3028a2d2c29284dd01e61c2c0bb813082ff2ddc19884e106090516313863906ee14ac3644141835a25e41378273153617645a94133862606b40d3819d03520dc413581410612257409985690ae215b426e84d709c2138c53b8a7914da29fc0a2816502c605fc152859104de09cc51c830714f90a962c781a705b60b5c51c8a4d0c7a1fca0bfc58f06ea069c43988670dc2194434a86270c7211f20b2c58106ce198c3784145834e06a4195832f14a20be40b14133834e09ac0a081ad12ba0c241b88375033a06a41b781331472006c13782db028a058c36f8a7d0df6110c0b2832b14a20be453f85c7054a40d406980f10e7a293483487390d1e05fc313840a854b0b6c137801b034e06a41b7837900ba01840ab87b3026a09243ab81af0f16) (ReplayFast.packedGroup 6 0x367a036ca0d07021674004878b0e3e03ac5158a31009e16cc7258ead1d2e231423d823502ae3eec5cf84f90e5e0ffc201806c8e3f1e2c50680eb070216bc4f6871f046227dc150847b108e3f242f78e9e93ef013c1c089f70c6d1c7e1c08d711b220a8438f49ed870227b451a8ed48edf1dbc8434a35809e17bc31b4a318b6616bc7584a2b8b6636224f6c5af1b2927a60f590268f1712741c0859d00121e2c027870700063f043f289e88f1716bc50683810b3a27b42cc85ef1bb2368c3c58d7e82db08dc0b64a298462421a513c2a11f91288611b90869437013c5b64a178f4640246284a1585060b4a404c5ed10121a9a432c03f0c2601123e4c7c910c9284e1409072942311ec6284a0f809a1c4a506c5b307421922504c5ef1f1528161c088291d01280e2f7822a94030e04029871293f7014438a49f980a61c52381c7bd0e051c7e2f7871e93ef17bc728470388f21c0a4f7c1e505c607824f6c49d00121ef47fe89e98c7e1fea4f1c3812009275e2f78f9a93870b1454449ab88361fea4bcc003128f1efc3f28640825b04b407d49438be23e9a462c5ef1d5922fe0f081e505c60862457cf3d0bda3d02381c70307311cee39d85fe90e70f947f7487183de3f52436c85916b9219e09782a108f607bc07d8fc316b916461c0859090c7093c3fd47eb88f640ca16ac2d50085192607786490fd63d8a42ac765007d1fae2d787eb0c92215242ecf0112ea349242ac0ef07023e4c7418f031f1608cc02a88519fa6421a324c5af0c9121367e98974908b09e41aa48298bde1c5240fc5ef1ee505b60b685fe90270b1433e47fb893a0eb23fcc5ef1da519263f5864908263dec2ce8e7708f6051427c84630fb61d147f38577800e002415085768c931fac075859d0ff2192472947f981d616743fc86491db11fe600380090b3a0a8423d8413028a13e423187db0e8a3f9c2bb47eb8fd603bc79c47eb8b5e1faa3f9c349032d1fae79880eb0b3a1fcc7588e4b08263ab43f581448feb13e40e047f38b3a192624e8b6b0826106c32481448fd713e42f781c08f6730f457547ad88f615b23d2c2c510a51e8e24e83aa8f1711ec2c84765826e04e427a8042810f021c045853d20f91d5e0f581e91a1d103e02c840f06f610941fe475586020a723a9c42b081d1d2e17686988e8708cc02a8fd08e830c5c17b41df858a077a353c6c10d4d1cf60dc86010e771f0c3b947218be22e7a38fcb9f1fce27e220ac45d10ad103e20784148e3b0cec38e470b8b3e166c385471d867a2f42385c4a718fe11ca380c4011fe22dfa15fc2bf17ae078a37fc33d03c91bd62ad81948de7388c3428e1a8dc30b9409c46d786961bba364c5310da51b1e07782c505311ac610180448d530bc434c4269858609a234ec0ef05311a2e17a82d68ce3126c2b6466d87b212bc1de466b8bde38f2331c52d0a6a0ffa324c4f9201519061d6863f883628c4200463b801a3f5a2cac51306be165420043dd87ba0ef231cc4c1077917d62fa86348c6f137c3b345f58fc61dd220ac41506f517a61d384008bb3015470245d78be21c522e8c5f10bde39022d4c71304661ddc8434591893a3fec5c7457781fa421c2b8c155045e023a0aec1a502b904a60d181288adb0e0c409413589ba04d2098c1a5026108f62dd823c8ad3013c3804161834605822a9c05920a115362d88aa08a9316cc6124547879a2ec2295c61b16f9148e40f83fc8a3f013c57944e189c21b5a0c4c333031109be222826e84d7185c13544df8702000a250c2e31971125e2d5866c88ff16bc55341838702060a23ec5b11751085631284a0842708541b9821287c70f8c7e5444180b6339a205c0ed1f710dde02c8b8086e30b9456a43698aaa2b9a1afc5f316f50d66075836886a308d4565434f8b5a2e5a19cc61916a10cde295849682ff03ac0bf41658682059219ac4ef20250cc602d8cec865f16fc1df432d8b6e32ea195c34d1fb50c4e2df83bc862313cc3f9430f85e61bfa185c4e916250c2622b8742860f03bc5c6430585e61c7217cc53b10a90bde3128fdc85b716cc59842d78c4a2b3216ac2ef02710b4e22580e485770c9c29b86d8854b16fc2d34273858609cc174826884e70b0c0758269053a0c5c158426f8b0a162c223839b073216bc247426b891211cc003839c84d303ac14c41c188f63eea0c6c4a3075506062de82cd03c905fe30f82c7053105f626f85c50d1905ee14285d11fd505e6134860682ef09dc1a181d504b105d62d0859b081a0e6c22383fc82cb1ac42ac86ee82c716041b385b50de104d60798135090220043a9415f83aa096a0aec43d00c642bc3d4415b8f6a18d20acc1a70356001c093414580b20ffa0a0c80b1f7e282a099c61d096e11da098c27308861fea094c4e3151d0406156848e81e317bc40540d18a3a1a8c28240cf8bda337a02ec05d18c9031684f86ca80bb069c0d480cf00ba052c0a481ab130e16041b380c501a21bc43378671025227844eb81051899034606285a106260dbc2c48c2b19d50316189836f0b12031436d81010b120dbc36d858106ce1bc445786ee818b03140d480cf00ba052c0d681a7029224fc36f89e5088609cc37d81ab130e0c4c0ce862701a227a428e830b0d92219439084dd09ae138c4ef89e113ce18f40b289d502c60b5c57240d1818a06a4067805d0296))) (q (q (ReplayFast.packedGroup 6 0x24b405b800b0a7a0b941a1811520fa1d941b6815e929f05a42c1894f05ca01d409c8115201d253e03a81a3034a067c4968a631346086c4d080b102d214f44d28169080614cc1fd494ba0da0a6c167845b8b4607820b7c233046a2f4a03dc32502cd01d602d803c80df16cc0e3403d80f600f401c802b00ea01bc04082e500160454582839882130b940b740778212310a03ac16702d20db42c280e4807b01d40d2819f129a00f40b3836106da0c6c4a9821b04be253a01ec1a5033e00f44ab80770a7a003403a894d00f60b945da89530436253c0bb8e51001500f600681a5033e01d44a6807b0806022c004895f12a60a244a8843f176a256c29c853312b211c44ae803d08b6252c0e181b118ed00f6201803d0731257e03a800d0806022c00481a5033e253403d821b129e05dc02184f5033e06944a6821b129e0d0c172843f0272257c1b682c304b1257e0cf81a512b625340ce8c3520fa257c29c85330bf62564238895d08b632f203ac07b05ca0c940b3800d00ea05be83e85831ca604e203dc1a3034a067c496807b064a01fc0b78eac80f706940cf81a3125a267c03d89a304363a9c4d04eb184f2097a03dc19f03460694496831b0522059c03d806f00153ab603f86c49d4f09e41a1825e9d4b15e40b44e4d868a156c29981970cfe393274bc03f05c626120b7c58502dd3a0629f86da9893115c6244e53822a002a728c1150ec9153630c82ad0a99393608f800a930b0c941aa827d1309392e13f81c69c8314e42474b6584fe0a0c0e1498584fe00fa084c98502112a3e2df8a8e890f121c61e499d834606840d2819f130e00ac49f499b85ca2d924ccc1a3034226644cd869f1339373e02787069b470e0c3894d958c320a6a6c4c2690586168c0f14b6589d62d922acc52d0ab20dea0a9c05102a535ee81e84309ae316f42df84c8988f005c6234d0f800e072a676c2c103b933ae3128ce781de11d2612c6631849337e2248b2c99bb03bc25d82c70255336630f82c50b7a1a0266ac2f7209a0b5a669cafd0a2932ee075819699730d1414e49ed816e27b405d469d8c4a1a72195c32b0ace05fc0cb4ca78c3e188c3754ca58586077264ec36d20f9312614380e48a9b153414d4c3d8c2e11d261ac34304f60d52615c4f30d25309e30a864d0c8a13cc1768696984b139438042d9878a0b62610c52d09ca15541bd4be397c60e72602c3a708220e942004be3873e0e9c23a4bd7873a0e6c2728c049797104c1cd4bbf84a23d325dec23316b52ec62d685a6959b111c5664a5f94be2eea292c3810e2504d629281348fc30e0c3f041318df604c22b4c5ef0ad12a762dc8a9c8bd3016c2f449c38b7a270a2cac5f30b292ea6613881a859716f4165413b8be204ea4a1c5ef12851e762f8879c8d8f18743634179886e05e2135c5af04d5032e00880ca88ff185c23f466d8b6e19b21eec5b707b918e62dd863897431c1c7d88a72973709f45cbc32704892e3e0f58b408d4f16b43534b8d8b72080c0f14b83801e0722525c05b149528ee02d8a3a970303ac74e4b7f856607725bec5b91f992dee24f8f8096ef16d4824465d8cba0f0434185e485970b2c12b81e48213067c0d1810896a7113c5a94b618abe1b5a5abc3c10f452d562f28b53850a183a544c49b08c11a9e2dc8a888bdb17b4353413b80aa04ea5a8c5f114b92d362f88f7e96970a0c0734b498abe1ba25a3c5f11db92d0e27c900096630d3437841959706065421583be965f013c6b74b2b8be23e5a0a9c17302a52c8e0758eda96271bc4359473b8e7606d23cec0550f392be62af86ee95ef10b41df4af380a205cc572901095df03ac7264ae781d63a924a4c68312912b963a7811095af14e42c34ad58be61002566c5850afa113428a83fa951f2e445474acb81d63a9a564c5f3209117a6198842d0bd231d2553c5b71f0d2a86198825e953b001c0fe81e30516072254dc64b0576191a547cc11167a07ec5b081e3039209d41a182e906a92a2657d81fd039231240e34a8185d200ca53fc3410de129f6326864505da2c22207c5f3081d29e62f986210b4d29de0758e9894db03ac7294a6b81d63a7a533c0ef1d9129963a98e1286fb09441be4a638636059a3e3c7c707912986119822881f704bc07d4a5f8b360efc7fc859f0856410a52ec4ff1f750576294815c8ea716742cd80091495103e3a985110a16103a3a9c4010ea60ffa52dc34304b1292e63a842d0662292a51dc3311475296624f856c94a3100452883fc883f1f5c20f4a4d8b3a166c0048a4c94a30fac5c383a7065d293e25683bc909708dc4254a4d8cc640f2525cc21080128ee63a842d170e17a41974a3981de3a0251ac5af1e29118e23d8462941b07ac5774a0580aa1e2a4fbc05516d920a65f180868f170e047e387a280db03bc03645a9846a08aa036c5a900da2834414804f0f1520a603685a90b660e044148f36918b08d4501478b8b6636ba38fc5af0b663cea2d4c06d141a0e043c585a914620a84077804f140916a6077871f00aa372c2d48d7a8f1703bc1c0806d141a23143c5804f0e261ddc81381eb03ce1e642cd89f706a216bc12581e11e9d231607788c49463013c1188fd0945717bc74449f78b5e3e323c5c0ef0b561e2c7c282371cfe3bfc150804d1fa127b62b28196918b16bc6e7478b8b5e16ac7c4471f81de) (ReplayFast.packedGroup 6 0x187c7d78cd909d21d2a03bc00703c6168c14c4075850603a2038c4e50a6e0dea01ec343067a0d8c1b082b10c320a7201cc539168900de556848e80630bf45bc402d8f521fc4282402b805a01c401b8039005600c45ba402b802200dc01682e5023201c401c87650056029c0054039868a04e465d403780e200b4172803d0aea15cc1ad81a1034a067c00c893f133a276c01b80d5139e00e405880a913ba002c08a8b0513be0a2c21f830513aa27844f3862d0746172c3e3868e8073068401e819f005a069449f8037139e01c406d80d901aa00e44ed899d05ca15d42b9835d06b615ac00c89d300ea279405787d5015a0204328807b00ee2774055800b022a2c14036839c80f7024c17283c90f9631a40f981f5039a06bc21189dd0156002c08a82cf06c20cec03d89d904362742059c3a3084502060cf81a1007a00640168071133a276c0d2893f0aea15cc1ad80b313ba02ac00583cb022a1e9c4278080816702bc3ea803d0342067c016807113b6024c2ba856b00ee108a057c19f034200f400c802d00e226744ed81a5127e036c01b89cf00ea279406c87c50aea15cc1e580ad8b8641ca040c68d060a279a03bc2e50746278408e80c680eb06840cf89d3034a24fc04985750ae60d741ad83530ad6172405681f30c0e2084415882510d21f4c3d39069079201d400580ab0842277203ac1cd113e0b9408a807513d61b8c37285f10ca20b3c31b833b0446276203ac347059e1944332817d13cd01c6016803d034206940cf801900e201dc49f89db006e31244e789e50b9201d44ee82d3016209fc4e989d1010202b639c88250ec502061ae835b03e607d41288231178501d62e481a5033e068449f85750ae60d741ad807513d60d1c04081791d62274a040c34705ca20ac41687a718d20f240f983a3039a278408e8673059d01d62e4819f0342227c2ba857306ba0d6c0d182b300ea181c2f8882b105a1e9c63483c903e60e8c7f4876713c21d3c80d811d021e29cc60040758aea0d741a9856b0c0e21bc3714071805a01c403a8345023215940cd4075805a00f40d081a5033e24fc4ed803701be03744e780750b86172483989e480eb068401e819f005a069449f803701ba276c00c8075039a296c4e98251182501d60d0819f139e15d42b9835d06b607cc3c687a7079501c603881a1033e00f40168075087e2782038c49100e200b401e81a1033e01dc4ed89dd074632aa03bc02d00eb0d1408c8139033501c601682e5007a0ee41df832f078216ec4ed834502320b3a016c1a3007a06840cf8987005a0d140c9803d005a06840d1819f130e01d41a281a51256047c0058077131609fc038895e80ef068c0d0803d005a01d40d2892b00ee00ec22a89890102039413c898d04362644144898f16ca06c464040818342068c01e819f130e047c03a891280ef068c0d0803d033e261c08f802d00ea002c0d2892b008a0a0c0bb898d043626443be857d00b2039203ac1a10346003c00682430212262a016c1a1034600f444781a51256067c4c380d5015e029c4ca802d023e048c0058997001e00bc4c983b9074631645ee8c7300aa08c45879022805b00f40d081a3033e261c0d2892b015e2654056898d014e03641a2819d005a262c10d899116e601d41aa831d062e0a4417e800b15a60cac01789971332264c1dc83a3196901d60d081a3007a0b844c7802d13160b8c4c481b1034a24ac0cf8987015a263410d8991043a029c44782b3052201dc005402d8342068c0d2803d12560354016836b094100b601e81a10346067c4c381a5125602b405380d9068a06741aa832706320c7c0168cbb0ab6159c4cc86b719d100b6005802d129500f601e8345010201d408f837080eb01d4040832102cd01d64228081007a15bc1ae835b06ae068c0d28019129e19fc0e689c712b20c6c194807510ca14f449a8931126e2544497893d02de02cc0d88e4d03e224ec3c386a3018914f629e807490cb01d44ac831b0cfe253c422803d034606940ea8951014e00b4005407592b20ca418d836d129e19fc4e381cd108a020401e83450346069403a8177130901d601e8845010215bc1ae835b06ae068c0d2801910ca0014726895d126a24c449b893b125e24f40b781b10d4601d233fc08102ce267c4a78845010200f40d181a5063614f44a880b30016003c4ab453d807a02bc053800b0cfe14f472683fa933f253c4228081007a0d140d181a512b20db418d8a5b130b25444afc0e50afa06624aec0e505a611441fd49598102059a4abc1a3034a04244984077801e01da4a8c9331262086c49b494f908a020401e8345033a0c9425089850102003c12144a186e608fc00784a0908b00f4040834502320dc67528196821305bc63e823117d1020601e8109010104e608c857b0dc1042608c834506e215ec0cb4081801a00f41a2808101aa015c01f800b023e065c2b28fdf04ee057a040c03d068a042404081990ab6159408b4109801a00f41a281a3033a069474b803f126205dc499821b126e0a44489407f8686211203dc27f047d01d60f88c6f0d9500f60d2819f007a01d44a7807b00fe003406a894d064a042203fc075129e01ec17281a5033e059c0b483250b06253409c802b1ca501ee4a781a3034a067c496899f00fe01ea4a7c22f00ea00f40d181a5033e253c00680d504c6)) (q (ReplayFast.packedGroup 6 0x11e450b4665825e40443a380f68c6f013c5e745d783ce17561288fe31415053619090110ebe05322e1c231166d077e0f39026829b05cc0a681df029d15be18083588ad708c456390268a0b175c6364487990e0bec629414f82e6053a1e5cc5705f6326a1acc05d0b02162428a4357893a1f82195c58106de16241b3851503e50c8603c8c4c858f0c0416b42938782033213fc9bf02062cea12cc61b0cf908fe30d80790b1e16042c484c508ce19bc2e1422388361ee20f8c0791882128c63541018b1e16246238101019905ae1c081639f8a073a0accc5b024b30a40ab8bde80f303ac1ac815900f201742c081a706de16241b381ab058e049c09282b305120a4c190800500b20c042f9816307f205ac0f8823f04462a5c1e5423f80ba0d9c1b783010be60fe41bc8259065608fc13f432b8b1e164c1d783e884ff30246038c0f178a08c45c7423f86f20dbc11f8375041e06b41958c91175a31c46478bd9046609fc061896086570de41ba820f035a06ac1288bb906560c165458963003a26ba0f8c37506de0de40f88217196507c61118bb082d701e402e836706de0c8418085f302c60fe420d81a7035603ac092800500920a4c159812709220b1c1ac815905ea163c2c08375035a0de4332803f07820ebc2ea8211098633ac24481f102d6322c1ab8a730b2e3f120b5c16b10ae32646478c970f761da441341f1981215ac605416380f201741b3836f0602069c0d580eb024a0a4c09382c706b2163c2c0816303e2141418284c306370e146754305835a06ac0654261991615bc5d641f186ea0d641bc807901d60b1c0d581a7024e0174092829306420164144800506ce0dbc1808163042e07c41e083ef080617cc0ac82610e120eec2cd81c906f20d9c12c8c1506ea0de410b8bb9012e32346488c7117b20e0c4254097835a069c195809704a2258c04c8a32812f06b40d3830512ca025c51b42618b1e160426185c119d60e442d341638be6163c2c08589145a16dc0b184c30b8633aa0f8c32107de01e402e836706de0c042f981a7035603ac0928293024e0b1c1bc815906b209642c7858104c228b42db84c3182a33ac1c281f084c317cc243858f0b2609841f4831b04cd121e2c0858906ce0f2e3788ae2865707a40f68c78864301e402e836706de069c07583010be60ffc200800b03560494149812702b216042c98431076a0e542d34159835a069c1bc836700b602dc1ac825a80f306b40d3837906ce0d6431b835900f21c2428980eb0c4a0d9c1b78301053a0acc0ac824109f20c846018c1b05f60e040d681a917fa19fc2e98bc4864301e4075832106b21c24289862506ce0dbc180829d05660564120838117410c86190807906b21c2428980eb0c4a0d9c1b78301053a0acc0ac82411812315c64d82fb07020cac80e879c865706b40d3832b12a602843dc432b81361ee2190c1a701d606ac243415998b6302c65b82fb02b101e607581a70356121c03c4159996e17c41ab407981d6163c2c081ad03560c840ac82c70986032c0d681a90ba60d64195807907962eca03cc37906ce0d6412c81a7035603ac09282b306ea06b41b7837906ce0f2c6068b0704a2030c0e9887f00f21e0a195c24109f21f84646432181d6069c0d5868d01d6244c19080eb06f20d9c1ac82590daa30245ec832b07ee002a195c0eb06560fce1f9800a8dab03ac1bc836706b2096427c800b07e60fdc60a832b0daa2f82195c1ad034e06a419587370dc62ae403089fc8dc7025c04d8a6e8dab1c64539468f87560f0482d853c86af322c1ab90248d1b0acc092467fa0021d747f04665835a06ac020463780b63452303c3811009170e2448ae28aeb0e4c23a45738b7228b22b7c3c5191d15ae0d681a70356003c0928127007e0acc248820b02d514161ba81ad06f206ac53d426186f20d9c13085048a7b2e9c1e28c0e8a0b07c460a44a18c2a17cc15244878922049a211c5b103950f2e27c82410fc10f262f98266858f069c0d582c686e30944815432b835a069c19583710792019c4a680a112cd0f260d681a703522504050893e86e3069c0d480650132018c4e8432b86e2018c1954371835a06a44b5806712890d7624e84a319890d6e4df89bb0ca62702163c2c7024905ae1ba81ad06f206ac0f3821719c605aa1abcfb314e50d4e010801f12650cae0d381a913fe025c4ee432186de0de4122431b834e06ac1d980eb024d0c160d681ab137225cc00d8a8c85a709445ad429187063f4211cccef06ea0dbc1bc8367180e314c6228c23209e05cc0ab823884ff07bc0f68c70844716042c985b7086107c60d681a703e1086e66a85bb205d08161ba836f06f20d9c6188bfd208a17bc50541f58bde08a20f9c30100b907c652381f112de02844aa41f1835a069c38d41df89f20bd402e41b18c3e0a620cec6790d5e0d04180417d8c322bd20bcc3d307a2085a063c2ef018d05de29a848e82df07e4153816780ee2fc209cc017188e072c0fb8bc082471574263411f985a1a5a08ec3c50b9e2e241d541198b66005c1028e4b008d043e31280ef067e32e2084c74501f5037e00b8c471732072a06ec2c50e821b1a06dc5bd03bd03662de82c5015d031636a86db0163142429b8cea815f078c13b81e4815b1b5461b84870db102ae37886890abe0852053c4f10dc1020613f8c2e80f7) (ReplayFast.packedGroup 6 0x6a41b783670ba601e46798c6b19622fdc1c0804d1fc21d7461d830100ba0bec5a14079835206b42e981f303e2025c2c780790b0202dc2658321034e06a40d58159111e227c08188ac83e307c405b81a9035a174c0f98bdf009a1c4c05b81011a0a07ce19081f1035206b42e9810106de0d9c1c084a300aa1c4c30383c10602017427c81f3040a0dd42c7809700f2160405b84cb0b1204041b3836f0602017428a826b0d2a13e4190871310821ddc0d381a9035630fc67881570cfe28a44cb8a1d140e121c0978827059e2e441a78d4e840b04042c4836f0db21c4c1028cf5186108162c08367012e0404376858f00f202dc26581a902ae19fc51286a1144507ce5fc8cf517d507c60d481ad0ba62f3c02780b718b60e042828101820208146018097016e316c0f88381035206b42e98bcf03e6163c03c85810996069c38987b90f321e3c36a4205812e040405b8c5b03e20e040d481ad0ba607cc2f9858f00f21604265805b024a25e462e4101835206b42e981f3012e163c03c8581016e132c1908101024a08146628cb1093a09043cc8223035206b42e98bf7034e02f4125835119b5081604b858f00f2160405b84cb0202049402d8321035206b42e981f3034e08141ae8ccd0f71081604b858f00f2160405b84cb024a06a40d685d303e60c84650849f194206a40d685d317be09043f0879909f2017417a88c5195105360088b74824b03bc5dd4101835206b42e981f3012e163c03c8581016e132c19081a7043605cc102814d0202049444f4101812e163c03c8581016e132c0d481ad0ba607cc10d8205020205361908173035206b42e981a703560e044f184a3029a1f943dc860715e626a420d82b5042208e40ab80f308c20f2a11cc1a7035a256c0d589a906de0de42708245147d08160d481ad0ba607cc04b80b719620e04102421b864206a40d685d303e617cc04b858f00f2160405b84cb181630641c084a30e0e404400187b90c0e3f047fb841b07820844606846108f2251c0028321094606b40d580410d1d08462f98bbb0a260024200420597ee306461d8157029907ce02a8636820b18842374101816e316c0ac814d181502de05b85b303e608142d3810500ba04041f8881a8203025c05b810500ba0dd41b380790b6607cc08082cf040a169c1b483f5065d041605b85b303e60412102c6230c4a0caa0f9c1a9035a174c05b80170b660dd40d580cb0b7e0de42db8217038e0dbc122410586de0d9c7e6830082030bdc7e68358816f160403c858f012e02dc26381ab035a032c1ba83790202083c1ba836700f20b3c36f8fad020a07cc2c783750d2e081459d8a950b8e332a102c58f06ea1a5c1b385810de2069c1028a5714aa194c67242058b1e0dd434b83210356040c13f835b1366171c66841058642069c0d58105137a27220f9c32119260ae467241058642069c0d589c9020e04144d641018b0201e42c78097016e131c0d581ad01960de41b385bf14d22a8445f40b7835606b4065809700f20dbc1bc8367016e04042d0830100ba335419883f504be1ae445f4101816e189403c837506de0d9c08082b10b5e0a94180821a82030b1c05bc625035606b4065809700f20dd41b7858906f20d9c2898ceb042a1224158869d059e333c2f980b7054a22fc1c586db170e2f6c35940b78b6e28b204bc1f3012e03bc2c085930a2617cc5dd8ceb096e02dc1fc8b15086102de1c8823f1f99025e6328cbf00aa07cc0d681a706f20d9c108825b016e07cc102821106f20d9c12d832109f2187c2f98fbd0b1e16041ba859304723f342dd843108be0fa410b8101195a1e2c130853d012e2ee222fc38320223fdc1908011195a12743c58a1f08bd08e60d481ad0ba616cc1c187130eee324c5f78ccb13d2320a108c61f0be63ef403c858f0b020dd41bc83670b7a0b14133869904b21314198825f17a1081630f81f30be63ef40d481ad0ba60e0c1ba837906ce06ac02e82f50cee3f342d9856f01960cc410c86e504be036c38987770f3216cc03c8211047208c451482048adf187c7de856e8cef16ec2b7c321035a06ac6658cad0f160f041e28bb9002201020f9c36f06ce07cc2b743cb86ea06b40d4836f06f20d9c2e98b0684831c4c6d18381194107ce1b7836703e603bc30f836f06ce0904162875484831c641b385810e121bbc0d481ad0ba609041b783790602096c17b82b307961cdc33b815907021c4c3c186e30e3519de16b861f00f20d9c10d85bb096e0fd41838677076e0f4419a473786ce0dbc180824109f20c840d381a903561cdc39c8381111e227c08188ad096e2ebc0978c288e730d9c1b7830105ae0a7c12090110e8e1d045d58739183d1d06808874717721ce417d8c3e8e7325a419047378352229c8088c650ebe05421e5c36706de0c04190837503520de40d58bd9208a2eb45ca83cb025e264238cc1ad048203bc1b783670356032c0088b7506020bdc1598cad07021c4c80887830ebe1c6438dca7318291c660d481ad0ba6090427c8c5717b22e541e58150858f0dbc1b382c68e130dbc1b3870903e508462d583750b660de410885af06de0ac419081ab17922f945ec8bd517e62e8c15081eb025e26c2384c5b30b5e16041ba836f0b120d9c28a82b1058d1b962d78ce08dc706b40d380b780b602da2bac0070ae91b561a88c608d1b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96a462cd3f1b82030c70f48bf8466375a453c2331b5d14f629e8231046635fa437c27704b521a6228839a90cb09447a84863877e10ac0d5485783d2385a1a5c34b067a1ad2427c55f14fd212e19e8032908b14bc2aa81aa8fef1fdc49c892d014224ca2abc5570a1610940d5482d87ca033427880408f571b1c16285bd0f55209e2f9851307f120966af82351c21208600383dd07791c46003800907fe16741cf450f82760bec2874343957a421a175c2eb1609020e041807508aa0e6a0afc2770686057a33dc5bf03c1096638884c10b7609645f3867a901f014c53042d987020b623f9c211073d117e1e8845e8d2f02e43f980ba89ef002400283b18b5e0ec21d4c3a903190bce27b82f30d2d01f60f481eb1a9900be017807c8d5b1ab461b428788ae0a1a402c01706b11fc6076862505861eac14c44c58afa162c26247ed8be60fe23eac40d03551f4e615869309060e723a7c5f316d62f2c7f984470e9d1f2e00285570ab602fa3e3c383173d1f161c188628f771a743d5c58105ed1ea62448c3c8f4f0e042cc413d884a04f22c0c0af03ca0ba42c0478f80b60c82375c4b10d5f12140d546ab96ce2712045c411081a10ac10885bb149e06aa044c089206e022a055c0ab0d65192e2cd85a30c95151e2dd85468d33111c22a80b88d13109c1fe445f8b560ef41dd845f0b560f72091c3bd02460eea2bac5af0912185c1cb857507390dfe7f9841300b20bf62ce83fc859f01b400542cb8b46167c0f181c903c20dfc0e342038b7a0b2c05781a883b70ae40e941d781de01720e1c2cf03ee06a20dfc1db037e05940e1859b0b4216f40eb81c717b6001420041c3837e0d2c653816f03861bbc57c86eb0af60b144098bfb0d3216c41568d0f02f9070e0ed8165037e0d2c17e86af0d5609dc06c81e317b60a3420080050385076e1a5816f194e06fc10182a9055a06a413b8689053a0b140ed86eb0f1e3f32344c0070516071c2cd80ae84070a5c14d81d50405053e027814e837f0d2c0b7827503520c9c11d87850066329c0df8297058a075434486eb17fe167435d42fd85fa06a412d816f857a05ba3c7c59d0f65080e0038b16814f080c053478d877e2a1c2ac478780b629023c0c005073a0e642cd83ef0775135e23983bf1ff2155c2968c7f0355068e0d184d68663016419844a58e2e1fb4252477d89e61a523b4c3830e0d0f762ae837a865b16ac00883dd01221b3419684e50a6a157422f81aa8ec716b4823475f80b20c8219dc33b03960724171821a8e1f1c3c2304755897e10ac1dc474f8be60b1c1c2851107fd029e2dc81e107ce00440488495014e010c228800b015201cc3474293802e16cc40781c7053e079c07d802908f20a4a254c61d08ea11cc28384a903551d2e3428b3e851b0a241468aea8e83011458280cc86ff076c1bf47398b7e078a070c28301c110561e2841510d515a606185688e6f2e1c189844504711c6e02c8d9c8e3308dc39e463396ce18ca384c51308e91c06239850703e11bb610a837919d51b965d28cdc8dc70b0c5e8459584f2313a1a6c34d0b291b7e3118b79052e0d1465d45238be6148a17fc2ff0d7a0d1c14e46d58b1613a418984308d630d841b6825e8d4f41e413a836104bd1a8636683d315e11a3e13c80e48cff0f4435c8a690cda15742128677858e06ac20883968cab16bc30b8ab48c631214318839f156a00142d283fe8c6312142ce859f0c6118de1cc8397000e167c23a461188de11c42cf8aa28c0b0fe41fd859d000a0e7a2edc5ab1fea3eb41788a4314d1017602e817c867f0a142ed861083370cfc0cd45958ace065a089c11316090c9622681aa810711440414263801a015c13183250111164e21d86048167152c059458f8b123cbc11a8dac8b1308cc1188dbe8b030c5c19e81a88adf1bfc10d406f802e16fc0f081e3188e01bc1bfc34306fd15667f9836706ed154e2098204849f0e041278b008a9b13cc2a4c44703550fa634983e90a8f12f41df42718df609c432a416b83d205aa29fc23116bd14f673182351ae9148e28583fe8a1f1e643b081508a0b09d412d44e1846236d2143c2870c1d135e26b87a8899b0bac09b414f82ae053a265c2310371074e0e987810221121e29f832920f90e2e1c580710779117e222840f87be0e6a1e5c55d073611141bd43b18c2e122416643a789ca130a1d2c5f314950b361d28472834f0a7414c871d062e06a20c0c59d0b3613041668181034e0d24095405d80ba15321d2c05d17c50dfe02e8a8080ff017403f437b80ba2f5a09cc05d027101c602e807086f30174612437580ba1c021b7c05d0ab10d9e02e8c2081bf017406f435d80ba30121adc05d1af50d6602e86a686ab0174528434f80ba2932198c05d081d0cae02e8a5e864301742ca42c780ba3ffa15ac05d0aa508ee02e823a854b0174266427f80ba2aa2130c05d074d090602e8ba8847f0174642423980ba152210dc05d1731084602e8546840b0174291403380ba00ca0f9c05d0a1d07c602e83a4835b01741bf41ab80ba0dea0d4c05d06a9069e5e88a4b164d04f6206813d02b300141fe413d879a1034578839a822b017402d83b918421002053cb8d0d620454053408381064032093c12702070b9409e41018b7a40ba05bc5b72061025e2cd83b1073501e62d987aa80bb040405b8097035a) (ReplayFast.packedGroup 6 0xe0c7b28e711e860a84429828b11b103c603680230b6619242c480ef0b5e03c47b08f65069e39c2078c06d004616cc324812d0b1203dc2d7815501e239d40ef85ef1f6d03c63b9908701e23dd20aac06d004616cc324812d0b1203dc2d78fbf03be055477a8ef9069f17bc3b741df804601b42c4859b1cea399c6bc85ef03ea2e7c1258fe703be07820aacfbf0e6201b401185b30c9204b42c480eb0b5e166c00481471eea38846e18f490bde07d40ab8853049601a416080c113d9051e150834308f63f246df40f7804616cc03686490b1204b4506802300da0e0c07b412d80aa013c6ce40f781de3d8a052ca591df5008e0528e59014a16bc78c8023046617bc07b83830edd03de05280ef1e05029607b80ef01d63b2407780f70ea638ac077802301ee1c2420d812d0ea603ac2cd80a502e62efc1258e8303ca0a840c98742825b16bc3ec40f7804616bc2d580f706863e7c2d780eb004603dc1a187530e12106c76c83831c8608cc02a8a0d0b5e166c052824b1eb21c4c0f0877710c103de2d58e870b3603dc68d8fe507a60eec2ae8023046603bc003865501d604b453685b30b36001c3a9834f0e9e06541cc81730826090c51e412d8b5e3a3c01182330bde03dc68d83d30b363f942488383000e15b43b38b9f08f21de440c8399080617fc30085c90c5e06ca07bc0550706008c11985ab0b36213438987770f322a140da81f5107e39a2011ce890b3616bc01180f71aa204b47d140f781de3e2a011c0ef01d616bc2d58813028e3e147c68ec703de0a840978b5d0ee21ddc3938749004603dc060815502ae174c6e54147902603ac2d785ab0b3e166c1c181471f3a3b540f7812f00aa1da438988710e4e1ddc14f8029004621ac81383c1018208bc6ec83bd0e82124414b82b3134d051e1c1881301d616ac150847b028e15fc3878ece828f204c0f78146902703bc2d58a351e1629ac4338f00825b3f94248812c901f0a0c4f64187830e203c56c862f15d9203e316862b15b5061e5618ac10c522afa052c45f030e0292096c47b05422a6440787db03ce1d1409684d4901f2d7442c8a988aef104c2bb4803879e293a3ecc0ef1f250bbe1778cc88aff01442bf432986523a023e8cb8518960eea3a7c06d1cee1d4c6f8457f8b5601b47b587531c65118e4368462868717bc1a143458b3615fa1a1c47b05420154119908706861ddc3b987491f7e03f40a4822a828f0a845ae87770e923ff423d846301fa051c6d14193851622f41a281928e83001c00488288e1f40443a380fa8e13166c1dd859d0b3600241df840104c20ff236ac5e516a6177a1a9cb550bbd0c16182835312de006c4db46ad8a0e06aa173c6470c9a13bc1734593858a14a62c0829c86df13b41b74409887614a42fd80670b2620ac3e884088d3309dc0ea820e8d030a6c19d81b08cff16fc0088fe507a619541ee83ba8cab09bc543456783de06da2a8c0110e8114fe027853e8717166c1c5453d80b21d3a287c0550a1d131627986d483870b8c0e140d18a8a034208ac42d022901ee162807a827316cc09c445f8bde203a227c01110590d0e23d8342889b16ac33f42ff8c460bfa21cc5bd1025037e2d980de805f11340174421891219521e1c6210e110cce0078a8e861b00545e542d18b5a2a7215bc31d0d590a8e2b38b3084e319f42af8678839f115401d8b4a8143238445c8099014221f434788d6831706a411d820700f104fe31182ff1625042e1c1870e81f32dd4005804100b22cd204fc007013b16dc22f4025800e002405f80b9004a21a458c409589d206aa00cc7e50706000c3ee8fc1093a27343a68459003205c4088810b025e025404e804f1aee35f404f82b90b6a361204fc2b301fe01b41d080071aee0eac15c83c11b0a187c1a68681098a15841bd409d812a1f743a6849d003205c4085812f0fca0e0c0018fc1139a1f6c7f380070f46008404e8359009e35d429e81b4813b013c6be40958fba12747e083ab00da001c1e08bca803312743ee8fc112da006202fc45501c5009600486991635006601281cf00be1f941c180030546001c036839b0032002404a80bf0172114458c409580da001c04f405f8fca0e0c00187dd093a03fc3ed87450e9a1c9c0368459000e0024097810d02160acc199880307820e741cd82a308f203e407d813f05a20c3404e81e303ce008c060809500be02e46ae409d827e067c7e089cd0e4e00242dc8d71075a02742a8818b164a09c401180c100be02e46b242718032079c00f827103ba0adc58c8b8b13010ade227845113010a8e03680071795073e3ee8fc11355027e029804f126100963ee8fc10ff6106c3f28383000612743ed87450fba1d347e0806d000e00941d583c107860e7423c82a3056e027c210812f01f2042c2a8813f15a1027e7d8874d013a027c0858021039d10863ee849d1f820eac1e0893285473ec43a6810d00420742012c7e50706000c24e8e6d0fba1d34393812f021a042c2a8809d054610841e1843900490a8e19987db0e8a1f747e0806d000e1f64151818b027e03e423c897092671f941c1801900da3fec003839b001237a405f80b904f211445e580e892632f2c6ac492f846e2a12412c825046208cc6b342a5854a0102496c4e708aa06aa256c4ad0355215e42b8d12854b06ac27580e501c60a0c152492b86da)) (q (ReplayFast.packedGroup 6 0x17cc208852307f200141d783dc82db02c42c183310be61d5428585850af20e0c09a80010a121acc35d8c7b06821f2442785bb0982169c0cd802302da0de429c8535000a0fe459483af17a208e412182eb01f2152471586150cb705cc78146159d961c3472782a11d5515261c187431182227c45c80671b9505b620880b10be6142c0b64509816217cc285853b0a6e05b629183f9075e1e02058c16d098618842a485090be602c43594549898618840b6813515c6144c261453d8e323bc2261c38107063d8a1d3c39f04c20e721a6cfcf1ce10d0e1f081aa82db04d41c183810b2e124436e855f06860d347b083a71eca3d9c2618caf019a13a4795853d0b563d7c342865b121a20ec41b87c31fce15241cc8403082605b46dd454987020e0c00a8dbb144239c229ec3810706033479580011fe60e5c6dd8403046e39c451087770e6a140e7e78ef088d3001c011839c869b0d3423487ea8977055c44f434d8c420d0c2af81350be6144c19083c30ebe1e3c00284e518720d34250c7d5090a209c2a4839a869b166c1a685b30702090c2c788e702863bec51686931de623ac3428ef88287052c0a188db166622821a6c3810b66090c2c788b88687186c339866f1592008c574866f159216cc3378ac900460e0c1c083431e5612ec3af878f1d520d3476f82430b1e383c0b988b886872b24011838307023d8c00083810b2e144c3af858f03721dcc4bd8502826b16bc2f983430abe18541c183810b4e19bc37a853d026a36ec25084c2826b14f42f986150b4e0d0c2af813d076604d433b47eb8a2633aa3f4c0ef0ebd1c660b4824302ae22821a1c3430deb17cc28986cf89ee10841ae85748c4f16bc29ec0150a790d0e1c0838306863d8a250c381070616bc7b0859709ce13a427283970c8a192c06684030d7e0a7c38c8f2a8687128458e8135826a0ed41e441358be61fa425784eb09ca13a4273857b0b1618543138b870b5e2a443c08645072e25f456a813505bf1a5c0748b1906ca2c2a09ac0cd04260e0c12e86f5068638ac1c18bbf0fee228c47f830511ee0b7c09a44a18d9e12fc2aa84bd070612442d785f309421e1c7ca8e2b1d923c0c0e98f4c8ad33e147138dc91a8a21942b441d38572074a3ecc5f30fb21af2367c7d50d9d1fa62db8a968fab10443ea46cf8c2a17cc3f483f90d66109436781aa8fd317cc3ecc50b027a06aa0a9c2fb0f3a41040a940618fb2018403188de8fb322a403288a08f9312dc42747af8aaa15741fc468980b61a223c8c631035505661cb839f088e05623c6c15711451dbe44d869f113900b628c802c8eab31d429787868ea710b43aa840d0ea60ee23b4c56d143e093a3b2c49f054211ec4198a988ea712bc0d543d98b6e3fe41ec83bc843b40ac5cf821d10211d3e24883830fd10c5e14e831705311ab628686ac8e8722e446485fd11811c3668f8eb51d8e3aac128870c8bb3014c2ec474183da1732386c1e90e190c961dd83bf097e0c92386c5ef046628bc0d943d987b206aa0fcc2510f5d07de0fb81f9035108fe07582c3047d098e06a82628b27187c00485928df31bec37b86f917251b4630a86d10c8d05de1ce817707351c263d18a1f18a1074e0b9825103a51c06077878e8dc3008c2cf859d0dc2184c38084748dc3008c2cf8bc68c27198c27681aa836708cc0d9445d84661c321b8ca010f4d0a6e2778306807f129415e85470046167c2cd8085167a07ec007803f05360aa403f87648537271c3c2829a84f32d640db411d83d60dc2062c56708ba2732054c1ef023902160118084807f2cf40fd8005008a00fc05482790c2500c607780c5064600c234cc49b0f4e3ff46634563959e158c1df464988f6042a317c49b128d15fe24e81108aef092c33d454785861292294c015082e0e62252c0230b3e166c1a2c52905310bae27882eb160a1b841b1836b06890cde275884481a317dc06886a30f920cda1d1c54b0746134c252434f85c61a621a2cb4f06010d0e22880e285df0d94407416380a609440b14291809e1c520d3c59b058a02bc011859f034e0ba414c41df80622d3c15e81a88327008c003800908263fcc1868193022e1b3404b8c7f079a10b42158ad70355064e01182b50b420fd43c640f7804600247f9830d16d6198c27680f1885e06aa036c8030046001c00483bb0a8e08440d58afd07f5008e07880230b663b8c03680ef0b66008c79c406d870627ec07b806c82ab0e0c3f5406d8b6601b401180ef1e5603c40aa85b300da008c004859d0b5e3ccc72f80ef1e5603c43fa83fe82ab008c2d9806d07063b7c2098dad009a1c52078c5ef01e1051e177813681ef008c2d98a6481e316cc79e80238b5e01b401180f100a603bc07b8e751eea3d841c1847b028e368c3ca87770e8a15da07bc0ef01d603c402980230b5e01b42f780f702aa3be47608f651e920e0c1a282b3058a2dec5794155804601b473b823301de03c4029802300da0a840aa82911de1055615080f70bde08cc07780eb01e2014c049802300da0d0c7a18ebb068a05cc0c98fd081ef17bc11980f1004616bc2d5806d04a2282c3c987911f623f9c5b18f6f210e39ca078c0f101ed051e011806d0b12214207bc0230b5e16ac2d9806d1ede39cc07786491de6051c7af40f181ee008c2d785b300da166c07786490b12090c09680f10b2e) (ReplayFast.packedGroup 6 0x10d426c864f078d06663c08375030f16841dd415d89d200dc1c1860b0811019e066803707060e042ae80670faa13a40ae8f2b076a0cc43e885091e6905762ae87d509d205742098403006e0e0c0c38199076a1f44204c5091f0d06661c183810b2e36ec7af82370a12180c509873b11ba172c475418789d200dc1c18381092e0ed47b1415d806e0e0c1c08f61076a0cc43e885091f09019e1f7818680c30e042cb822f142614247b88f6b1ce63dbc79686c10ced00de01b806702ba01840c3c3ed07d61bb200ec3810486163c0c388dd10fa224400e8d4080c300dc033855d03320de403084e703e21ab4318437989ca1aba030c2db0332019c2ae803706d204d41c08469073218dc1cb8fef0952005428385af0b5601d462f81690d92090c2c788ed11c621f4475862900c2370a0ccc067006e0da421384470896111416d81990a523fbc2e6419980ce111422382db0892112c213858502ba00dc1b481350702122423383790da61674186839b0486163c00888ed11be21f447485f71b7e34f40618e1c82bb019c2ae803706d204d41c0805900b613dc1fb83ef142a18c40f886d305b618dc121858f09ca23b446f887d035605a4030844908ba36fa033c135006e019c2c5857b09ce13940ae81990b5e1b242ce8b6b019a0da41c0826d8486163c120c14b11d9066601b80670b1615ec27384e502ba03342558369074e1564002801100ea0b7c2e6415d88d211d42d2859f080200141bd4067806e019c206884502ba1224675415d806e019c3ea855f081a2114208841306d204d436983811efe3dcc6e0814b046a24a449088ed0d4a0a14483414b9efe03467b986c11ef5019e01b8369026a129c25785a50482108455a811707f61214002805b0da60e6c0e78169067e2c7c03381ab0ac212d4068824303760a1416b40d182960184068888a82970e046df8d610e3612dc6c640d190fa220c43b826d0811019e01b842106220cfc1fd805b039e045c1b484330afa0f842e681af01a215ac0a5826d0bda220c446887700ce418a0a5c6f9122a247448789251116225c49188b10a8a17f4271815c81a300dc1b4811707f6016c1c0827d048a0a141b0819901a2231444540d18bda21e44408883110a223443b8889029603422f6c381118915ae1c0856a8b9b0e04121858f0ad7231443e4241894e00dc1b483810aaa119c28382411fe60e5c121858f02d212fe49688df114221f40318dc0895f0fe41fe8467000a0e9a253c03706d204d41c0859d0b5e16ac2d98b6b07f20ff436486a90486163c23386ad000a237c47188ed11d60e6431484531eea11762fb88e886d30da425884a70faa10941d786eb0d5a18da1b4c4b1094e1f5415d85a1150e12c425387d50dd61ab430242bb827a1ab41fc403789861c3401b42498492372c1188f36849308d44534037806e0e0c09a8f9705f63c0a01bc383026a00dc7cb419596c2235a070c3cd081a0b6a01bc4c303ce00041c1859704920384063819508ba00dc11a8dae818f155412084e506ce1f541e682da806f079c22e824901c213e4261803700020e0c2cb822b0f2e19d42f6871f018e0da41b385bb150d031e26180370706090454882431d5634c40638e61025e2242124c3830986079c0008597084a08e40ca845d1e7106566e5856b1e6d03861c184c3006e04d415d83fb07f21a8402d85a107761ae40ca80e1078209247638dcb1a8e38a47808173018621e2124c1e70002165c193823504561e4c39387c1095e09242e644af8706389c60b8d44864f0e0c6e642bb8706130c09a8403082210342568b4905760a141938f8b046a3732193c0010b2e08ac81683830b2e23bc473869f0c023e2a15dc383120a242434f8f8b1b9a241c11a82f911b50a1613e882e84e71cd41a640c985f63bc201bc38107063d8c064803700b604d425784bf085a1f5435c86a107fa0fec109859d002e334a064c03700b6130c25784c1097e10b42df8a3b0faa1ae454383fb0b3a16940d583670a6229f440d8272806f130c38683831b9a0e0c09a84af098212fc3ea828501923e2c01b824907a61b3416d85af1e72185462f8233048623aa124c3831f16038430688830bf617dc43e888d04fa0aec193881b049100de1c1803701c2222c306ce2b0186352201bc90f00220f4c3508fef142a00dc29c860d11151c360c986f5802a244a064c4c10b6e03242268a448dbb004c489445d8002165c22e460d80c622c2142c285067e2a7c541860c883f0e0420f46858d821a1229dc5af0c2e29f429d853108411a16061888c8cef0a8439e467382ae22d225dc173097519be1288bbc8a131424491890d0b92234a284c509119e171446845098b96171c48544b782e61d0a176c173118621e404d88ba83370bb4521416d91d223ac2e388ca826b02c409a85f302da066c31084b1096e144c571884f1561066e058816d0bd214242f9813d095a04d40cd83310cb70e0c30acf951f261a147c345e98be604f402d8787085a292c63a85e9022a15545b5859b0ea62a4416f4509826a02c42f9816d03360e0c09e85090356158425f88c71c56196c7644509816217cc09a816d0336139c27284eb095e11a43c0889907063b240058e83002204bc6a444ad897a12b2198c5b707a216ac1a9419b827a13a40d5855d097a1ae462f416d816205b42cf850b0b0a))) (q (q (ReplayFast.packedGroup 6 0xc2422486eb00e20b1c216819b1f2d02862d1864b04c21912045c10f032d0076045801d014203f41c283b8820b0e0c6e68e2b1e063b24306810485db120c35640fd8142022c00e821105da143407e42ed803a022c20980a104220ee41e983870712057405b832f08060bb20aec2dd0ab60572176c3830ad20b961c185971f1637347158d491e9a08d40f685d485bb1e1c151c5a115ed084610883b8850f39d473e86c11cf109ce1c088e71142236c47681490d463bf2130c3230db1041e18f824481430074050840d01a7034c356821481fb11c423780090b4a1002069c483060d0286209838307023d846dd8235014103260ab850e814302841c083831ec2103420984030b2e034c07e85af020e1cc439a8773103a180435f8261058e14440648f6884c318641c183810c9a11f414f81b91e55041e1c18381082639c42018dbb0002140a07ec38107063d94201808b08263d8405080d305ea36ec208801d0002165c77882fb1ed214443ea80fd0c0209cc40e40fd87060e047788dbb0002041c23c84ef1ce205a40ab8fcf11661ccc315874701f9041e1c183811de209845bc86df08d203ac1f281071d7509861c083831ec21b0c2678dbb053e098461682a9198639c40ab88ab0c5222ca130c381070636ec6518c9f1ec200042cb8f2b048606e447088e50eee1dcc2a587350f8601ac2ff8443083d034e1c083831b7600042cb822b0f321cd41a68ef081430e041c18ef107020e0c7b084131b7608d4201800101423da4069813a8143100c045841307020e0c7b08dbb046a103400085970be62b54002800900b6028411580d384e61e62050c383070238647b08dbb046a0bd43118b790d7a1aec61c876d01420174121408b8826034c2bc808b07d60074130816907060e047b18dc11cee3bdc0b08bbb02ae1b4c0a588b484c3104c069842f0aca15e4045838307023d8c6e08e771c3e03b40b48ef709763afa0cfc3811c4a38746b08e031c42055c36088b482c3122430b846e81a7022c00e83eb082610443ea80d30985041e1c183811a7239c409780ff1b763bc40b48157115a227c4478107026e0b94452410582e621e2069c16109060f942a684f508e2041423780ed0c3a185c36980d281e7371c0ab8efc81a705a41c086e901e63e0c6e38e7d01a63bf2079c1690702067c130828701e6370473b81571ded0a1e6a1812f1cf509861c08ebe833f1dbc44a40d382ae03ca045c3eb0116007410a408b8856007404582110625022e21587d50b06022c34d842d08560fbc222801d0826084453480d301c60624066848b0da6066e1c18f8b1a923e4c6e686851c55034e807846909e2135450a80ca811710b421583ef07d6111400e841304221f5418981610116034c066900f033329a40c4c3831f0e05b610980e3070635247a68dcd1c56030c0f6887a81a7022c1f783930015022e00e83eb085608443ea816108220fb4234808b077a122c2d1816d15c61bc41b0834101a505b61c18f9682c3120c234847081e722b445b8653116502f61c182a30de22f6c1a388bb11f6228c47c818911e10076206801d04c20c6c206801d09ce1f542b0841103e202f41e883e7082600dc09a840307060e047b08d391ed236ec0b08ef102761e6439a851f12ee030470c805b017102f605e84c3003a098418d40bd86d2007427380bd097a1f5205ec3831f0e03cc1c1860b003a139c3ea85610a820ecc1d78411064a09842098385070e2a441c48037026a066437c80bd02c205b412181c9099a196c49388c7122e248c48f891b1132147421b84dd033e107a0ccc38305f201e4124816c817b0e141c380bc82c308bc0a1c079049103ce00e84e70faa0ecc1d78411070a0e1c548813507d21e241b586d9017b186453e401d882603cc00e853509ca06ac2b0855f07220e4c1ee8367006e04d41c0814302c215d425984b50da61f4c0338bff038e41e4509851b017a142470d8ebd05da3bca0b0c4c3028700741c883930a6a03cc27281ab0ac2100c01b83830dd612b4305814309aa0bcc20441438c16139437583dd0286038c0aec02516e9050e1c18b87006e11042b48509066a311c1218249119623742e488e881e700741c8839307ba2a0c209801d0a6a13940d5855f07220e4c1b3813507060e040798f691ec236ec11a81430486239c477869f0d4a23b446d831d0db1050e01b8bff038e072412283730502178c2f385b50c7a290a079c5610abe14d41c98391006e04d42ba84b30da6019c5ff81c7039209140cd82810bcd019e1c082430b1e239c45c88ed11de050c34f8efc80c3090c465401d80ce03342018037026a104c208815d06d200740cc86ad066e13a40b0839d02d216bc03080f282c3057403381990d5a13a4234855509520cdc2368413082200741b480cd080600dc09a839502d203cc17c8a7d00c103ce1c0858f0702238446588e311ba23ac44888a1086a0b742e5802101e605820ccc46908ea16942cf8401000a0e7200ec36908d2416c002801d0d5a0dd42d28474803b02442d58469019a00dc09a84e909d6125c2f385a3050e183c1b68373015a1914158801c82bb019c066815d0d720e041c18f2b1ec2104c6dd82371ce2104429e415d8822104c03380cd006e0e0c1c0815d0faa21142a082430332328c64f8f2b1ebe163c47088cb11ce238c46e81ef0a32) (ReplayFast.packedGroup 6 0x26428b85830a6e14e40588b21003a0e0c66f86a7011215247148f01046e05cc0938ec68163009c00e838311ea240447c88fb1146150c28083150fde216c36585fd01122c0c46b4099803a025c1ad4063803a065c0314089804e00740b686a704e5019e1c1852120c9018e031806706fe019c031801d0c0a143440d80fd01620e040b482430b1e02241fe84f70da60902044c01d070216742d28aa5097e0e5a033c063003a03f4033861103e218da033c0b1003a018c07e82a30da6206c1c083f7049a00541364063816200741c0848509121b4c03382ed013209fc1fb8449089602240b482430b1e05b446f88a110fa018c6df4089802a022204cc06705da007404c805b0166005406b80888167019c1768099012610cc233846b0162121424486d302d2052c00e838105b6090c2c788dd11be228447088e511da134c05985270342152c37b87d682970e345ba4107867a24ac180409980ce0264058848509121b4c176801d05b6115400b80f307c2041c2f6888c820f0e040a540f380b2022204cc06708ce0bb428684f909121214058801d0132026e00a8260813310cc3698027003a0e0c1c081690486163c46b88df1142238447288ed1642149c0d086f7050e22e40cf80f3013221f422b845502da237477a81530745019e058848509121b4c00e838105620fec1bb83f9000a002402d81690b3a169423b8067020e090c04d4107806e009c1c080790d4e052c480406788ee00dc24284890da632540338c4700f22ffc08383650601019e01383810486163c0ca8066856302c400e8483090a03c415882150aba0aec0f882db06f2112c24486d3174a2ed42e9806685770d0437742b189121214013801d07020b5c17b821505c210fc18580370aba0de40f8844908960b6c28485e7008e0ac469d86b106090a8e2d7848908fe07c41cb416d803a05b415185f90bfa243a151c01d122217ec492427391ea24042fb88fc84c3016413082ed0112115422582fd073509862418485042a0dd41bb81f104a716741cd424d87320e7c22386e0830f0f7c1cb40f1884e03c20b6c01d11da117446f412981ee407a08bce151a1a07b4713410f802e29a410940a3800a061c1fe409b8b1e09ca030c5790af6123a013c0a3004e092c1c183811ec634fc0588061021e1214244814b0da6045c176844708aa2464446809b18ce387a08bc3811cee0e0c7b1801d042a07c408b816d1b81043e1c08d3f00c20e0c7b1810f003a03f440d85af08fe108427b8ff30aaa07c449680bb0b99043e1c0801d07063d8c07e80b102961b4c1c0801d10363cc403083831ec60c1c675803709ce235435681ef07be3db2030c38307023d8c058801d00c218dc1cb83990a0e16bc00a8ef702d21b4c0a58dc10ce639da030c381003a0b6c79883831ec602c423c84891cee043c00a8dc107023dec1508f7302960182087c38107063d8c2448f7b003a0b6c7988e77054211e41cd814b0b5618d47b688350ef2159a068c00700460e6a058c01d01620d7c0048bba8147009c00e8383070200440878f63156e3dec05182db1fde0e6c7988479004639dc77b8b5d05421ddc3ba87490fc63fb431a8dc10ebe052a051c381002200741c18f63156e028c1f086ad0252209c08b86051efe370424280d10da639dc0b6c1690ce63bda094c381003a0e0c7b186ad0c6207c410a410f803a004401383830702043c2cd85a10b460e6c1cf84ed07c23d8c24286ad03560ffc3d7800908ed043e0f3801d092a009c1258383070207847b18f6d1e8e028c0f58f3105b6206c1f084850d5a06ac1288e1f00b610bc1fd40fd8a0e18c2051c48310e501862fa8a20804f0074013806100eb0f3c3668fef0b3631fa030c383003a009c1e7824b04c2018418982f2804f09840b6824b01fa043c15182f9079a0f0400e823705ca00041c18af71982352471582bb065e078420d842b0e1a079c58f807503563a0c6e6824d04a6145c3068883110e222c013887508761ca4393872b025e12643b888171d92028c81385cf0592153c79c8129060607da15dc38304c205b417c8af705750be600e83830b7e0bce09582bb977e38aa151c01d046e0b9416d8313042614241518397077a0ee42dd86930856109416342a38b360ef211bc6cd0b363f920b6c0fd04c20b94087801d006e05b436683d309aa16bc187850882db092c01b867b01fa0984172810f02da01841d7801d0e1a0a8c1fd416d82da018600e82db006e19ec07e82e507061c347c58f4d1a923ce46e6823703da01820b6c2f30982155401b867b01fa0b9400e83cd075e0aec1b381ab074e206c20c800505be05b2179c55501fa0b9400e82f3079a0aec1b381ab10361064064c4f9026a0e0c7418f971e723734781823101910bce2aa8037003a142462f85af072e0b1c09e8425030d0b961c18f868577008c01b867b01fa0e0c1c7800b1f0e0164151c05b05c9098600e8197832e120c1e784690e160e5a0cbc197027a0aec356842b0f21065e1b485a10b3a16945528483090a065c1e68862832f16841de410f81fa043c1b4819718962e141db41978b4204f4305412b854631d2093c1270255043e07e801d021e31d42d087d0821f0e0c1258e2b021e2efc19785bf006e0782087cc4b01fb00741c185ab092a0f442db83970736005435c8a6918fe157409a80371f5a)) (q (ReplayFast.packedGroup 6 0x412182c0eb0209057e310815e83ff09540ff406781d6188c161806710910c0e17a87ff05ad0a86150829885fb20c40ca42f98092009a179c779033d0bb615d8d2a85d3067c172c79b14050b8e396802885c31e6c0cf42db82f61e0a16ac19b1fce1d6a10ec23303a905fe14f817e8003000410e42d380021aaa164c0010d0d0a460008290823b000408e42bb80021632158c0010e090a8e000872082c700040b1429980023f52143c0010e1d0a0e000883c84ff0004332427380022022138c0010e9509b6000853e829f00040a7426580023ed2130c0011b9d09760008a0e828300040a0425380022bca127c00113f509060008a0c847b00041be423980023f4211bc001146108b60008ffa819f0004067421380022aba107c00115550756000885e839f000438341a580021e520d1c0011fc106860009010833f00043b3419d80023fa20cdc001173d0666000880a832f00042cc4195800240a2001c001000506260008846830b126c3f0418180223f941e983cb0775054e00087670ef207a413c815282f70004389416d853e1a2a0afc4b9081603b426b40b783d602da0a9c1e9016d052e252900682872f4430f81bf047904d61e2824e82571cdc16d4127858a187c2de81a70e72036433f810104320dac17482f1033a0a5a084c1090fb5045e2de867904e21b5c0f2410f89361da2082c61f058a0d12081c00113f1038e00080cf0d82100c524863481c316ec00383bd0caa12f41bd40c987a218e2063cbcd160102f624d83c5179a273205bc0010f3d02ce2d68722815302a44a480c4816307ec5fa884b03b9028e27b8bb6813b00043194099802e027204ac69d06760b5a046c0110a22142c0448fef08d20fca044c3e5068501e61e0818c80cf160414c406589e213b4020406385aa010202fc23105a500de24d8479021500b62aa8094804f000438a401d8da61b242428cea80370c6481f400180c6130c00e8001025631d4216805b006e16841fd83bb0aaa139c00d844101760d24013802d035614cc569808d0e721412016c01d000204ac031842d18ea16841dd805b026a2b32013c001085a016c00e812b07f6018c06380c880370074000812b085a31d42d083bb006e018c22a870d0d42403458c806680030074010802d00021c340714001805a000402f8037065e02dc10985b3004e168415a801a804f00dc1df401b803a00041c1805f006e0cbc12e8027016e00b410982db103623e400d88f110fe008403185a10b760fe41b789030cb218346f0405f80361ce403c825d0e1a018c12180668003017c016801b14d2019404485bf17a202bc000809784320d8c5944001803a0084215805f01120c4c1e781ab005a1c34000806310360b1c29b819a8113017c534802d00ca1c34215801d0042009c0878213012e0b6c40d827f04ba0cfc1ad82c70a6e23ec47a887f11f2145c58f83110df202242a1843d080a224c3e681a280cb006c39c807900be29a4016801d0042018c386818880bf00b400d801d00420e0c0318027006e1c341d782390e7206247d6833119be2c0c3d088f510fe0c1446b806519f500b600e80110d4208dc04b803701620612000c38300c600047cb401b803a007c00d4021879a109409e80a304a5007e00886cd0d420f4c11b8023084a10fc07c401b80c6007c2df80990e1a038c00d81d500de2cb47d6802d0706008443d8f8703de3ce2016c3831a9100861c18327018638aa00dc01f0b7e026438680e3005a00042b1838300c6009c4f7801b120621fc1898a6911f238ac6a480c30f12374432988fe803f007401082db0b66097400d801f0b420ad402f80bd00f1008612e8063004e0e0c00d801f0b3616842db82b5027a084c07188cd10fe045c06b80c31b6607b46e4401b8706018c01380370e1a266c46688931a92006c010887f00be23ca016c38300c6009c2dd82c5016602f403c870d04ba090c016401f816602f403c818501c2097400f40e180c6005404c8198803f02cc013887f017a233403c81850706018c00e8abb01ae007c00d88f311260f3c08140d79a6a35140f58d3080f306141c18063004e007400b881b00f203846238abb04ba284c19a9021119a21fc47e88ff1126171c00d8d44817b0004013801d006e057c171823711ea21fc087843d1576085c109826504fa06bc40d897f11ae18240329063120102ce00e80b1006e0b8c0e78283046e0b6c10740b18e1a0264031868f0d8a019a04cc425150d019e0138383005b050c46b4001803a17cc09a809900020ff400283bf0b360e7a000c425013204d434d838300c6009c00e80010b2e206c11b8a690e1a038c625818906260f3c2ab824301620bd4124822d11c6237c47488e511ce21f43cc86fb088613442a181a50ec2019c01640b1813200742f98135046e1c34534842500c6206c0c48313079e155c1ff8005073e167c38885bf0792038c215869b004e1f6435d8c39065202f40c0810480cf0e0c29080670f621c5c3e787ef080e14048004099803a04d42f9809907fa10942158613062609740318135003a17cc04c83fd0cc6109421580270c2623cc1ff855709de23fc386802707060f641ad80b11b923bfc0b4878d1cfd02c601385c50b9623f40bd88cc813304d404c852d0a220fdc1dc84ed079a06aa04cc0590012001400e81350d36018c3f684250856) (ReplayFast.packedGroup 6 0x5160d58059028a17cc28986ec828b017c01b8e0500a609440d18fbf08be3c0209fc223104d030616a8ed280bf096411b84590be6030402f40d1802a06b4186405f8be608dc20981450a22016429180d1063a04a409f8b6b0836099c0f481631c12017c70342679a1234a43378d26827f17cc2098145027e099c27c831d0e1a3bcc77c81eb08c63952137c5ef052108de11b825982523b8a120c5ef033d08f62f78188846f08dc0948623047a001c0118da50be6013c26f81a50f7e1f947f3821113d23c6c7de8f0c847b04a46d281ab0252013c118814d05d908de0d5807d025204b416a8ef4835704a46d281291c16013c0d542278bde3c4a106c04f1ab907e61e2874082e708d41744129806e015416a8f3c81a3104c0688b6e823716ec5644051809a01446af40f384962e72073c5ef0f4e035e7fe87bd0936190205cc4df044d011e2f78f3c806f011c3808037008e17cc060406b88360b6202fc2330829011e02380370046046a023c06b006e1d7c2ec805f0be6011c0bd8777017237b4713813f04ce07ac5ae8e2c817317cc11e841b16d5011e01b875f008e01ac02f80590be6035c05c8df681af1764128816b02c607345b780d6817300542098b6b04de039c0a28523017203ca089c78303f1017e02f803681cf016431d40c1802a2dac13781288173161c64e80e680d7116401b85f3002a2dac1378129006e104c2f981450a2200545b5845904de011c1d08430808308b44a34037806e1c040208dcd00d601540208da30eee37540f588bf036901ae0208037008e17cc2d58b7700b608b43178de080cb0c840118064808300dc120804080cb40540b940418e0208dc1188701009a09740d187770e6201046a4892f1f15010602d8011092a02441f3814d0806104403580c115260194020820d01e2044c05c42418be6011c01b805b009a137c31787bf1b461ddc11889e904823a1c118804d03461cc46d1877700b617cc5148fcf08062c541fe8523083603c47d08f9f0ff61ee43488ed1092214aa120c6230be6016c02684df0c5e068c3988da30eee3ef41208d55125e3e92120c04d092a100c7e78e90846f01340bd877713d23e1a0b9c5130c420d7c0b08ac4806f00dc02a85f302e608dc6b281eb0482358c28980711ab20a846b54241806e05cc02a82371aca07ac1934237846e09042f98e270a2603bc1e180711bde11e45138e36846f368c3bb89e91c6905ce01b817302c607ac6ea41738c4601540b942278fca1efc317800504232a2450f8b00830b18840b0c40d0a6a061201bc5f30c4600dc0b08fbd1c5602ae31185f30a2603bc3d480aa830b03bc0c241ab8c4605ce128817b0f061e6453982b302e5058602a8160830b144c3d48bbb00c60de20b0c2510c4605ec3c187990355018e2af8ae2806f188c02a803700c607a46d1877702c2409c6b4406380aa344c6d187830f320944539845f056605cc67f4037808e188c2f98fbd00aa084403180371ad9018e0d187311b461ddc1189023204e079c72284df0f7e368c42085f30d36126c0c2810b0c5e2c043dc84fd09f600141e084d9086a27c43418062806f00dc04842118c46368c3c1879904a206ae539845f0566375c0b9c231046e286411340f98c5a27c2055c03105fe02aa031c0431892179a023c2db0e1a011a02fc5f30639011e07c82db008e0e9402a806300be011c0b940f985b6011c2f983c9030204f419683d300223f942cf80230776002c07c842b07de0fdc3c0830f003e0e2c35986bb06820bac12c884e808f0b6c023807d8be61e1c2888755085a31d42f48210808f011c16d85b700c6015402fcda30eee017c0f589e902c635a202fc07d02c638d2023c2db00c607342f9805f00b631d421687550f0e13e4288804703560f6c3a783b880bf0b6c031832903d6017c6b482b91c79017e02f825116c61dfc7df845f1bad0ca602a85b71c6a166c366840307a616dc12881631b46068c0f387990e622a4c22f80c11ba608c403543279b461ddc192c82503690c7e82e815081ef104c34480f6863b00542098b6b028a16ac0d6839a85b7015416d424f8bde093a16dcf7305ab17bc01342b98bde0b22120c2310481034604480d0856b17bc16a416183d2058a0afc5ef043904fe2cd8759002a104c5b581ad0289018e0af806302c204fa0c7c231028105862f98161154e063c63a80ba831f07ac2018dcd009a409c11887770e6a3f3c74141618b36046e2f982b48177373402f8e2a808f10b41eb84510772110434b80bb0236063c4378046827f018c7b140718d9e0582031c51302be168c2f980ef0dda085467580050092139415c85bb0b6e102c1da83b309620fe409f80710062114432180630d3a01f415982db03a10ae628985f30dda0014051851301de1d7c67584791b823dec5138e7683b70154013415f82be05ce2d58fcc82bf05cc0ed83a502be38ac1288b630efe3efc22f8f8a82bf0e940f5851302be29e4011832b0ebe04cc248831d1c8a37ec6b482b904622d0218ec05f1bc2074c6c941db82e63d8c53c80230f1e1d7c70f805f1b8105ce7b681cd074a3e1c71a851302be29e47688023065605cc09984911f4221940ed431b9dd216fc7794319846208ac0dc82f5053e2de218ac04900050c4600880a2861705ec3cc41d584620752184c0231045049e3d58127013e)))) (q (q (q (ReplayFast.packedGroup 6 0xd601a84f908362b52049c233042501b62438a6304aa05a2017c02f00da0294595802f0012029407581f50126045c0a8c1511f15045e01780a501d6008c7788e9b1e020b540278d9f01ee104c18685a10b4a0f0408b83a91e0d024e7b48f091d9a3e4402a852504661ddc3cc8219045206d412581e716fe024a0a8c2fb00aa080a052c02f014a01b62df821f085a2bdc0128b8700da139c57f40f388f22d5c234406980aa068c39880090462055c13680f300d1029601780230402250c0f7826301ee104c7f9830d0b42169408b8479014a13fc64487df0eba3efc0a840a5814a29da131c1ef040201dc6e08ef7069a39da0f7c02f0402250c01181ef01ee104c7f9830d0b4216941e0811704c50546003800905f6015409d857102a10a5650b8ea084c711e450b8a5d0ce22b9a0f7c94300ee03ac13181ef00aa08cc10c829483df375c0f78ed2852b13fc11986990a1e37840ab8e9084c73a840f78da4840708cc1728240840300bc03b80eb0046080c5a68f791dfa3b0c02a823304323e0c52c84791fe6080210cc5bd0f4908065a68200840700bc15f8294822f0364162811703c60bc42ee820304c6086215fc023061a0f047f9847901d6285c5658ed700aa0b5214ac02f01d6378c0f78edc84b3322480b813a83df002424e81ee848f0a7c0f38d8884030a446e341d58be207520f7c04f0522000c2f58946818f0f140f780c683eb011c7954077808e3cc2017c02f00ed078680f8dc481273e64251865714ea096203bc10500ee3cc47b18b4d203e04b42c4809303320ad47df81e703ea092c22d82d880ef01dc595814783b63c0a097c85d1dfd02be02782e280ef250c0cf8077045a3c6a03bd01f029a250c0ca8fc109360eb403b841b0b420a5203bc077008e250c80f8243029a02bc2648147025e02d61488d80815f053480f82c3068a07940f180af0b4a086414a80b5057d01de03b901f169a0d02049ce751b7e3bd47bc8157069501de10084c916ea011c1238b2b0b56407c04982ed00ee3c1c7c78f990656374203bc19b1fce06647df819510723f042dc81b50372079c14f807703c20acc1258343067d091e80f814d008e090c1774201840207fc2dc901f029a0b0c837834504ae16940d48295085e02d4123434d82ae08c41a5c4ff0a1d0d061488dc0826f127c121858f033629647f38341037206d414f80f503ce26d403b82bd026d075602781d4869312740ce87c51fee18fa1a1c4a30cba06320ffc5b903fd0a8615085e285df16e40a3812f06863602097c943069212741778291025e375c11989b486930a446c9434392860a421a0cd191ce625d473a433f8b86363a14ac05b08020ff429785150ab6016c2be842f1635095628586ba830310b402d81150e1a0b7a01ec5bf05861b8c594871d007a0a52012c42d022a1c34012402f820a16fc5ba8a4b15ee10b402d85a5170e0d1427382c315a6131c12a84410aaa00bc1fd401f804204541e985f30b7e19fc1898b870b3e15740c083ef0f02007c1c58bd106962ca2110c5bf0749045608a8023029906062df83d30062403a08ac3d303022a4401081148193008435c844d019219b411041158b42045219dc417081d0cde2dc87f0864f33ac60e8214817f009c02a8326811700143e5808b017d05ce2f78172858f122c24682c701e2144456a4335809e16a20b9c04f02e50c9e0278d98808f011c1934331861a3fcc1e0868c865f015427f835686170c2c09d432b84ba08d43cc813a8653013c292432793ee3b8a187c24b03ce3292126c05904990c16182830f0bde3c92187c30f06090c8e3f28210863301340d0430f806e22ba182c1db1dc509362098015013609341bf42ff878a181a177c2911a010bb61198249203e38a2175cfe70f8d0ba612082b50f36079c2bb8350854b00441e980d31fca0eec2ae81230b160a92171c23104550a962758583054905ee118817b0eee21aa16dc2b3068909fe0ab827e84b32b940d0425584aa096433d42d98332067c7df87790ffa280a15dc6fd033d0a4e117829281a700841b480d2857310941ea8b86856317c401342a18efa17820b1c0270092002a04bc0af012e1ce20a0c1411396058a146c12f0561077e15e82c103be06a4191828c8507004c02e41a58e5e06920a1c2c5028509de24184a0824f16fc09340e180460382050c59b0141099e244853a84b309dc177406d8b7601b2012c0230049094630f86808063008c410401d806200720acc40d02b1077e82b81de847b15ec26241058b7a041211bc5bd0b2503f620880fc844b16f41824021881a0082111c1af006d08862db85db06622a7c1b98694843f10a454341f18e4a06920e9c1eb000208841128b5a801b003406a8854835b06640cd8fbf1fce0c620d5c2330479062636a84ef02ed05ae0b581e900020894110877a82d7009c15d821f02d5061617187a282c308cc0c4413f9bf237fc1418dfc82671ef44e641298d6a14c436d405f837201464068a02806f017c3f4805f0e02014401b8ee280cb188428985f30012001c011835f08020614208846f03e20e72028c05f025200dc02886210a260194004847708ea12440b0813e825304a402f80ef00be1884289840b006e11dc09984911c263abc0e98f3e825300dc798405f806e017c0948ee0828b31540d24037828a1c0401b805f1e05) (ReplayFast.packedGroup 6 0xcd202fc02f1e45007e0d7801e805f00bc0154051885e0572020ce1300563c9c01b8182806313e40cb87031f7500b630b85af091201c42d3815901fa1ab405084f3005a09aa015c01f006200ac0938076807b1e9c2518132806300c400f80408063007c023402b803e384c00f8047005600c400f80768063007c064803d012e3ce473282b31a663abc79f805314a500ae0188f30803f007c3d5802b003e02ac12685d1104a06640cd8fbf1fce01446ae813b1add01461188303015d00ae028801f00be1b94162805300563b4a028c01f00be0b1417b82f5012612443638237053e03bc06e805306420c0419e80db03ce0144789862501de094c159869d05ee0c5c14f830105320cf40f38cec80bf007c029862501de02ac02f8f1d0be20874789405f8c4a03bc126815f1f4e017c6eb4093858a0bdc10a816519b100ae34e802b05ed01d607780ab0d8e08dc190406780aa37ca02fc231061500ae14f82f500bd007e00f8e2b1412040a00fc067003e00ac2de861f058a024c06c81e503c6097c0f3833d02f60a5a015c02b00ea174400880f5032e1ef47fe818d0092403c1678211014a37fa03ac5f3005619ac0cb8b6d0092015406b8e0c805700ac2de861f058a03640f281e304be079c19e8297053e014c14c402b822e17cc07b8053004e17cc34d801101ce089c092849b0fc2278c3dc860709fa13ec05c810b1086107409782310a8e16bc25284d900ea08e476c802b01f1017e119805e80cf007c03380c7012608946fd80a50209031e1b88093858a17ac252810080cf019c72280e70205019e03380c70b5616e47e685d1003e024c0cf81970ce21de423c80cb1fe60ca46ad40938b5616e47e685d1003e01cc2d28027014a043c00a809281eb19ac17980ca818f007c335819f0ce21de423c80cb018e02943e28073004e106c2d085a506fe024e412805505b6024a065c0eb0dea20940da82470371031e6fc81351a0d01ce17c834880cf007c03385b90b563f3408b4067822e17cc033859b00a602e2033c067079201cc2f98075026e089c024834880eb17cc24d82530566052a039ced91a46031c76840318cfe151c039401f803e00c470f40738b7e0a941e9867f1fca0c24091807509d601cc06540318192049c00f8031031a00f40c380f5009e1c346b140f5807a043407a8096821b013c3868d5a81eb0acc2e881270e1a209402a80931c7e0ba46b64093893e066c0ca819d0ada024c17e8fe70e9a3fdc26d81b902220434232862d19ae03d428c876b100212020c6c5d1004d061e2df870d054900c60c3804900aa00c4027800b002a35720c3ce3d0cd6188c018821c82f70a7c17581b681930ae42df85ab0d720f4409380c9024608f41a9401f803e045a01ec0eb0079007e2f986230ae6040c4eb85ef00a6207c386801f024a05ec6a84183915e040a0b4c49d198d05862f885ef1bb904962f78dd680c71214289812500c609da0a4c055041904f62f785f11f5104de1138026825f000c2cd85bd025e039c013412f8f7e0c8a08bc20f1286067a07bc0c50de9030e2d784891fe5012e02580c281e700541d840c381860512068c2331ee5025e2df809717a10316011800916d6104c06883fe806316fc0118007001217cc09e8355085600c430987f2808b013c6d5404181a63cc201ac3f1030e1ab2017c02f044200d47b18041006a01140fa408995d60a5a022c0eb004600bc31185f31f9a04042dc8d710be6001c00480f702ea0924121806d1f2a17cc07b860b14ce008c003800909462b744f980f30bde031404481970ef21ef40c1818d08360f0456a846902ee144427784f105be2b7c02285c503ce409c6e440f394723c040ab8dca818b008c0038009058e11a41cf83c1184e100c1d586bf0f6e20640a44041806a07d4020814d01121de4116812e811309047c54041805e17cc0b440358082008c01780350b7a3f3201ac0351efa00d440f804100ee00bc0e680c50336065c3978fe71ffa03cc24f8b1108ca11e427c8023001217cc7e68b1515aa100c217811701ee11a4208858f011221ac69f41179ed639cc18d823300aa03dc7e78dbc81e703ac75f40c5822e0102049c65f10720652020c035103e041403b802f1dee015402084c9103e17cc0b48ef700aa01040d68b75020a407c0a681e1026e3632020c623109209a417a829f018900d60b0804100ee00bc01a8023001217cc08080e706922c8a01ac0eb0046001c004802f1f9a024c01a85ef14563e6c7d187651da500d624d856d032a065c23c8fc11ffa0e7423283c10069024e2f986510046001c00480f702ea090c163839f073a100c1e08c270d7e024c2f78227140a3b4a049c0090692024c5358d91046203ca0b0c041022f00bc0118b7c818b066c1328fe70189010603b8041005d031618781b6808304142f9805b0082039c06280e706923b6a073c5ef1f4903163118269053e04140b08f1700aa06b480f8dda808317cc0b4805b093603140738041044d039e24d805b0692039c0a6811682d3041431185b903fe077c1a240c58936016c2f9862300ce09a42dc829f01ce3e6c062814d1aa101461198051036505261198600822f3a7c7678d2100aa0bfa079c0550046001c004849b0ce206640cb84791f7e3ff4234839f045611941ae8411029205a44f940a5893a065c2b687bd01e5)) (q (ReplayFast.packedGroup 6 0x15c0818e1f0022001c01180ef01d6065c5b687bd1ffa176438480668023000c020822300c200445b6816303a6104c71d8495063a038468b40118092018c2d185a50c320c740cd8fe70b56000c0208825150a2acc008849507ce062404840638092000c02081d502a6018c6b38a711a21018e0018041056a35a453880a08093012430f8619032e3ff40318e271bde38e48258e3680c7000c02081d316d9012602480030082066c7f38e3303d609e405b40498006010410e82b50092403c3ab406180c2000c02082231c8d01860018625008207541268d6880af0184031805700d23bdc03580d1019501ae1118f7e80d301ac075807d00aa08b43f2806902d20302034c0eb04463b7402a822300461e2c3f383c108360c3404180691d25020e1118de280fb01ac0758b6d009e074c0528b811b0e29c40b58d1c80d73c0c0a882231f2d0196170822880c7018480f814d00c60a440324063943605340318d0080cb33e40f482b51b7d018e0f482b51bad015e0778061000600dc0a68625049a054c02b8d0080c3000c03b405782a607546ab40458c3a0bdc16b8669055602b43224043853e11e4094403b809a069480140218b66018a001c003004200e615685b10be6188c313897f188e050c5cd810b0111008601d8003026e07342d980f91f9a00e402180210b8100e600185b31f9a03e401c85b700fa011411385ef024a19ac12e806b02263e6a022c0170b66050402b4039802e020c00185b301f200ec2f980390282018400b85b302c100e640f85ef1f4a00e4789403b800603e4032800301ea011400785b3024e11e409b80f90042020c01d881f044e04942c8810d02fe1fe201dc291026e000c07c80210b66003c6e0803b01ba016c7eb8d928107000c09b80f914120392035cd2b1aa2093c6894045800603e40228065945602d2022c0030b66046c07a804501f2188c2f980b300ca207c09282270bde013c1308fa31aa23e6c3e0815503da0f1417f81f90a8613ec0a284930261019600185b3002e03e40a0811b02c201860758b7500af05240134045826e282409b85b3002e01140a08e2a808b04dc2d9800301f2046c00b81591f9a188c2f980b300b63f5c0ba82df1f0e3d8c0358d488073015405c40258c461ecc82a40138b5a081c0e382810541000e01286190b620ab4001801303962a6c59c82f104fa07340228003004a16c41568013039600e459c4045842e177418640258232000c38680590826004c09b85b31fe60c342768e41011e08bc102814706ee174c83b85850782018423c843101aa015c80f80251d263dfc7d58d571dba0064508402584b20a5477b400380060ab42d886190232073400b809712fe311c02e822f03ce09f40758245172e050c54d83610e7e11f461682b308f2123412d894301ae00940e880451f6205c41308d6f01e22dc2022c1d10f063ec43a882611b8e15fc6cb402584b207443c18fb11ffa09842308d9d093a361a001c137004a0084012811900ca250c0cf822d008a000a032c2b10b66003c0248fd7009e01542f8815d025900ee0a08d68804b0094041802500060482012c5f1007604dc2d98017004a01460918026804b01945ba80c900a2009201dc0170075020e0278de2807700ec0418e8d02b60b52041c17701d600242d9803b039a04240e481cb010609f4586836104b627b40b24109807605dc0758119053e04f4148810882ef00ec5ba81658b66391c4a1814082c7014c59741099bca371c68181091b2d04f609e85ef168e2d340848d528077046401d80eb004617c40b0c02706820154027815d81ba361a0adc055009e35ca0a3c3f115fa0e6c83b839e807717c40b140399fe60c3401c803b0ba5046609b81191656067c1168f08823304dc2f8814681cb05640134021801e16cc01083d3022a2a440bb844f09e20464072415980aa013c6cf409f8b5a0a9c10481c8812f005c59c82ad12fe09f430c805d0b662a6c178809f02f2025c08f414b8342073c15d87470e4e0a4a084c47b021228420a1c97f050a311a09bc0170b66018c09b413b9b7a0b4c6e24137826e005c0eb8f19026e005c2d98095053e189407782cd08f23c740948f12826f005c2d98063002e16cc04a829f0c4a03bc166847903ae024c0a181370286005c0eb80930276360c1958e8a8287050c74986250b66005c07782cd012a0a7c23c8093021a378a0a1c6250b66005c07782cd08f2025414f81291d1204ee31285b3002e03bc1668479012a0a7c049810d02c2076a09bce95021a3792021c5b30085043608683188127004c07786250b66024c166413380aa07c2097c6f3013904a6360815b0545015e02b8fd6824f0e7c1ce83e50fa9010e007820b20ce0f9c5ff851b008504861208fa680cb2dd401281910242334c16e406380ca0ec4310806500c60f0a091c0530291045e00b83b0822317bc6a84005800a001c190410f81a63522086c7471fd9042e13e85f30b4e09145cd82850da2198435a40d78392035c0e5406780a6019a080c1290d7903e602c85f30aa503d630d85790a221b9c57140e18b4a054a067c807019d03760ca819d1fee3f0438440518ac2014206cc1c9038e0a7c11780e281af08bc2eb40cb80aa0c2a064c0210301031e02d82c6815705bc0a140a1803e215a04dc0d3064d025e06980e08127104c04d40718bde) (ReplayFast.packedGroup 6 0x8c0e381c9045e0a2c0ee824b0066095c2ec8064805300a46a280731a9500a607580ef012e01cc73f8ec500523bfa04bce851d963c14014c1330051018e077802f000e0d640b780eb078203340958b0516d203bc03180371dfd018e0778063006e3bc2031c3c5006e349201fc063058a00fa02fc0551dc9013602f80d31e41011602a8035809e366a016c035091203bc02682ab060e00b434d86170b5e01140828a7d04ce1b62022c489006a0c1c2d7861701de0134155802d0d3602b453e8ae119d6011432286670b4e13a404b80a30aaa124407983f50faa041c1cb808b0782048c3034097809a0a7c077811701e6034c182858f025a08e201ac489009a0aac183802d0d36185c2d780350b0613a436c8644806b1224675802d0d3600d2026c48919d6185c2d7864d056e0b5a016c0ef012e00b407e8099009a13dc30b85af09121ea4239811707e214341fa802b072e24b434b4099809a025c11f802c809b025c00084f70c2e16bc24480d31e960134076900f0f5211cc08b8d37092212ac79480a91ea600d62d78489006a00b2026c001012e39bc75c83111a6e030c7ab8eef1b7201340b68172812f12243f5404d809a09fa03ec0371dd900460698f4900fa3bb2006c00d0021015e00680568123003409d4081801a029203fc00d015d01ee00682d280e70034138405d801a0702028c00d0331012611984e0808700340cf403d801a296200dc0170c4a025402182cc8027012c0298024801f006c02e80490056004c0318051001e00f40fe8c4680c705bc2de861f058a06c40b38297000e008c2b781ca80a3006c02e80510091010604b86190b6205bc08f80630c8e416409c4013801e012407f801b00ba00ac0b782ad0552010416082c5038606a400980510079004e2dc85ad00260a8413d8c3280a300ac00b805080830034015800f003601740248041037a2fec01f81e3007a16840394051805616cc03040418056003c024801b00ba2fec252803f00c200f66868e27007a38ba01fcbfb055a16f403d81bf03c900f6006803c801f003402480ff00360174015816f001e07ec59c82cb007e0aa442a8051016212940f181dd0b42092c0df810103323efc0208061801a0372028c16f058201fc04081a8807f07ec0b7802702ce271c01f82c10475012600d805d005601240fd89c300c237dc6ff849b00a2311a030c00f03f60b2c0b780eb05863624058829c8093026402482c1005637dc03080910b7a1bfc19c4049805605bc024809d044a37dc04882ad02fa0ce40b380070436108a048c00d044a00ac0488de70c3e16f40b78e4317da1eb40df849101b619f461686a8813b0124030809981d60034015819f002e0c540054061801a006c02e802b1bee341c6ff849b00a2059c0fe81351bf1014600680508093003400d805d00560b141618df71bfe126c2d9804900a30ab472187ad1bcd012600682c505860acc015816f188e04e40fe813f0c320b9a00dc00d005601bc0f3812b078201440308e43003601241388e44809300ac04c870d0091018600d816f0c320ab404b806316121e24189401b820a069c03080070035025e15681fd05a22bec0e282830f0a3652028c00d005616fc7e680230dba0142030c0910155017670c805d1c4a003404b8e430c4600ac2f98763033a3fdc050829f1bd611ec54c809d00c212443418438814300ac05080f91ac10286311802b1c3a05cc17a85b3188e0a5c0ec8fcc812f00e4015405d9c32025c006802b002e017472185b31c3a06743f1806b03ce07f470d80a104a2072c711822f019e09c2050c29f025211ec6f5406b8b6601aa04bc00d1c3200ac0038deb01d6380c02a82fb09fe025c0fd8b390382390a04bc00d1bea052c685401b855a006c0e54091858a2fea024c00d009101960068064811f3f9c044c00d0335021600682f8810700340cb407d801a27da035c01701b101a6521829b0d290186006812e800300340004059878a0612025ce01006f0154012402783f62e0a012c00d004d0086069812b005d00362f7894300c23d5403a85ef128601847aa800d0bd6282401780f90b660494631804f0172039a006c5ef0bd6250c030881f1eaa28ec33580d3001a17ac017806f025603dc0f383c100960492002c005004100360068003006e250a006c94300d2003401585eb022207ec007816f13862ce4035800900b2415c4c18025007e072414480b080d707ec0078b39059602140058c1103920a2c14781dd037e0402006c06900b60444380802f001e07ec042816f16ea3f5c5ff81c703920a2c006907903b901a62f78f5480cf005c15785b300ba0ab459c82d100ce41640fb80df0da20ce4162811e80cf0ab44bf801700ba0b4430c82af0036047c031401b858a16f419c801b03c9018e2d98a9b12fd0186001803680633adc2f985ef00c2016400a8413018a2dac386832107fe106c75980311d6901861378d8a80af0b4c50f827080030044386801100ae01840008291022a0cb4001819f0ef2018c0f5811d0649018e0818d648003018c03381e9033e000440a40678522019c0818cf680cf33f421686b880c7074c01340618022015c031870d01a60cb408a80bb00c2063c71340638022015c38680d3021e07a41648dcc80c3034c1968dc880af00443868003017d01261488d64808338143ce8e308023))) (q (q (ReplayFast.packedGroup 5 0x1c00d4023800e057a010c007059900760f3806a8013005c0044019804a01547774015802a0cea007c02d0039002e003901e80130214005800781de008c0038029006200bc1ac803700760024013800f093e00d472b8d2700423c3c3248a99009e00646d0870d1de500d601d8029001e001c0778031005e008c00481c903ce009c01b8021006a11e423483c100e634b472d8059051a3be402781931b4d00d6014803b007a003a010c03101de019c017400f800e03bc018802f004600240e481e7004e00ec01b803f06b200a40758e9d1a3a003c01a8ea2801f01cc05e83c102563a62004c03b006e03bc018802f000e0d6401480eb053e0ab40048e491d3a003c751400981de00c401782ad053e00ec01b816f000e0d6401480eb0046127c0048f0f1cae11ec54c87dd0fb63f043a280fb1a4e0ccc0fd855100f23bca007c47b00f5002601880ef005e05bc14582a90072008c0038009038e0774117824b04ae003c0298064801300c4077802f02de0a2c1548039055a0a7c01d80370052008c003800903ce07ec0dd80571a5a396c02c8ef900422f441e082570b2a0104146403b806e00c4077802f007e05bc0038029004600245738e5d00760a7c156828b05523c7c01c847b00c23bec199806f00422f4469781bb04ae16541438041810e048a01dc00706b23c440118027039234bc0f380591df600841e0828d009e064c6d440398046001c0fb81a9038e09d40ee4035855a0102018c0011dd600e401a8029000203ac04080308073018c0148001001200e427c84ff07fe39bc06284031eae00ec6dc403980c6000401c80c500ba39bc0ab8db880bb00d4014800105f601745778e6b1aee05a480b807080bb00a400080eb02ae0cbc6c54039806a018c014800101d6031401c80551b1636e417d831f02d100e601a80550052000407583571d72025c75b403580c600d401480011cce00e47a584ff018a02647a24039800200d4733806300123d1401c84f9018a0ffc6d88403007708d401d4039800200d47a2802300c6188c2d38e6701d63acc01480070012017403e809d1b6201b40ab8235029e012c0ba8039018e090c1cf89f5011a0fac28882de813b0314031c001006a018c7a340999b62055c04bc2350a1d018e0008e6d01d6000403180971b1600a401180311fe63ae423c8b50812f018c014800101d6055c0188eb71d7208d41a540638052000404b806306323fdc0b485f31eb9025e01480230661018e0008db6806b000401b8193006700d40124029800200a407780371dcd00a6077802f007e3e54077802f000e0d6403380630066079c0fd8028806703bc017816f000e) (ReplayFast.packedGroup 4 0xf7c04d86d50bbe0e6c54f808a801b0a8401385e4800f2014002c0d3003a00b4000800d0b66006c7a28011000e001200dc01d0f56189400680170b66008423c8095053e00b4069801b012600da00dc0d3003a1eac04187490c4a003400b85b3004211e404a829f003600d403d80311eed00d6069801d005a3dea018c235003a189400680170b66025414f802108f2034c3d580830e92006c04487b501c601ec03a8f828037034c7398fed1de5003601a800101a60074016803100220034119801b1ccd00c6069801d007218940188035004601da01ac0d3003a3dca014c0d3000200d200ec02d00760074000807c803b00ec04487b5007a00fc0238003002e16cc7a88041003a3d6c30e802108f204a4002c0051eb90076014801c80830a7c04a401d8b66005c00180cd00420f043108073003a006201fc03b007a02247f38233210e0004736403d80023d5201dc083065200ec2d980170c4a0254010829f08f200f41268dd4807b1eac016824d1bc201ec6ef403b805a011c01c808900a23f9c7df803b1bbe375c11990871b01007e00f804a8067010c11680328077132c0b6807e8073002c01540378122370a006c0d308b20034026403181a604b2009c031002500d602f802480631c0400c402988f201ea013c4530c1d006e0479086800f)) (q (ReplayFast.packedGroup 3 0x1e0008f55000e01f400980030d3a0a7c17b82f50c4a04a4139847909f2339a003cf5500061a7414f8011055a06ac0234003800200440018047005a001c03e8625049a012404790871cd6056c0114003800e00340018032801b00142d68003000e005c04a82a905120a7c312802108f2027c016807d07c6003c0c58015068e003400c81291ea900360f986b6800f00b43d582bd00d20014003802b03fe0b0419b85b90b56029c00640118022001401485b90f75004601487ab005200440538004802300b40028029057a001c01581ff05820cdc2dc80690b560036005800d069e0044074805b13d9004600285ab0afa) (ReplayFast.packedGroup 1 0x8003000a00241828003800600240174005804a014c00f800b0089000e002800305ee1a7400385b90b01))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29508 : (runProg 6 (evenMask 217) (s29508,get4 s29508 0) p29508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h74 h77 h85 h89 h98 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29508 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1024,Z5116,Z1024,Z1024⟩,⟨(R u101 (R Z1923 u97 97) 101),Z6105,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨(R Z2759 u50 50),(R Z7069 u77 77),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z288,Z4007,Z288,Z288⟩,⟨(R u96 Z1242 96),Z5305,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2162 u34 34),(R (R Z6385 u55 55) u119 119),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3051,(R (R Z7273 u74 74) u118 118),Z3051,Z3051⟩⟩,⟨⟨Z518,Z4415,Z518,Z518⟩,⟨(R (R Z1516 u77 77) u85 85),Z5547,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R Z2316 u37 37),(R (R Z6727 u55 55) u119 119),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7469 u77 77) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z742,Z4890,Z742,Z742⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5837,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2476 112),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3503,Z7794,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z161,Z3826,Z161,Z161⟩,⟨(R u21 Z1052 21),Z5173,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R (R Z2001 u37 37) u55 55),(R (R Z6176 u74 74) u77 77),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u113 Z2936 113),Z7142,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z320,Z4131,Z320,Z320⟩,⟨Z1327,Z5372,Z1327,Z1327⟩,⟨Z2208,Z6574,Z2208,Z2208⟩,⟨Z3109,(R (R (R Z7303 u55 55) u77 77) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z551,Z4703,Z551,Z551⟩,⟨(R u96 Z1557 96),Z5597,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),(R Z6774 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,Z7492,Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4923,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5951,Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R Z6940 u77 77),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3564,(R (R Z7838 u55 55) u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3856,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5217,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2048 48),(R Z6234 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2990,(R Z7166 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z353,Z4219,Z353,Z353⟩,⟨(R u89 Z1397 89),Z5440,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2235,(R (R Z6639 u55 55) u119 119),Z2235,Z2235⟩,⟨Z3163,Z7367,Z3163,Z3163⟩⟩,⟨⟨Z621,Z4754,Z621,Z621⟩,⟨(R u96 Z1602 96),Z5707,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,Z6853,Z2401,Z2401⟩,⟨Z3397,(R (R Z7563 u55 55) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z927,Z5001,Z927,Z927⟩,⟨Z1818,Z6028,Z1818,Z1818⟩,⟨(R Z2626 u119 119),(R (R Z7005 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3652⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,⟨(R Z1199 u119 119),Z5263,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6330 u77 77) u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3030,(R Z7208 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z400,Z4339,Z400,Z400⟩,⟨(R u96 Z1440 96),Z5497,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),(R (R Z6690 u55 55) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3234,(R Z7404 u77 77),Z3234,Z3234⟩⟩,⟨⟨Z690,Z4784,Z690,Z690⟩,⟨(R u96 Z1643 96),Z5751,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z6892,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3447,(R Z7777 u118 118),Z3447,Z3447⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5067,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u98 Z1857 98),Z6074,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2676,(R (R Z7032 u55 55) u119 119),Z2676,Z2676⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,Z5133,Z1030,Z1030⟩,⟨(R Z1948 u37 37),Z6118,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2866,(R (R Z7077 u77 77) u118 118),Z2866,Z2866⟩⟩,⟨⟨Z295,Z4031,Z295,Z295⟩,⟨(R u89 Z1281 89),Z5325,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u98 Z2170 98),Z6400,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3074,(R (R (R (R Z7283 u55 55) u74 74) u118 118) u119 119),Z3074,Z3074⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4551,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5562,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,(R Z6733 u77 77),Z2327,Z2327⟩,⟨Z3320,(R Z7473 u77 77),Z3320,Z3320⟩⟩,⟨⟨Z747,Z4905,Z747,Z747⟩,⟨(R u98 Z1751 98),Z5857,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u112 Z2480 112),Z6918,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,Z7820,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3830,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5184,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2010,(R Z6198 u74 74),Z2010,Z2010⟩,⟨Z2958,(R Z7153 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z329,Z4155,Z329,Z329⟩,⟨(R u89 Z1338 89),Z5389,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2218,(R Z6582 u118 118),Z2218,Z2218⟩,⟨Z3133,Z7311,Z3133,Z3133⟩⟩,⟨⟨(R Z563 u67 67),Z4731,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1561 96),Z5652,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),(R (R Z6788 u77 77) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3353,Z7500,Z3353,Z3353⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4931,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z5964 u74 74),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2550 113),(R Z6944 u77 77),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3614,(R Z7847 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3860,Z194,Z194⟩,⟨(R Z1147 u118 118),Z5229,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2064 112),Z6268,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2995,(R (R Z7173 u74 74) u77 77),Z2995,Z2995⟩⟩,⟨⟨Z359,Z4247,Z359,Z359⟩,⟨Z1403,Z5459,Z1403,Z1403⟩,⟨Z2239,(R Z6656 u118 118),Z2239,Z2239⟩,⟨Z3181,(R (R Z7379 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z628,Z4767,Z628,Z628⟩,⟨(R u96 Z1606 96),Z5727,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R (R Z6865 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3418,Z7602,Z3418,Z3418⟩⟩,⟨⟨(R Z933 u81 81),Z5043,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1843,(R Z6034 u74 74),Z1843,Z1843⟩,⟨Z2647,Z7016,Z2647,Z2647⟩,Z3658⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3880,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1210 32),Z5267,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2113,(R Z6340 u77 77),Z2113,Z2113⟩,⟨Z3035,(R Z7221 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z405,Z4355,Z405,Z405⟩,⟨(R u96 Z1450 96),Z5504,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R (R Z6697 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3258 u119 119),(R Z7417 u77 77),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4802,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1647 96),Z5765,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3460,Z7781,Z3460,Z3460⟩⟩,⟨⟨Z992,Z5071,Z992,Z992⟩,⟨Z1869,(R Z6081 u118 118),Z1869,Z1869⟩,⟨Z2680,(R (R Z7038 u74 74) u77 77),Z2680,Z2680⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3774,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1037,Z5143,Z1037,Z1037⟩,⟨(R u101 (R u98 Z1955 98) 101),Z6148,(R u101 (R u98 Z1955 98) 101),(R u101 (R u98 Z1955 98) 101)⟩,⟨(R Z2892 u118 118),(R Z7090 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z299,Z4063,Z299,Z299⟩,⟨(R u89 Z1292 89),Z5336,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2189,(R Z6430 u118 118),Z2189,Z2189⟩,⟨Z3081,(R (R (R Z7288 u55 55) u74 74) u119 119),Z3081,Z3081⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4615,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5573,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u101 Z2335 101),(R Z6743 u118 118),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3324,(R Z7477 u77 77),Z3324,Z3324⟩⟩,⟨⟨Z768,Z4910,Z768,Z768⟩,⟨(R u98 Z1755 98),Z5868,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u112 Z2484 112),(R Z6927 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3517,(R Z7826 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z181,Z3847,Z181,Z181⟩,⟨(R u21 Z1101 21),Z5192,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2028 u119 119),(R (R Z6214 u74 74) u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7157,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z336,Z4175,Z336,Z336⟩,⟨(R Z1359 u74 74),Z5405,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2226,Z6594,Z2226,Z2226⟩,⟨Z3147,Z7317,Z3147,Z3147⟩⟩,⟨⟨Z588,Z4736,Z588,Z588⟩,⟨(R u32 Z1577 32),Z5679,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z6799,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3375,(R (R Z7535 u55 55) u119 119),Z3375,Z3375⟩⟩,⟨⟨Z894,Z4939,Z894,Z894⟩,⟨Z1797,Z5996,Z1797,Z1797⟩,⟨(R u113 Z2557 113),Z6962,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3864,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u21 Z1160 21),Z5253,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2071 112),Z6288,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,(R (R Z7183 u74 74) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z378,Z4299,Z378,Z378⟩,⟨(R u32 Z1414 32),Z5470,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),Z6666,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,(R (R Z7384 u55 55) u119 119),Z3191,Z3191⟩⟩,⟨⟨(R Z643 u9 9),Z4771,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1629 32),Z5740,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z6874 u55 55) u118 118) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3428,(R (R Z7619 u55 55) u119 119),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5058,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1847 98),(R Z6044 u77 77),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2661,Z7020,Z2661,Z2661⟩,Z3677⟩⟩,⟨⟨⟨Z276,Z3885,Z276,Z276⟩,⟨(R u32 Z1219 32),Z5280,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2131 u97 97),Z6350,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3043,(R Z7258 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z471,Z4375,Z471,Z471⟩,⟨(R u96 Z1457 96),Z5526,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z6706,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3262 u119 119),(R Z7454 u77 77),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z724,Z4817,Z724,Z724⟩,⟨(R u96 Z1651 96),Z5787,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),(R Z6901 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3489,Z7786,Z3489,Z3489⟩⟩,⟨⟨Z1010,Z5091,Z1010,Z1010⟩,⟨(R u101 Z1905 101),(R (R Z6088 u55 55) u119 119),(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨Z1041,Z5147,Z1041,Z1041⟩,⟨(R u98 Z1968 98),Z6162,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7138,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z309,Z4111,Z309,Z309⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5363,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2202,Z6442,Z2202,Z2202⟩,⟨Z3104,(R Z7298 u77 77),Z3104,Z3104⟩⟩,⟨⟨Z544,Z4643,Z544,Z544⟩,⟨(R u96 Z1547 96),Z5581,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R Z6755 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,(R (R (R Z7483 u55 55) u77 77) u119 119),Z3328,Z3328⟩⟩,⟨⟨(R Z774 u77 77),Z4916,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5872,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6932 u77 77),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3524,Z7832,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z185,Z3852,Z185,Z185⟩,⟨Z1121,Z5203,Z1121,Z1121⟩,⟨(R u48 Z2039 48),(R Z6224 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,Z7161,Z2984,Z2984⟩⟩,⟨⟨(R Z348 u67 67),Z4195,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1380,Z5422,Z1380,Z1380⟩,⟨Z2230,Z6600,Z2230,Z2230⟩,⟨Z3155,Z7331,Z3155,Z3155⟩⟩,⟨⟨(R Z614 u74 74),Z4743,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1582 32),Z5694,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z6849,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,(R (R Z7548 u55 55) u119 119),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4971,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6014 u55 55) u119 119),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2605 113),Z6970,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3870,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1195 u85 85),Z5258,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2083,(R Z6313 u77 77),Z2083,Z2083⟩,⟨Z3018,(R (R (R (R Z7198 u55 55) u74 74) u77 77) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z385,Z4319,Z385,Z385⟩,⟨(R u32 Z1426 32),Z5491,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),(R Z6680 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3208 u118 118),(R (R Z7392 u55 55) u119 119),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z677,Z4777,Z677,Z677⟩,⟨(R u32 Z1636 32),Z5746,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2430 112),(R Z6884 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3437,(R (R Z7627 u55 55) u119 119),Z3437,Z3437⟩⟩,⟨⟨Z971,Z5062,Z971,Z971⟩,⟨Z1852,Z6050,Z1852,Z1852⟩,⟨Z2672,(R Z7028 u118 118),Z2672,Z2672⟩,Z3688⟩⟩,⟨⟨⟨Z283,Z3983,Z283,Z283⟩,⟨(R u96 Z1235 96),Z5298,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,Z6378,Z2136,Z2136⟩,⟨Z3047,(R Z7262 u74 74),Z3047,Z3047⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4399,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u21 Z1480 21),Z5540,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2295,Z6722,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7458 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z738,Z4854,Z738,Z738⟩,⟨(R u96 Z1655 96),Z5815,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),(R Z6908 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3496,(R Z7790 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z1017,Z5101,Z1017,Z1017⟩,⟨(R u101 (R Z1918 u97 97) 101),Z6098,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2749,Z7062,Z2749,Z2749⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3763,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1025,Z5122,Z1025,Z1025⟩,⟨Z1924,(R Z6110 u77 77),Z1924,Z1924⟩,⟨Z2840,(R Z7073 u77 77),Z2840,Z2840⟩⟩,⟨⟨Z289,Z4015,Z289,Z289⟩,⟨(R u96 Z1244 96),Z5306,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2164 98),(R (R Z6386 u55 55) u119 119),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3052,(R (R (R Z7274 u55 55) u74 74) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z519,Z4419,Z519,Z519⟩,⟨Z1519,Z5548,Z1519,Z1519⟩,⟨Z2318,Z6730,Z2318,Z2318⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7470 u55 55) u77 77) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z743,Z4900,Z743,Z743⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5840,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2477 112),(R Z6914 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3505,Z7796,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3827,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u21 Z1056 21),Z5181,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R Z2002 u55 55),(R Z6178 u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7143,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z322 u3 3),Z4135,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1329 u25 25),Z5374,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2209,Z6575,Z2209,Z2209⟩,⟨Z3115,(R Z7304 u77 77),Z3115,Z3115⟩⟩,⟨⟨Z557,Z4711,Z557,Z557⟩,⟨(R u96 Z1558 96),Z5603,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R (R Z6775 u55 55) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3339,Z7494,Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4926,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R (R Z6941 u77 77) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3566,(R (R (R Z7843 u55 55) u118 118) u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3857,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5221,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2050 48),Z6237,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,(R (R Z7167 u55 55) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z354,Z4223,Z354,Z354⟩,⟨(R u89 Z1400 89),Z5441,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2236,(R (R Z6640 u55 55) u119 119),Z2236,Z2236⟩,⟨Z3175,Z7369,Z3175,Z3175⟩⟩,⟨⟨Z622,Z4757,Z622,Z622⟩,⟨(R u96 Z1603 96),Z5712,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),Z6854,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3399,Z7598,Z3399,Z3399⟩⟩,⟨⟨(R Z930 u81 81),Z5007,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1825,Z6029,Z1825,Z1825⟩,⟨Z2628,Z7006,Z2628,Z2628⟩,Z3653⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,⟨(R (R Z1200 u85 85) u119 119),Z5264,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6332 u77 77) u118 118),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3031,(R (R Z7210 u74 74) u118 118),Z3031,Z3031⟩⟩,⟨⟨Z401,Z4343,Z401,Z401⟩,⟨(R u96 Z1444 96),Z5501,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),(R (R Z6692 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3235 u55 55),(R (R (R Z7407 u55 55) u77 77) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z694,Z4785,Z694,Z694⟩,⟨(R u96 Z1644 96),Z5752,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z6894,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,(R (R Z7778 u55 55) u119 119),Z3452,Z3452⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5068,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u98 Z1858 98),Z6076,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2677,(R (R Z7033 u55 55) u119 119),Z2677,Z2677⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3769,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1031,Z5137,Z1031,Z1031⟩,⟨(R Z1950 u34 34),Z6134,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R (R Z7078 u55 55) u77 77) u119 119),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z296,Z4035,Z296,Z296⟩,⟨(R u89 Z1283 89),Z5330,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u98 Z2176 98),Z6414,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3075,(R (R Z7284 u74 74) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4575,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5563,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u101 Z2329 101),Z6739,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3321,(R (R Z7474 u77 77) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z748,Z4906,Z748,Z748⟩,⟨(R u98 Z1752 98),Z5859,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u112 Z2481 112),Z6919,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3512,(R (R (R Z7823 u55 55) u118 118) u119 119),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z178,Z3831,Z178,Z178⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5185,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u101 Z2014 101),(R Z6200 u74 74),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2959,(R (R Z7154 u55 55) u119 119),Z2959,Z2959⟩⟩,⟨⟨Z330,Z4163,Z330,Z330⟩,⟨(R u89 Z1340 89),Z5393,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2219,(R (R Z6585 u55 55) u119 119),Z2219,Z2219⟩,⟨Z3135,Z7313,Z3135,Z3135⟩⟩,⟨⟨(R Z564 u67 67),Z4733,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1573 32),Z5658,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z6789 u55 55) u77 77) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3357,Z7532,Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4932,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5970 u77 77),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6945 u77 77),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3615,(R (R Z7850 u55 55) u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z5236,Z1148,Z1148⟩,⟨(R u112 Z2065 112),Z6272,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2996,(R Z7174 u74 74),Z2996,Z2996⟩⟩,⟨⟨Z366,Z4255,Z366,Z366⟩,⟨Z1404,Z5462,Z1404,Z1404⟩,⟨Z2240,(R (R Z6658 u55 55) u119 119),Z2240,Z2240⟩,⟨Z3182,Z7380,Z3182,Z3182⟩⟩,⟨⟨Z634,Z4768,Z634,Z634⟩,⟨(R u96 Z1607 96),Z5733,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),Z6866,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3420,Z7604,Z3420,Z3420⟩⟩,⟨⟨(R Z934 u81 81),Z5053,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1844 u34 34),(R Z6036 u74 74),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2648,(R Z7017 u118 118),Z2648,Z2648⟩,Z3660⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3881,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1215 32),Z5269,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2116,(R Z6342 u77 77),Z2116,Z2116⟩,⟨Z3037,(R (R Z7222 u74 74) u118 118),Z3037,Z3037⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4359,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1451 96),Z5505,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R (R Z6698 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3259 u119 119),(R (R (R Z7419 u55 55) u77 77) u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4805,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1648 96),Z5775,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2460 48),Z6898,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3462,(R Z7782 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z993,Z5072,Z993,Z993⟩,⟨(R u101 Z1899 101),(R Z6082 u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2681,(R Z7044 u74 74),Z2681,Z2681⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z5144,Z1038,Z1038⟩,⟨(R u101 (R u98 Z1957 98) 101),(R (R Z6153 u55 55) u119 119),(R u101 (R u98 Z1957 98) 101),(R u101 (R u98 Z1957 98) 101)⟩,⟨(R u113 Z2921 113),(R (R Z7091 u55 55) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z300,Z4067,Z300,Z300⟩,⟨(R u89 Z1293 89),Z5337,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2191,(R (R Z6434 u55 55) u119 119),Z2191,Z2191⟩,⟨Z3099,(R (R (R Z7289 u55 55) u74 74) u119 119),Z3099,Z3099⟩⟩,⟨⟨Z539,Z4619,Z539,Z539⟩,⟨(R u32 Z1534 32),Z5574,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2338 101),(R (R Z6744 u55 55) u119 119),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3325,(R (R (R (R Z7479 u55 55) u77 77) u118 118) u119 119),Z3325,Z3325⟩⟩,⟨⟨(R Z771 u77 77),Z4911,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u98 Z1756 98),Z5869,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2485 112),(R (R Z6928 u55 55) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3519,(R (R Z7827 u55 55) u119 119),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z182,Z3848,Z182,Z182⟩,⟨(R u21 Z1102 21),Z5194,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2030,(R (R Z6216 u74 74) u118 118),Z2030,Z2030⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7158 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z340,Z4179,Z340,Z340⟩,⟨Z1360,Z5414,Z1360,Z1360⟩,⟨Z2227,Z6596,Z2227,Z2227⟩,⟨Z3152,Z7323,Z3152,Z3152⟩⟩,⟨⟨Z590,Z4737,Z590,Z590⟩,⟨(R u32 Z1578 32),Z5686,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R (R Z6802 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3376,Z7536,Z3376,Z3376⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4940,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1799,Z6002,Z1799,Z1799⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6964,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3866,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1162 21),Z5254,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2073 112),(R Z6294 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3005,(R (R (R Z7184 u55 55) u74 74) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z379,Z4303,Z379,Z379⟩,⟨(R u32 Z1419 32),Z5475,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),Z6668,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3205 u118 118),(R (R (R Z7388 u55 55) u118 118) u119 119),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z644 u9 9),Z4773,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1630 32),Z5743,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2411 48),(R Z6877 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,Z7622,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5059,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1848 98),Z6045,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2664,(R Z7022 u118 118),Z2664,Z2664⟩,Z3680⟩⟩,⟨⟨⟨Z277,Z3886,Z277,Z277⟩,⟨(R u32 Z1221 32),Z5284,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2133 u97 97),Z6365,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3044,(R Z7259 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z472,Z4383,Z472,Z472⟩,⟨(R u96 Z1458 96),Z5529,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),Z6710,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,(R Z7455 u77 77),Z3264,Z3264⟩⟩,⟨⟨Z735,Z4818,Z735,Z735⟩,⟨(R u96 Z1652 96),Z5788,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),(R (R Z6902 u74 74) u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3491,(R (R (R Z7787 u55 55) u118 118) u119 119),Z3491,Z3491⟩⟩,⟨⟨Z1014,Z5096,Z1014,Z1014⟩,⟨(R u101 Z1906 101),Z6090,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z7053 u77 77),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨(R u21 Z1044 21),Z5152,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1977,Z6166,Z1977,Z1977⟩,⟨(R u113 Z2930 113),Z7139,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z310,Z4115,Z310,Z310⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5368,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2203,Z6446,Z2203,Z2203⟩,⟨Z3105,(R Z7300 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z545,Z4663,Z545,Z545⟩,⟨(R u96 Z1548 96),Z5583,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z6760 u55 55) u74 74) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R (R (R Z7484 u55 55) u77 77) u119 119),Z3331,Z3331⟩⟩,⟨⟨Z775,Z4919,Z775,Z775⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5887 u74 74),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2506 113),(R Z6933 u77 77),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3525,(R (R (R Z7833 u55 55) u118 118) u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z186,Z3853,Z186,Z186⟩,⟨Z1133,Z5211,Z1133,Z1133⟩,⟨(R u48 Z2044 48),(R Z6226 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2985,Z7162,Z2985,Z2985⟩⟩,⟨⟨(R Z349 u67 67),Z4199,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1383 u25 25),Z5423,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2231,Z6632,Z2231,Z2231⟩,⟨Z3156,Z7363,Z3156,Z3156⟩⟩,⟨⟨Z616,Z4746,Z616,Z616⟩,⟨(R u96 Z1599 96),Z5695,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),Z6850,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,Z7549,Z3393,Z3393⟩⟩,⟨⟨Z920,Z4996,Z920,Z920⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6016 u55 55) u119 119),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2615 113),Z7002,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3873,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5259,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2084,(R Z6314 u77 77),Z2084,Z2084⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7199 u74 74) u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z386,Z4327,Z386,Z386⟩,⟨(R u32 Z1430 32),Z5492,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R Z6682 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3210 u118 118),(R (R Z7393 u55 55) u119 119),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z678,Z4778,Z678,Z678⟩,⟨(R u32 Z1637 32),Z5747,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2431 112),Z6885,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3439,(R (R Z7628 u55 55) u119 119),Z3439,Z3439⟩⟩,⟨⟨Z980,Z5063,Z980,Z980⟩,⟨Z1853,Z6052,Z1853,Z1853⟩,⟨Z2673,(R Z7029 u118 118),Z2673,Z2673⟩,Z3697⟩⟩,⟨⟨⟨Z284,Z3987,Z284,Z284⟩,⟨(R u96 Z1236 96),Z5299,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2146,Z6380,Z2146,Z2146⟩,⟨Z3048,(R Z7263 u74 74),Z3048,Z3048⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4403,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u21 Z1486 21),Z5541,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2302,Z6724,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7459 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z739,Z4860,Z739,Z739⟩,⟨(R u96 Z1656 96),Z5816,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),(R Z6910 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3498,(R (R Z7791 u55 55) u119 119),Z3498,Z3498⟩⟩,⟨⟨Z1018,Z5104,Z1018,Z1018⟩,⟨(R u101 (R Z1919 u97 97) 101),Z6100,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2750,(R (R Z7064 u55 55) u119 119),Z2750,Z2750⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,Z5127,Z1027,Z1027⟩,⟨(R (R Z1945 u34 34) u37 37),(R Z6112 u77 77),(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨(R Z2864 u55 55),(R Z7075 u77 77),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z293,Z4019,Z293,Z293⟩,⟨(R u96 Z1245 96),Z5309,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2167 98),(R (R Z6388 u55 55) u119 119),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3054,(R Z7275 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z522,Z4535,Z522,Z522⟩,⟨(R u32 Z1520 32),Z5558,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2319 u37 37),(R Z6731 u74 74),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3317,(R Z7471 u77 77),Z3317,Z3317⟩⟩,⟨⟨Z745,Z4903,Z745,Z745⟩,⟨(R u98 Z1749 98),Z5849,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2478 112),(R Z6915 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3506,(R Z7818 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3828,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 Z1058 21),Z5182,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u101 Z2004 101),(R Z6182 u74 74),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7144,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z326 u3 3),Z4143,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1333,Z5376,Z1333,Z1333⟩,⟨Z2211,Z6576,Z2211,Z2211⟩,⟨Z3121,(R Z7305 u77 77),Z3121,Z3121⟩⟩,⟨⟨(R Z559 u67 67),Z4715,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1559 96),Z5624,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R Z6786 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3351,(R Z7496 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4928,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1786 u51 51),Z5956,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u113 Z2515 113),(R (R (R Z6942 u55 55) u77 77) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R (R (R Z7844 u55 55) u118 118) u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3858,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5224,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2058 112),Z6238,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2993,(R (R Z7168 u55 55) u119 119),Z2993,Z2993⟩⟩,⟨⟨Z356,Z4235,Z356,Z356⟩,⟨(R u89 Z1401 89),Z5453,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2237,Z6646,Z2237,Z2237⟩,⟨Z3176,Z7377,Z3176,Z3176⟩⟩,⟨⟨Z626,Z4760,Z626,Z626⟩,⟨(R u96 Z1604 96),Z5720,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),Z6863,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3412,(R Z7600 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z931 u81 81),Z5028,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨Z2645,Z7007,Z2645,Z2645⟩,Z3654⟩⟩,⟨⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z1201,Z5265,Z1201,Z1201⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R Z6334 u55 55) u77 77) u119 119),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3032,(R (R (R Z7211 u55 55) u74 74) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z403,Z4347,Z403,Z403⟩,⟨(R u96 Z1445 96),Z5502,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R (R Z6694 u55 55) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3236 u55 55),(R Z7414 u77 77),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z697,Z4791,Z697,Z697⟩,⟨(R u96 Z1645 96),Z5760,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z6895,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3454,Z7779,Z3454,Z3454⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5069,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u98 Z1859 98),Z6078,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2678,Z7035,Z2678,Z2678⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z5141,Z1035,Z1035⟩,⟨(R u101 (R u98 Z1951 98) 101),Z6142,(R u101 (R u98 Z1951 98) 101),(R u101 (R u98 Z1951 98) 101)⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z7080 u77 77),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z297,Z4043,Z297,Z297⟩,⟨(R u89 Z1284 89),Z5332,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u98 Z2179 98),Z6422,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3077,(R (R Z7286 u74 74) u118 118),Z3077,Z3077⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4579,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5564,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 Z2332 101),Z6741,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3322,(R (R (R Z7475 u55 55) u77 77) u119 119),Z3322,Z3322⟩⟩,⟨⟨Z749,Z4907,Z749,Z749⟩,⟨(R u98 Z1753 98),Z5862,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u112 Z2482 112),Z6923,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3514,(R Z7824 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z179,Z3832,Z179,Z179⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5186,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u101 Z2016 101),(R Z6208 u74 74),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2962,Z7155,Z2962,Z2962⟩⟩,⟨⟨Z334,Z4167,Z334,Z334⟩,⟨(R u89 Z1342 89),Z5394,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2223,(R (R Z6586 u55 55) u119 119),Z2223,Z2223⟩,⟨Z3141,(R Z7315 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z565,Z4734,Z565,Z565⟩,⟨(R u32 Z1575 32),Z5659,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),(R Z6790 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4933,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5978,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2552 113),Z6950,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3862,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u21 Z1151 21),Z5242,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2067 112),(R (R Z6278 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2997,(R Z7175 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z375,Z4259,Z375,Z375⟩,⟨Z1406,Z5463,Z1406,Z1406⟩,⟨Z2241,(R (R Z6660 u55 55) u119 119),Z2241,Z2241⟩,⟨Z3184,Z7382,Z3184,Z3184⟩⟩,⟨⟨(R Z639 u9 9),Z4769,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1608 96),Z5738,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),(R (R Z6870 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,(R (R Z7614 u55 55) u119 119),Z3424,Z3424⟩⟩,⟨⟨Z936,Z5056,Z936,Z936⟩,⟨(R u98 Z1845 98),Z6040,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7018 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3672⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3882,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1216 32),Z5272,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2121,(R Z6346 u77 77),Z2121,Z2121⟩,⟨Z3041,(R (R (R Z7223 u55 55) u74 74) u119 119),Z3041,Z3041⟩⟩,⟨⟨(R u65 Z447 65),Z4363,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1452 96),Z5506,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R (R Z6700 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3260,(R Z7420 u77 77),Z3260,Z3260⟩⟩,⟨⟨(R Z721 u77 77),Z4812,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1649 96),Z5776,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),Z6899,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3467,(R (R Z7783 u55 55) u119 119),Z3467,Z3467⟩⟩,⟨⟨Z999,Z5077,Z999,Z999⟩,⟨(R u101 Z1900 101),(R Z6084 u118 118),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R u49 Z2686 49),(R Z7046 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3794,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1039,Z5145,Z1039,Z1039⟩,⟨(R u101 Z1959 101),(R (R Z6154 u55 55) u119 119),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u113 Z2924 113),Z7100,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z302,Z4103,Z302,Z302⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5357,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2193,(R (R Z6436 u55 55) u119 119),Z2193,Z2193⟩,⟨Z3101,(R Z7291 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z541,Z4635,Z541,Z541⟩,⟨(R u32 Z1535 32),Z5575,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2344 u77 77),Z6745,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3326,(R (R Z7480 u77 77) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z772 u77 77),Z4913,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u98 Z1757 98),Z5870,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u112 Z2487 112),Z6929,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3521,(R (R Z7828 u55 55) u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z183,Z3849,Z183,Z183⟩,⟨(R u21 Z1105 21),Z5197,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2035 48),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7159 u55 55) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z346,Z4183,Z346,Z346⟩,⟨Z1370,Z5416,Z1370,Z1370⟩,⟨Z2228,Z6597,Z2228,Z2228⟩,⟨Z3153,Z7325,Z3153,Z3153⟩⟩,⟨⟨Z591,Z4738,Z591,Z591⟩,⟨(R u32 Z1579 32),Z5687,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),Z6811,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3378,Z7546,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4960,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1808,Z6008,Z1808,Z1808⟩,⟨(R u113 Z2603 113),(R Z6966 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3868,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1180,Z5255,Z1180,Z1180⟩,⟨(R u112 Z2074 112),(R Z6296 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3006,(R (R Z7193 u74 74) u77 77),Z3006,Z3006⟩⟩,⟨⟨Z380,Z4307,Z380,Z380⟩,⟨(R u32 Z1420 32),Z5478,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z6670,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3206 u118 118),(R Z7389 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z671,Z4774,Z671,Z671⟩,⟨(R u32 Z1633 32),Z5744,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2428 112),(R (R Z6879 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3434,(R (R (R Z7623 u55 55) u118 118) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z967,Z5060,Z967,Z967⟩,⟨Z1850,Z6046,Z1850,Z1850⟩,⟨Z2670,(R (R Z7023 u55 55) u119 119),Z2670,Z2670⟩,Z3683⟩⟩,⟨⟨⟨Z281,Z3975,Z281,Z281⟩,⟨(R u96 Z1229 96),Z5292,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2134 u97 97),Z6368,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3045,(R (R Z7260 u74 74) u118 118),Z3045,Z3045⟩⟩,⟨⟨Z475,Z4387,Z475,Z475⟩,⟨Z1466,Z5534,Z1466,Z1466⟩,⟨(R u112 Z2286 112),Z6712,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7456 u77 77) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z736,Z4820,Z736,Z736⟩,⟨(R u96 Z1653 96),Z5801,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2469 48),(R Z6903 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3493,(R Z7788 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z1015,Z5097,Z1015,Z1015⟩,⟨(R u101 Z1911 101),Z6092,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2736,Z7059,Z2736,Z2736⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨Z159,Z3816,Z159,Z159⟩,⟨(R u21 Z1045 21),Z5160,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1984,(R Z6172 u74 74),Z1984,Z1984⟩,⟨(R u113 Z2933 113),(R Z7140 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z315,Z4119,Z315,Z315⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5369,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2204,Z6448,Z2204,Z2204⟩,⟨Z3107,(R Z7301 u77 77),Z3107,Z3107⟩⟩,⟨⟨Z548,Z4695,Z548,Z548⟩,⟨(R u96 Z1549 96),Z5585,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R Z6764 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,(R (R (R Z7485 u55 55) u77 77) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z777,Z4920,Z777,Z777⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5930,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2507 113),(R Z6937 u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,(R Z7834 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,⟨Z1138,Z5212,Z1138,Z1138⟩,⟨(R u48 Z2045 48),(R Z6228 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,(R (R (R Z7163 u55 55) u118 118) u119 119),Z2988,Z2988⟩⟩,⟨⟨(R Z351 u67 67),Z4203,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1388 89),Z5428,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2232,(R Z6633 u118 118),Z2232,Z2232⟩,⟨Z3157,Z7364,Z3157,Z3157⟩⟩,⟨⟨(R Z617 u74 74),Z4749,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1600 96),Z5704,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R Z6851 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,(R (R (R Z7557 u55 55) u118 118) u119 119),Z3394,Z3394⟩⟩,⟨⟨Z923,Z4998,Z923,Z923⟩,⟨(R (R Z1815 u67 67) u97 97),Z6020,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2616 113),Z7003,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3649⟩⟩,⟨⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R (R Z1197 u85 85) u119 119),Z5261,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2104 u57 57),(R Z6322 u77 77),(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7200 u74 74) u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z391,Z4331,Z391,Z391⟩,⟨(R u32 Z1431 32),Z5495,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),(R Z6686 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,(R (R Z7394 u55 55) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z679,Z4779,Z679,Z679⟩,⟨(R u32 Z1639 32),Z5749,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2432 112),(R Z6886 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3445,(R (R Z7629 u55 55) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5065,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1854,Z6065,Z1854,Z1854⟩,⟨Z2674,(R Z7030 u118 118),Z2674,Z2674⟩,Z3699⟩⟩,⟨⟨⟨Z286,Z3991,Z286,Z286⟩,⟨(R u96 Z1238 96),Z5303,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2158 u34 34),(R Z6381 u118 118),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3049,(R Z7264 u74 74),Z3049,Z3049⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4407,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1499 89),Z5543,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2308,Z6725,Z2308,Z2308⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7460 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z740,Z4868,Z740,Z740⟩,⟨(R u96 Z1657 96),Z5832,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),(R Z6911 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,(R (R Z7792 u55 55) u119 119),Z3500,Z3500⟩⟩,⟨⟨Z1019,Z5106,Z1019,Z1019⟩,⟨(R u101 (R Z1920 u97 97) 101),(R Z6102 u74 74),(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨Z2754,Z7065,Z2754,Z2754⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,Z5132,Z1028,Z1028⟩,⟨(R (R Z1946 u34 34) u37 37),Z6114,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨(R Z2865 u55 55),(R Z7076 u77 77),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z294,Z4027,Z294,Z294⟩,⟨(R u96 Z1247 96),Z5312,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2168,Z6398,Z2168,Z2168⟩,⟨Z3073,(R (R (R Z7279 u55 55) u74 74) u119 119),Z3073,Z3073⟩⟩,⟨⟨Z531,Z4547,Z531,Z531⟩,⟨(R u32 Z1521 32),Z5560,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u101 Z2326 101),Z6732,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3319,(R Z7472 u77 77),Z3319,Z3319⟩⟩,⟨⟨Z746,Z4904,Z746,Z746⟩,⟨(R u98 Z1750 98),Z5852,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u112 Z2479 112),(R Z6917 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3509,(R (R Z7819 u55 55) u119 119),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3829,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5183,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u101 Z2007 101),(R Z6184 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2946,Z7152,Z2946,Z2946⟩⟩,⟨⟨Z328,Z4147,Z328,Z328⟩,⟨(R u89 Z1335 89),Z5381,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2217,Z6580,Z2217,Z2217⟩,⟨(R Z3130 u57 57),(R Z7306 u77 77),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4723,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1560 96),Z5649,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R Z6787 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R (R Z7497 u55 55) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4929,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1787 u3 3),Z5958,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6943 u77 77),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3613,(R (R (R Z7845 u55 55) u118 118) u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3859,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5225,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u112 Z2061 112),Z6240,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2994,(R (R Z7169 u55 55) u119 119),Z2994,Z2994⟩⟩,⟨⟨Z357,Z4243,Z357,Z357⟩,⟨(R u89 Z1402 89),Z5455,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2238,Z6648,Z2238,Z2238⟩,⟨Z3180,(R Z7378 u118 118),Z3180,Z3180⟩⟩,⟨⟨Z627,Z4763,Z627,Z627⟩,⟨(R u96 Z1605 96),Z5722,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R Z6864 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3417,(R (R Z7601 u55 55) u119 119),Z3417,Z3417⟩⟩,⟨⟨(R Z932 u81 81),Z5036,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1840 u34 34),Z6032,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2646,Z7008,Z2646,Z2646⟩,Z3656⟩⟩,⟨⟨⟨Z267,Z3879,Z267,Z267⟩,⟨(R u32 Z1209 32),Z5266,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R (R (R Z6336 u55 55) u77 77) u119 119),Z2110,Z2110⟩,⟨Z3033,(R Z7218 u74 74),Z3033,Z3033⟩⟩,⟨⟨Z404,Z4351,Z404,Z404⟩,⟨(R u96 Z1446 96),Z5503,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),(R (R Z6696 u55 55) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3249,(R Z7416 u77 77),Z3249,Z3249⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4799,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1646 96),Z5764,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R Z6896 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3456,Z7780,Z3456,Z3456⟩⟩,⟨⟨Z989,Z5070,Z989,Z989⟩,⟨(R u98 Z1860 98),Z6080,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2679,(R Z7037 u74 74),Z2679,Z2679⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z5142,Z1036,Z1036⟩,⟨(R u101 Z1954 101),Z6146,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7086,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z298,Z4051,Z298,Z298⟩,⟨(R u89 Z1286 89),Z5334,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2185 u74 74),Z6426,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3078,(R (R (R Z7287 u55 55) u74 74) u119 119),Z3078,Z3078⟩⟩,⟨⟨(R Z537 u3 3),Z4607,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1532 32),Z5565,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,Z6742,Z2333,Z2333⟩,⟨Z3323,(R Z7476 u77 77),Z3323,Z3323⟩⟩,⟨⟨Z767,Z4908,Z767,Z767⟩,⟨(R u98 Z1754 98),Z5865,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u112 Z2483 112),Z6925,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3515,(R Z7825 u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z180,Z3842,Z180,Z180⟩,⟨Z1095,Z5189,Z1095,Z1095⟩,⟨(R u101 Z2018 101),(R Z6212 u74 74),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2965,Z7156,Z2965,Z2965⟩⟩,⟨⟨Z335,Z4171,Z335,Z335⟩,⟨Z1348,Z5404,Z1348,Z1348⟩,⟨Z2224,(R (R Z6588 u55 55) u119 119),Z2224,Z2224⟩,⟨Z3146,(R (R Z7316 u55 55) u119 119),Z3146,Z3146⟩⟩,⟨⟨Z567,Z4735,Z567,Z567⟩,⟨(R u32 Z1576 32),Z5671,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),(R Z6791 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3372,(R Z7534 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z883,Z4938,Z883,Z883⟩,⟨Z1796,Z5994,Z1796,Z1796⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6952,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3863,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1159 21),Z5247,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2070 112),(R (R Z6280 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2998,(R Z7181 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z377,Z4275,Z377,Z377⟩,⟨Z1411,Z5467,Z1411,Z1411⟩,⟨Z2242,Z6664,Z2242,Z2242⟩,⟨Z3190,(R Z7383 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R Z640 u9 9),Z4770,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1628 32),Z5739,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),Z6873,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3427,Z7615,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5057,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1846 98),(R Z6042 u77 77),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7019,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3675⟩⟩,⟨⟨⟨Z275,Z3884,Z275,Z275⟩,⟨(R u32 Z1218 32),Z5277,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2130 u97 97),(R Z6348 u77 77),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3042,(R Z7226 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4367,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1456 96),Z5508,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),Z6704,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3261 u119 119),(R Z7422 u77 77),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z723 u74 74),Z4816,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),Z5785,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2464 48),Z6900,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3488,Z7784,Z3488,Z3488⟩⟩,⟨⟨Z1005,Z5083,Z1005,Z1005⟩,⟨(R u101 Z1901 101),(R (R Z6086 u55 55) u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z7047 u74 74),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3799,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1040,Z5146,Z1040,Z1040⟩,⟨(R u98 Z1963 98),(R (R Z6156 u55 55) u119 119),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2927 113),(R (R Z7103 u55 55) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z308,Z4107,Z308,Z308⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5362,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2201,Z6438,Z2201,Z2201⟩,⟨Z3103,(R Z7293 u77 77),Z3103,Z3103⟩⟩,⟨⟨Z542,Z4639,Z542,Z542⟩,⟨(R u96 Z1546 96),Z5576,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,Z6747,Z2348,Z2348⟩,⟨Z3327,(R (R Z7481 u77 77) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z773 u77 77),Z4915,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5871,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2500 49),Z6931,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3522,(R (R Z7829 u55 55) u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z184,Z3850,Z184,Z184⟩,⟨Z1114,Z5200,Z1114,Z1114⟩,⟨(R u48 Z2038 48),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2978,Z7160,Z2978,Z2978⟩⟩,⟨⟨(R Z347 u67 67),Z4187,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1377,Z5417,Z1377,Z1377⟩,⟨Z2229,Z6598,Z2229,Z2229⟩,⟨Z3154,(R Z7327 u118 118),Z3154,Z3154⟩⟩,⟨⟨(R Z612 u74 74),Z4740,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1580 32),Z5692,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),Z6817,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3385,(R Z7547 u118 118),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4969,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u97 97),(R Z6012 u118 118),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2604 113),(R (R Z6967 u55 55) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3869,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1191,Z5257,Z1191,Z1191⟩,⟨(R u112 Z2076 112),(R Z6298 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3009,(R (R Z7196 u74 74) u77 77),Z3009,Z3009⟩⟩,⟨⟨Z383,Z4315,Z383,Z383⟩,⟨(R u32 Z1425 32),Z5480,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),(R (R (R Z6676 u55 55) u118 118) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3207,(R Z7391 u118 118),Z3207,Z3207⟩⟩,⟨⟨Z676,Z4775,Z676,Z676⟩,⟨(R u32 Z1634 32),Z5745,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2429 112),(R (R Z6880 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3436,(R Z7626 u118 118),Z3436,Z3436⟩⟩,⟨⟨Z969,Z5061,Z969,Z969⟩,⟨Z1851,Z6048,Z1851,Z1851⟩,⟨Z2671,(R (R (R Z7027 u55 55) u118 118) u119 119),Z2671,Z2671⟩,Z3684⟩⟩,⟨⟨⟨Z282,Z3979,Z282,Z282⟩,⟨(R u96 Z1232 96),Z5293,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2135 u97 97),Z6373,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3046,(R (R (R Z7261 u55 55) u74 74) u119 119),Z3046,Z3046⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4395,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u21 Z1474 21),Z5537,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2287 112),Z6713,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7457 u55 55) u77 77) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z737,Z4848,Z737,Z737⟩,⟨(R u96 Z1654 96),Z5813,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),(R Z6904 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3495,(R Z7789 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z1016,Z5100,Z1016,Z1016⟩,⟨(R u101 Z1912 101),Z6094,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2748,Z7061,Z2748,Z2748⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨Z160,Z3823,Z160,Z160⟩,⟨(R u21 Z1046 21),Z5164,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1998 u37 37) u55 55),(R (R Z6174 u74 74) u77 77),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7141 u55 55) u119 119),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z316,Z4123,Z316,Z316⟩,⟨Z1307,Z5370,Z1307,Z1307⟩,⟨Z2205,Z6573,Z2205,Z2205⟩,⟨Z3108,(R (R Z7302 u77 77) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z550,Z4699,Z550,Z550⟩,⟨(R u96 Z1556 96),Z5586,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z6772,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,(R Z7486 u77 77),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4922,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5934 u118 118),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2508 113),(R Z6939 u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3533,(R (R Z7837 u55 55) u119 119),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3855,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1142 u85 85),Z5216,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2047 48),(R Z6230 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2989,(R Z7165 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R Z352 u67 67),Z4211,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1394,Z5436,Z1394,Z1394⟩,⟨Z2233,(R (R Z6638 u55 55) u119 119),Z2233,Z2233⟩,⟨Z3158,(R (R Z7366 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z620,Z4751,Z620,Z620⟩,⟨(R u96 Z1601 96),Z5706,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R (R Z6852 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,(R (R Z7562 u55 55) u119 119),Z3395,Z3395⟩⟩,⟨⟨Z926,Z4999,Z926,Z926⟩,⟨(R (R Z1817 u67 67) u97 97),Z6026,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2617 113),(R Z7004 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3651⟩⟩,⟨⟨⟨Z249,Z3875,Z249,Z249⟩,⟨(R (R Z1198 u85 85) u119 119),Z5262,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2105 u9 9),(R Z6328 u77 77),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7206 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z392,Z4335,Z392,Z392⟩,⟨(R u32 Z1432 32),Z5496,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),(R Z6688 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3233 u55 55),(R Z7402 u77 77),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z680,Z4780,Z680,Z680⟩,⟨(R u32 Z1642 32),Z5750,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),Z6887,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3446,Z7776,Z3446,Z3446⟩⟩,⟨⟨(R Z984 u81 81),Z5066,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 Z1856 98),Z6066,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2675,(R (R Z7031 u55 55) u119 119),Z2675,Z2675⟩,Z3701⟩⟩,⟨⟨⟨Z287,Z3995,Z287,Z287⟩,⟨(R u96 Z1241 96),Z5304,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2159,(R Z6384 u118 118),Z2159,Z2159⟩,⟨Z3050,(R Z7272 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z512,Z4411,Z512,Z512⟩,⟨(R u89 Z1505 89),Z5545,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2314,(R Z6726 u118 118),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7468 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z741,Z4875,Z741,Z741⟩,⟨(R u96 Z1658 96),Z5834,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),(R (R Z6912 u74 74) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3501,(R (R Z7793 u55 55) u119 119),Z3501,Z3501⟩⟩,⟨⟨Z1022,Z5107,Z1022,Z1022⟩,⟨(R u101 (R Z1922 u97 97) 101),(R Z6104 u74 74),(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨(R Z2757 u50 50),Z7066,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29508 ok29508)
