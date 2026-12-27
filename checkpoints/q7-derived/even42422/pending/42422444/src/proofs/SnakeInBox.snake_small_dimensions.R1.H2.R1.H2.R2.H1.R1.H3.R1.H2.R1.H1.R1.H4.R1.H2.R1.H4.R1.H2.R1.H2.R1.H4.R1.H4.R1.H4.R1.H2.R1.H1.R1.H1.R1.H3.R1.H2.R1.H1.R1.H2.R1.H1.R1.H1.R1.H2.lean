import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41449 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3440961) (lf 8781316789903305113614) (lf 1204363)) (node (lf 828759099802157192) (lf 1080980469741125716) (lf 111055640870950) (lf 828759099802157192)) (node (lf 128107668906121) (lf 7896026211044618059816) (lf 128107668906121) (lf 128107668906121)) (node (lf 1810593) (lf 945837294265974804) (lf 1810593) (lf 1810593))) (node (node (lf 5301985295) (lf 3309941) (lf 882786895388655636) (lf 5301985295)) (node (lf 168228903354419) (lf 6346382606463792283672) (lf 9076870052035007725642) (lf 168228903354419)) (node (lf 5436465225) (lf 9297996778346138517550) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161131920359472) (lf 10804871206) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 5838725143) (lf 1080953530968047640) (lf 1107970178647539734) (lf 5838725143)) (node (lf 33539064487979) (lf 9371657643955939688476) (lf 33539064487979) (lf 33539064487979)) (node (lf 8117540287063797563540) (lf 8855419042361449857082) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775554777) (lf 1157559260625666158) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1302559) (lf 900815593925050414) (lf 882790193923702810) (lf 1302559)) (node (lf 516129) (lf 7379454321087469649950) (lf 516129) (lf 516129)) (node (lf 999919527894007962) (lf 666609719321985036) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375377) (lf 1044909887320309768) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926016521) (lf 3244363) (lf 7231817309306648477710) (lf 40134926016521)) (node (lf 11068316686594672459788) (lf 1135043456478969976) (lf 1071972167417741350) (lf 11068316686594672459788)) (node (lf 1679437) (lf 9372062974519473537064) (lf 1679437) (lf 1679437)) (node (lf 1621361843598065704) (lf 17247322134) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 927837191354310794) (lf 3309947) (lf 738671705568083988) (lf 927837191354310794)) (node (lf 93091568025198314593222676) (lf 8043492068447412797464) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 9372026949020989390894) (lf 16174948553) (lf 16174948553)) (node (lf 1675405039931916340) (lf 17247387690) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1269787) (lf 981874339434151964) (lf 130849265991702) (lf 1269787)) (node (lf 12617998490) (lf 9371720694350722990108) (lf 12617998490) (lf 12617998490)) (node (lf 16577650899) (lf 9371927886321861476428) (lf 16577650899) (lf 16577650899)) (node (lf 8389484635) (lf 8559928836122088685576) (lf 8389484635) (lf 8389484635))) (node (node (lf 855771900802187406) (lf 963869287243235380) (lf 7748542322750639390746) (lf 855771900802187406)) (node (lf 1548465) (lf 8855220868584682405918) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 1157540562351046668) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 9003056017858387312648) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13624369291) (lf 3391829) (lf 1071934784022036494) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 6420178585559972954128) (lf 1098986069003108394) (lf 91277957943850287122137102)) (node (lf 14027432077) (lf 8043618180232095678508) (lf 14027432077) (lf 14027432077)) (node (lf 16980517069) (lf 141297579278362) (lf 16980517069) (lf 16980517069))) (node (node (lf 7674638256168252833928) (lf 734170311808974864) (lf 81367216242708) (lf 7674638256168252833928)) (node (lf 65424633159703) (lf 7600842268271616311320) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089990970954121427) (lf 9371900851529957670964) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827109511255) (lf 141300800766002) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008776339) (lf 1116982328389730334) (lf 135247849472022) (lf 102815008776339)) (node (lf 16980091067) (lf 7527109337371195686940) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 9372063014101892137072) (lf 16711885015) (lf 16711885015)) (node (lf 16980353213) (lf 74770146312200) (lf 16980353213) (lf 16980353213))) (node (node (lf 29140078370853) (lf 1144014371850010678) (lf 90163309264932) (lf 29140078370853)) (node (lf 178126521466949) (lf 9297996769550045495326) (lf 178126521466949) (lf 178126521466949)) (node (lf 6375989279) (lf 88520215904270) (lf 6375989279) (lf 6375989279)) (node (lf 3227941) (lf 693631310979350540) (lf 3227941) (lf 3227941)))) (node (node (node (lf 95118293082253) (lf 3228003) (lf 7748515294555805351950) (lf 95118293082253)) (node (lf 7583703085) (lf 6862999522521609830416) (lf 1107996566926999602) (lf 7583703085)) (node (lf 16040730831) (lf 6862999539014284247086) (lf 16040730831) (lf 16040730831)) (node (lf 69826438094895) (lf 90170758316068) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136283283) (lf 1134996725959720976) (lf 9002920916466635718676) (lf 117110136283283)) (node (lf 8120639541) (lf 9371909843336049639448) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771155) (lf 9371909859828724056118) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805995245751) (lf 1157559257807093828) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127537679366701088780) (lf 1134999476013858856) (lf 738675004102967322) (lf 85837127537679366701088780)) (node (lf 8523341871) (lf 9371873816738053865500) (lf 8523341871) (lf 8523341871)) (node (lf 6107586635) (lf 88519813152776) (lf 6107586635) (lf 6107586635)) (node (lf 2105599) (lf 8560027915313891016712) (lf 2105599) (lf 2105599))) (node (node (lf 31338833174565) (lf 1117002669690388552) (lf 7748542328248197529636) (lf 31338833174565)) (node (lf 12101532535098593321028) (lf 7822194198753371848744) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 761945) (lf 1157515274120101908) (lf 761945) (lf 761945)) (node (lf 3457325) (lf 76969169731596) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 122889) (lf 3547567) (lf 78067875889166) (lf 122889)) (node (lf 1044936280432255112) (lf 981902377450422358) (lf 134148203626534) (lf 1044936280432255112)) (node (lf 12175328519692063703115) (lf 8043618178033072422952) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2105553) (lf 1098959680723755028) (lf 2105553) (lf 2105553))) (node (node (lf 113809185431691) (lf 3277175) (lf 1098959680723664916) (lf 113809185431691)) (node (lf 33538661834789) (lf 7526974227183351070744) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965261) (lf 9298059828740921819182) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 107756703236129) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13745439023113) (lf 734173611149213724) (lf 909817289648668694) (lf 13745439023113)) (node (lf 4228341811) (lf 7527028272577902870556) (lf 4228341811) (lf 4228341811)) (node (lf 9003002018649834291348) (lf 9298239979323086733370) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905641238745) (lf 630578717172793352) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696870927) (lf 963865988708352046) (lf 1098962979258712090) (lf 34636696870927)) (node (lf 466993) (lf 6862963501421172195358) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 725164211797442572) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 945830694041829384) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110512261177481) (lf 3391821) (lf 9002704740385986658318) (lf 110512261177481)) (node (lf 12684992677) (lf 5829855753602429288464) (lf 1108013059601661990) (lf 12684992677)) (node (lf 100344237589254090412032012) (lf 6862999537914772619308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835670185) (lf 141301337702422) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 7748371182666264117268) (lf 82209907429036952849072140)) (node (lf 846777897163456660) (lf 6346436649659320827928) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728595) (lf 6863008549512073887796) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 115459526115370) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50031738740763) (lf 756694358199435294) (lf 107756703268886) (lf 50031738740763)) (node (lf 4094124077) (lf 6862999529118679597084) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 9372081009808703979598) (lf 5973401685) (lf 5973401685)) (node (lf 8523702331) (lf 6051198663690790535176) (lf 8523702331) (lf 8523702331))) (node (node (lf 999903581619609742) (lf 1135006073083625524) (lf 9002956948562189631514) (lf 999903581619609742)) (node (lf 1515681) (lf 7896017198347805163550) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 725160913396727822) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 639588115450806284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42333143965709) (lf 3424599) (lf 882783596853936142) (lf 42333143965709)) (node (lf 130854635831471) (lf 7526983229984559317008) (lf 1107996566926999594) (lf 130854635831471)) (node (lf 14832738445) (lf 8043699245025388494892) (lf 14832738445) (lf 14832738445)) (node (lf 16913400012) (lf 882794047985975322) (lf 16913400012) (lf 16913400012))) (node (node (lf 115459056894099) (lf 783715955024183312) (lf 1071938082556952596) (lf 115459056894099)) (node (lf 135252682408119) (lf 7896017195049270280216) (lf 135252682408119) (lf 135252682408119)) (node (lf 1089990970954113170) (lf 9372080995515052818484) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1684415537923154006) (lf 141302814277682) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 8043492070650799079562) (lf 783718705078321192) (lf 1107993268392067094) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 8043618171436002656284) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 88520082333708) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711701987074490430) (lf 1071931485487022088) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 99517413531813) (lf 954865386523361338) (lf 1044925280483098660) (lf 99517413531813)) (node (lf 13691846853) (lf 8043708244528061857822) (lf 13691846853) (lf 13691846853)) (node (lf 17114587355) (lf 1157532865903755278) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 7748326142271943819276) (lf 3211559) (lf 3211559)))) (node (node (node (lf 774704907479523466) (lf 3211625) (lf 9002920913168100835342) (lf 774704907479523466)) (node (lf 11879702701) (lf 7822257235954015617040) (lf 1108000964973576242) (lf 11879702701)) (node (lf 16040714443) (lf 7379517380278345973806) (lf 16040714443) (lf 16040714443)) (node (lf 132507191861423) (lf 141298250367012) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117110136348821) (lf 756694357796782104) (lf 9003056024455457079316) (lf 117110136348821)) (node (lf 12416639157) (lf 6198817663272125448220) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785941) (lf 9150666024534118629430) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117028513516011702) (lf 1157552661139882058) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 86322065875085) (lf 819749701120606252) (lf 7748371185964799000602) (lf 86322065875085)) (node (lf 12819325087) (lf 9371900838335818137628) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 909815644542287880) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 74769609572360) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241161) (lf 954875282128011340) (lf 9002956954059747770404) (lf 57727112241161)) (node (lf 14027399365) (lf 7600842277067709333544) (lf 14027399365) (lf 14027399365)) (node (lf 729169) (lf 141297176592404) (lf 729169) (lf 729169)) (node (lf 3162419) (lf 909804095509250060) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 319503) (lf 3293509) (lf 909805195020648462) (lf 319503)) (node (lf 1342130966160048171) (lf 1144031964036055126) (lf 1071964470836232230) (lf 1342130966160048171)) (node (lf 120410416455883) (lf 8043699242826365239336) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990819) (lf 1157560354097512468) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 3449251) (lf 693635709294297108) (lf 96217938911371)) (node (lf 64324987412517) (lf 6198817661073102192664) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965201) (lf 9371873826633658515502) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 141300800765990) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107194376) (lf 810737553593761820) (lf 1098968476816801814) (lf 84628054252200188107194376)) (node (lf 3959840811) (lf 9371702679952213475356) (lf 3959840811) (lf 3959840811)) (node (lf 65427317907479) (lf 9372080998813587701818) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812360920) (lf 8559919828922833928200) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 52228882882575) (lf 1135002774548742190) (lf 945840589646479386) (lf 52228882882575)) (node (lf 1056817) (lf 7822194193255813709854) (lf 1056817) (lf 1056817)) (node (lf 6241820701) (lf 88520081588236) (lf 6241820701) (lf 6241820701)) (node (lf 3293461) (lf 1107960283043086344) (lf 3293461) (lf 3293461)))) (node (node (node (lf 109962438246537) (lf 3359055) (lf 8560027918612425900046) (lf 109962438246537)) (node (lf 1433647) (lf 7600743184681767469072) (lf 107756703334442) (lf 1433647)) (node (lf 14027432139) (lf 9150395803058917769260) (lf 14027432139) (lf 14027432139)) (node (lf 136355079848104) (lf 141303619682326) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 114908697059469) (lf 3539325) (lf 81367216209940) (lf 114908697059469)) (node (lf 1098981675319459988) (lf 7822176175558769311768) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 185823505580115) (lf 7822257255745224917044) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905641074869) (lf 130852689133610) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87421711769739) (lf 819744752982736926) (lf 130849266024470) (lf 87421711769739)) (node (lf 4094074909) (lf 8043591149838238384156) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 9372026971011221946454) (lf 5973385289) (lf 5973385289)) (node (lf 1702428835981246522) (lf 7748299118475156291592) (lf 1702428835981246522) (lf 1702428835981246522))) (node (node (lf 270361) (lf 918834390481076278) (lf 90163309232164) (lf 270361)) (node (lf 2105505) (lf 7379535385880762466334) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 725164211931660302) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 6051198665889813790732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1207006484530069517) (lf 3408225) (lf 1098956382188945422) (lf 1207006484530069517)) (node (lf 130854635823246) (lf 9297870661063897497616) (lf 945863679390810162) (lf 130854635823246)) (node (lf 61028197556239) (lf 9298113870836938735660) (lf 61028197556239) (lf 61028197556239)) (node (lf 16913105068) (lf 1157540563290570778) (lf 16913105068) (lf 16913105068))) (node (node (lf 46732801155093) (lf 900809545336029200) (lf 945837291111596052) (lf 46732801155093)) (node (lf 16510337207) (lf 7896026202248525037592) (lf 16510337207) (lf 16510337207)) (node (lf 64327135158341) (lf 8855337975369133785142) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672243) (lf 141303619682354) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8043618172539877081226) (lf 900812295390167080) (lf 1107996566926999574) (lf 8043618172539877081226)) (node (lf 4228341815) (lf 9371783744745506291740) (lf 4228341815) (lf 4228341815)) (node (lf 9150562459341049888920) (lf 134151224172660) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153061708849987774) (lf 693629112224530440) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 98967590576290) (lf 1116994973108994106) (lf 909817289648783396) (lf 98967590576290)) (node (lf 14362984648) (lf 9150566932148176764958) (lf 14362984648) (lf 14362984648)) (node (lf 14967038111) (lf 1157552657113350158) (lf 14967038111) (lf 14967038111)) (node (lf 3506473) (lf 76968632827916) (lf 3506473) (lf 3506473)))) (node (node (node (lf 918828892453732493) (lf 3408241) (lf 9076743918260092289038) (lf 918828892453732493)) (node (lf 11879686313) (lf 9297996761853464100880) (lf 1108016358136594482) (lf 11879686313)) (node (lf 131405532717199) (lf 9297978763947629002798) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957436039342) (lf 1157536165915082788) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 954862087519248530) (lf 819744752580083736) (lf 84665214124054) (lf 954862087519248530)) (node (lf 12416622761) (lf 6862900449926877265948) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771141) (lf 8043681238323460374586) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393833) (lf 1157552661676752978) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121506572230797) (lf 954857689941966892) (lf 882790193923670042) (lf 121506572230797)) (node (lf 17114325175) (lf 9298140883638609985564) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 1157555955245629448) (lf 122610245066907) (lf 122610245066907)) (node (lf 3416479) (lf 1044909887320277000) (lf 3416479) (lf 3416479))) (node (node (lf 57728185999369) (lf 1135019267223158860) (lf 107756703268902) (lf 57728185999369)) (node (lf 15638077641) (lf 6715425583125804515368) (lf 15638077641) (lf 15638077641)) (node (lf 1827037) (lf 141297176690708) (lf 1827037) (lf 1827037)) (node (lf 3326259) (lf 9076707888363561631756) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 2751602697) (lf 3457353) (lf 1107963581577740302) (lf 2751602697)) (node (lf 26941055131685) (lf 1144034163059310682) (lf 1071967769371164710) (lf 26941055131685)) (node (lf 981897982156300426) (lf 9371900844932887904296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 66528037642281) (lf 10804838422) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 783713206245908618) (lf 3187075) (lf 7748326146669990330388) (lf 783713206245908618)) (node (lf 64325524299813) (lf 6862900447727854010392) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448465) (lf 9298140893534214635566) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 141303216980006) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972865490711117960) (lf 918823944650850332) (lf 107756703236118) (lf 972865490711117960)) (node (lf 104466222637210) (lf 7822194192156302082076) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415315) (lf 9298113888429124780108) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854496202495295672) (lf 639585916427550728) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86441664369572614550765582) (lf 900818892459933748) (lf 1107970178647736346) (lf 86441664369572614550765582)) (node (lf 1564849) (lf 7379481342685233922078) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 88520081686540) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 8560235080896750436360) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10403029131) (lf 3227987) (lf 882783596853903374) (lf 10403029131)) (node (lf 25841409253391) (lf 8043483056850111528976) (lf 130849266090026) (lf 25841409253391)) (node (lf 112713566560397) (lf 7822239236948668891180) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960491) (lf 88521021112346) (lf 7449960491) (lf 7449960491))) (node (node (lf 97316510998665) (lf 3441023) (lf 1044916484390043668) (lf 97316510998665)) (node (lf 34638307680295) (lf 7822194189957278826520) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211795902611) (lf 7896125296833490157620) (lf 118211795902611) (lf 118211795902611)) (node (lf 1117027414004367540) (lf 141303753916458) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 120407060603027) (lf 927831144039825438) (lf 111055640870934) (lf 120407060603027)) (node (lf 8389107741) (lf 7822239228152575868956) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 9372026973210245202010) (lf 5973286937) (lf 5973286937)) (node (lf 8389566525) (lf 693629111150755848) (lf 8389566525) (lf 8389566525))) (node (node (lf 1319065) (lf 981884785264377910) (lf 1044925280483065892) (lf 1319065)) (node (lf 1459212463857270853) (lf 7896044219945569435678) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054863) (lf 88520215805966) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 693631310174011404) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112709673787531) (lf 3514795) (lf 945833992576712718) (lf 112709673787531)) (node (lf 3288719377) (lf 7895981161854204739600) (lf 945866977925742642) (lf 3288719377)) (node (lf 12322920488879407095822) (lf 9371927868729675431980) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 69826572574799) (lf 1157555956453589018) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 86321931657363) (lf 963859940119330832) (lf 1107966880112853012) (lf 86321931657363)) (node (lf 3825655833) (lf 9297996766251510611992) (lf 3825655833) (lf 3825655833)) (node (lf 64327135043605) (lf 7896125297933001785398) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672183) (lf 1157552660737228868) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 51129237069845) (lf 963862690173468712) (lf 1108013059601661974) (lf 51129237069845)) (node (lf 4228309039) (lf 8043699236229295472668) (lf 4228309039) (lf 4228309039)) (node (lf 51133398212635) (lf 1157506477221642248) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056895) (lf 738665108498317320) (lf 1056895) (lf 1056895))) (node (node (lf 3691372583) (lf 927851485340483656) (lf 1107975676205875236) (lf 3691372583)) (node (lf 1646665) (lf 9372080983420424912926) (lf 1646665) (lf 1646665)) (node (lf 778333) (lf 1157560353694859278) (lf 778333) (lf 778333)) (node (lf 3260715) (lf 1044912086343532556) (lf 3260715) (lf 3260715)))) (node (node (node (lf 43432789811215) (lf 3506545) (lf 738671705165316116) (lf 43432789811215)) (node (lf 16174686377) (lf 9372062961325334003728) (lf 8781596042767016542276) (lf 16174686377)) (node (lf 131406606491791) (lf 7822257252446690033710) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577380161132323209296) (lf 1157555957124677668) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 47830836387863) (lf 927831143637172248) (lf 945840589646282774) (lf 47830836387863)) (node (lf 16711622825) (lf 8043492070646436053020) (lf 16711622825) (lf 16711622825)) (node (lf 121510330671253) (lf 8855364999165921312826) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445950812216) (lf 1157559258746617938) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117288054694580748428) (lf 1135001675037114412) (lf 1071941381091803162) (lf 8117288054694580748428)) (node (lf 9371806279240076607646) (lf 9372080982320913285148) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8191345281055680184474) (lf 639588115115261964) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3547567) (lf 74770146476040) (lf 3547567) (lf 3547567))) (node (node (lf 97318121808009) (lf 1135020366734786638) (lf 130849266024486) (lf 97318121808009)) (node (lf 15638012041) (lf 9371756729744811786280) (lf 15638012041) (lf 15638012041)) (node (lf 1826977) (lf 909815645347594260) (lf 1826977) (lf 1826977)) (node (lf 3391803) (lf 666610812995141646) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 1335435) (lf 3473729) (lf 9002677718788222386190) (lf 1335435)) (node (lf 1044936280432255140) (lf 1117009266760155220) (lf 115454224252966) (lf 1044936280432255140)) (node (lf 8560262142083443753096) (lf 8855256902879259574312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1777873) (lf 1157540562887917588) (lf 1777873) (lf 1777873))) (node (node (lf 43433863667727) (lf 3162487) (lf 909808493555531796) (lf 43433863667727)) (node (lf 168229171789875) (lf 6420169582758764707864) (lf 9003083092232709718120) (lf 168229171789875)) (node (lf 7583965263) (lf 9371783754641110941742) (lf 7583965263) (lf 7583965263)) (node (lf 16175194345) (lf 8657387558) (lf 16175194345) (lf 16175194345))) (node (node (lf 47832447049751) (lf 1116982327987077144) (lf 90162503909398) (lf 47832447049751)) (node (lf 4094124075) (lf 6346436651858344083484) (lf 4094124075) (lf 4094124075)) (node (lf 9003002018649834406036) (lf 9150566947541339553850) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775554745) (lf 1157560360137310318) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 17044242358287) (lf 918829992434565166) (lf 909811792090578970) (lf 17044242358287)) (node (lf 499769) (lf 7895963155152276619294) (lf 499769) (lf 499769)) (node (lf 1810525) (lf 1157506477490077708) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 1098953083654062088) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926082057) (lf 3260747) (lf 7453178238191565750286) (lf 40134926082057)) (node (lf 11879686309) (lf 1144050655733727352) (lf 1098993765584617510) (lf 11879686309)) (node (lf 44535388921925) (lf 9372080988917983051816) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 17247387670) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187857) (lf 3342715) (lf 738671706104954900) (lf 1187857)) (node (lf 134702591025301) (lf 9150296712871999160344) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027399313) (lf 9298276001523035996206) (lf 14027399313) (lf 14027399313)) (node (lf 1675407238955171892) (lf 107762944606250) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 32437673631771) (lf 1080953531236483100) (lf 134148203528214) (lf 32437673631771)) (node (lf 12752216218) (lf 6862972507520915324956) (lf 12752216218) (lf 12752216218)) (node (lf 16577716439) (lf 9372081008709192351820) (lf 16577716439) (lf 16577716439)) (node (lf 8389484603) (lf 8781289765007005958152) (lf 8389484603) (lf 8389484603))) (node (node (lf 999887088878043278) (lf 981883685752750132) (lf 8781559990880253329434) (lf 999887088878043278)) (node (lf 1548449) (lf 6715425577628246376478) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 1157555955514064908) (lf 16980353237) (lf 16980353237)) (node (lf 3277083) (lf 9076842994153359736840) (lf 3277083) (lf 3277083)))) (node (node (node (lf 909811796654784651) (lf 3424597) (lf 1098956382188912654) (lf 909811796654784651)) (node (lf 131403519221903) (lf 6641539514444890226704) (lf 945866977925742634) (lf 131403519221903)) (node (lf 14832738501) (lf 9371783753541599313964) (lf 14832738501) (lf 14832738501)) (node (lf 16980517037) (lf 88521021210650) (lf 16980517037) (lf 16980517037))) (node (node (lf 10403094675) (lf 734173610343907344) (lf 882786895388819476) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 6715425574329711493144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 981902380739747986) (lf 9371909858729212428340) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827109511223) (lf 115454224252961) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407194820755) (lf 1134996726899245086) (lf 909834881834975254) (lf 120407194820755)) (node (lf 12685058221) (lf 7600896313666168111132) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 9372081028500401651824) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609204125884) (lf 909801896485765128) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 160531650773029) (lf 900822190994817082) (lf 882795691481841700) (lf 160531650773029)) (node (lf 117111747322053) (lf 9371783745845017919518) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 141296774037518) (lf 8523603999) (lf 8523603999)) (node (lf 3260709) (lf 693631311247785996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112710479126669) (lf 3260771) (lf 8781532962685419290638) (lf 112710479126669)) (node (lf 3288670225) (lf 6863008529720864587792) (lf 1044950569250865202) (lf 3288670225)) (node (lf 14027448463) (lf 8855247898978539700270) (lf 14027448463) (lf 14027448463)) (node (lf 13503584176538449985582) (lf 90168610832420) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 99516339658901) (lf 1144003925214478352) (lf 8560235087493820203028) (lf 99516339658901)) (node (lf 3825541145) (lf 9372026936926361485336) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530389) (lf 9150566945342316298294) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310192311) (lf 1157560357318737988) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736280084) (lf 1144006675268616232) (lf 738675004639838234) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 7896161312436369653788) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 141296371286024) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105597) (lf 8781388844198808289288) (lf 2105597) (lf 2105597))) (node (node (lf 22542605918217) (lf 1135017068199903304) (lf 8781559996377811468324) (lf 22542605918217)) (node (lf 12101532535098123517960) (lf 7895981175048344272936) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 761937) (lf 81366410862612) (lf 761937) (lf 761937)) (node (lf 3506477) (lf 945832893065019404) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 188425) (lf 3178821) (lf 78068144324622) (lf 188425)) (node (lf 8560118009301034107016) (lf 1080981569252753494) (lf 135247849472038) (lf 8560118009301034107016)) (node (lf 1486246156383649867) (lf 9371783751342576058408) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1712289) (lf 1098966829697499156) (lf 1712289) (lf 1712289))) (node (node (lf 96217938927759) (lf 3375481) (lf 1107966880112623636) (lf 96217938927759)) (node (lf 33538661834773) (lf 7822122132363240767512) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448785) (lf 9371846805035894243374) (lf 5436448785) (lf 5436448785)) (node (lf 16175145169) (lf 107762944606246) (lf 16175145169) (lf 16175145169))) (node (node (lf 84626873552489231146975240) (lf 756694358065217564) (lf 945846087204503574) (lf 84626873552489231146975240)) (node (lf 4228341803) (lf 7822176177757792567324) (lf 4228341803) (lf 4228341803)) (node (lf 1761367) (lf 9372026955618059157562) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 630578717441228808) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52228882915343) (lf 981880387217866798) (lf 1107970178647670810) (lf 52228882915343)) (node (lf 466977) (lf 7379472335485979164702) (lf 466977) (lf 466977)) (node (lf 6241869853) (lf 1157509776025010188) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 1044909887320375304) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261243017) (lf 3440973) (lf 738668406764765198) (lf 110512261243017)) (node (lf 11611185293) (lf 6346364587667236257808) (lf 1099009158747635750) (lf 11611185293)) (node (lf 12249052440094493458444) (lf 7527082324569524437036) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136355549880520) (lf 141302814277654) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 82209907429036952849072136) (lf 3441021) (lf 8560027921910960783380) (lf 82209907429036952849072136)) (node (lf 1098981675520925860) (lf 6641584554839210524696) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 50033618231379) (lf 7527091336166825705524) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706483601589) (lf 141301337702442) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1270064576834273307) (lf 774708756708950046) (lf 111055640805398) (lf 1270064576834273307)) (node (lf 4094124061) (lf 7527082315773431414812) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 9372026969911710318676) (lf 5973401673) (lf 5973401673)) (node (lf 8523571259) (lf 666607514191822856) (lf 8523571259) (lf 8523571259))) (node (node (lf 1318945) (lf 1144013272338382900) (lf 9076843004048964386842) (lf 1318945)) (node (lf 2105529) (lf 8043591150937750011934) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 1157506477624295438) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 639588115719241740) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217707533) (lf 3539287) (lf 909805195020812302) (lf 42334217707533)) (node (lf 130853696299150) (lf 7822131135164449013776) (lf 1071972167417741354) (lf 130853696299150)) (node (lf 8117504253868195217548) (lf 9371864818334892130348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16913399980) (lf 909815645750247450) (lf 16913399980) (lf 16913399980))) (node (node (lf 1220629) (lf 810737552788455440) (lf 1098959680723828756) (lf 1220629)) (node (lf 135252682408119) (lf 8043591147639215128600) (lf 135252682408119) (lf 135252682408119)) (node (lf 1744981) (lf 8043618185729653817398) (lf 1744981) (lf 1744981)) (node (lf 1684415537923153974) (lf 141303216980018) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 8043618172539944263826) (lf 810740302842593320) (lf 945866977925742614) (lf 8043618172539944263826)) (node (lf 16980091053) (lf 8855274910680699322396) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 141296773898254) (lf 16711885001) (lf 16711885001)) (node (lf 140204310388959) (lf 1098953083653898248) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 810742502202319010) (lf 963872585778118714) (lf 1071946878649974820) (lf 810742502202319010)) (node (lf 14228717765) (lf 8043735266125826129950) (lf 14228717765) (lf 14228717765)) (node (lf 14967070879) (lf 909815644944941070) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 738667307253137420) (lf 3326247) (lf 3326247)))) (node (node (node (lf 918820095555379338) (lf 3244399) (lf 9076707889463073259534) (lf 918820095555379338)) (node (lf 11879702697) (lf 7896044212248988041232) (lf 1071984262045827122) (lf 11879702697)) (node (lf 13893197967) (lf 7600878309163263246382) (lf 13893197967) (lf 13893197967)) (node (lf 140203773255855) (lf 90163309215777) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 810733705035423890) (lf 774708756306296856) (lf 9076897043945958047764) (lf 810733705035423890)) (node (lf 12416639145) (lf 6346391615862070296604) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 9372026953419035902006) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050661371592886) (lf 1157555959674814538) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 103914386186389) (lf 837764099630121004) (lf 9002749782979330211866) (lf 103914386186389)) (node (lf 17114325179) (lf 9371909845535072895004) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 1157540562082611208) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 74770146443272) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128485) (lf 981896879892283468) (lf 8781695104366632828964) (lf 57727649128485)) (node (lf 14564270277) (lf 8855220874082240544808) (lf 14564270277) (lf 14564270277)) (node (lf 729121) (lf 88520618491924) (lf 729121) (lf 729121)) (node (lf 3227955) (lf 945832893065084940) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 319511) (lf 3342661) (lf 945833992576483342) (lf 319511)) (node (lf 1342130966965354539) (lf 1080983768276009050) (lf 1098986069003108390) (lf 1342130966965354539)) (node (lf 113813212455051) (lf 9371864816135868874792) (lf 113813212455051) (lf 113813212455051)) (node (lf 1982626) (lf 88521021014038) (lf 1982626) (lf 1982626))) (node (node (lf 113810124955787) (lf 3473785) (lf 693635709831168020) (lf 113810124955787)) (node (lf 64324987412501) (lf 6346391613663047041048) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448525) (lf 9371900848231422787630) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 141301337702438) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 819744752848519196) (lf 1107975676205760534) (lf 101715094446217)) (node (lf 3959840795) (lf 6641602571436743295004) (lf 3959840795) (lf 3959840795)) (node (lf 103367511432038939215151126) (lf 9372026963314640552008) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360888) (lf 639585915353808904) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86440483642843358226989070) (lf 1144009973803499566) (lf 1044919782925025306) (lf 86440483642843358226989070)) (node (lf 96718788214909369626001440) (lf 8043555122140730982430) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 141296639721484) (lf 8389369933) (lf 8389369933)) (node (lf 3326229) (lf 7748515291257270468616) (lf 3326229) (lf 3326229)))) (node (node (node (lf 109962438312073) (lf 3408207) (lf 8781388847497343172622) (lf 109962438312073)) (node (lf 26941189349415) (lf 5829873768000938803216) (lf 111055640870954) (lf 26941189349415)) (node (lf 114912724082829) (lf 9297969755648862617644) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621220008) (lf 141303753916438) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 97316511015049) (lf 3359103) (lf 882786895388786708) (lf 97316511015049)) (node (lf 9002857885867424645268) (lf 7895963151853741735960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 185823505596499) (lf 7896044232040197341236) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664330421) (lf 141303216980010) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 102815008792731) (lf 837759151492251678) (lf 134148203560982) (lf 102815008792731)) (node (lf 8389107765) (lf 9371756723147742019612) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 9372062999808240975958) (lf 8120901717) (lf 8120901717)) (node (lf 1702429935492874298) (lf 8559955857719852957704) (lf 1702429935492874298) (lf 1702429935492874298))) (node (node (lf 270353) (lf 927841589735833654) (lf 882795691481808932) (lf 270353)) (node (lf 9445588753034933305504) (lf 7527109338470707314718) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 1157509776159227918) (lf 6376087631) (lf 6376087631)) (node (lf 3522845) (lf 666609713215078412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1207006484530167821) (lf 3440993) (lf 1107963581577904142) (lf 1207006484530167821)) (node (lf 1450033) (lf 6420223621556246741008) (lf 1044942872669356082) (lf 1450033)) (node (lf 61029271330831) (lf 9371900847131911159852) (lf 61029271330831) (lf 61029271330831)) (node (lf 1957999) (lf 1044923634571608090) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 918823943845543952) (lf 1044916484390141972) (lf 46732801187861)) (node (lf 1515577) (lf 9371765728147973521432) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 9150485880549023481910) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775538391) (lf 141303753916466) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1286173) (lf 918826693899681832) (lf 1071972167417741334) (lf 1286173)) (node (lf 4228341807) (lf 8043681221830785957916) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 725156514947497992) (lf 1794139) (lf 1794139)) (node (lf 1153061708313116862) (lf 693629112761401352) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 30239724216359) (lf 1135009371618508858) (lf 945846087204618276) (lf 30239724216359)) (node (lf 1687752) (lf 9298140884738121613342) (lf 1687752) (lf 1687752)) (node (lf 17114587343) (lf 1071945231530573838) (lf 17114587343) (lf 17114587343)) (node (lf 3522857) (lf 76969169698828) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1171471) (lf 3441009) (lf 8781695092272004923406) (lf 1171471)) (node (lf 11879686289) (lf 9371783738148436525072) (lf 1108019656671526962) (lf 11879686289)) (node (lf 16040845519) (lf 9371765740242601426990) (lf 16040845519) (lf 16040845519)) (node (lf 1144046262788145326) (lf 945846087204503585) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 954862087519273109) (lf 837759151089598488) (lf 84665750994966) (lf 954862087519273109)) (node (lf 12416622745) (lf 7379409283991684235292) (lf 12416622745) (lf 12416622745)) (node (lf 119311307415701) (lf 7822338323837052616762) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528306077785) (lf 1157555960211685458) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506572181645) (lf 963864889196724268) (lf 909811792090546202) (lf 121506572181645)) (node (lf 12819226783) (lf 9371927859933582409756) (lf 12819226783) (lf 12819226783)) (node (lf 122610245001371) (lf 1098966828892192776) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 1071931485487153160) (lf 3449251) (lf 3449251))) (node (node (lf 89462576903014139050622984) (lf 981897979403911246) (lf 111055640805414) (lf 89462576903014139050622984)) (node (lf 14027399305) (lf 7527082322370501181480) (lf 14027399305) (lf 14027399305)) (node (lf 1827033) (lf 882786895388745748) (lf 1827033) (lf 1827033)) (node (lf 3391797) (lf 8781596011980690964492) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 4899282953) (lf 3490121) (lf 693632410490978318) (lf 4899282953)) (node (lf 24741897609229) (lf 1117024659922944112) (lf 1098989367538040870) (lf 24741897609229)) (node (lf 113263389532298) (lf 9371909852132142661672) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129453998121) (lf 8657354774) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927828394321764490) (lf 3219847) (lf 8781343814799604269076) (lf 927828394321764490)) (node (lf 64324987297813) (lf 7379409281792660979736) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 9371927869829187059758) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 141303619682342) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 972878685320454292) (lf 927831143905607708) (lf 111055640772630) (lf 972878685320454292)) (node (lf 12752224443) (lf 7895981168451274506268) (lf 12752224443) (lf 12752224443)) (node (lf 16577667287) (lf 9371900864724097204300) (lf 16577667287) (lf 16577667287)) (node (lf 8523849835) (lf 639585916695986184) (lf 8523849835) (lf 8523849835))) (node (node (lf 105014032031887) (lf 918833290969448500) (lf 7453367395972985421850) (lf 105014032031887)) (node (lf 1564833) (lf 7527055295275178770462) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 882782497342234636) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 9002956938666584981512) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13624254603) (lf 3277139) (lf 909805195020779534) (lf 13624254603)) (node (lf 61026049810471) (lf 9371648630159615164432) (lf 134148203626538) (lf 61026049810471)) (node (lf 14832738507) (lf 7896026213243641315372) (lf 14832738507) (lf 14832738507)) (node (lf 876619) (lf 84671052693530) (lf 876619) (lf 876619))) (node (node (lf 7674566190327676371080) (lf 3473791) (lf 1071938082556919828) (lf 7674566190327676371080)) (node (lf 30239992635415) (lf 7895981166252251250712) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410819158163) (lf 9371864822732938641460) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135041812513849524) (lf 107762944606258) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 102814874558603) (lf 954852741804097566) (lf 115454224252950) (lf 102814874558603)) (node (lf 12685107381) (lf 8043600157037493141532) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 9298276025712291807322) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025498824769596) (lf 738665108095549448) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319057) (lf 1080963977066709046) (lf 1071946878649942052) (lf 1319057)) (node (lf 1459212463857270853) (lf 8043618172535514284062) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604055) (lf 141296773939214) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 76968364261388) (lf 3490079) (lf 3490079)))) (node (node (node (lf 95118293049483) (lf 3539297) (lf 1071934784022134798) (lf 95118293049483)) (node (lf 7583703087) (lf 9371720687753653223440) (lf 1044946171204288562) (lf 7583703087)) (node (lf 14027448523) (lf 9372026947921477763116) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574767) (lf 1098966830100152346) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516071190675) (lf 981874338628845584) (lf 9076680871163843870740) (lf 99516071190675)) (node (lf 8120639543) (lf 9371783742546483036184) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400632852) (lf 8043699250522946633782) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775308983) (lf 1157555959272161348) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 33537051025421) (lf 981877088682983464) (lf 1108016358136594454) (lf 33537051025421)) (node (lf 4228309023) (lf 9298077833243826683932) (lf 4228309023) (lf 4228309023)) (node (lf 52232909905995) (lf 88519813021704) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056893) (lf 738665109035188232) (lf 1056893) (lf 1056893))) (node (node (lf 1324087980348211239) (lf 954873083104755784) (lf 7453367401470543560740) (lf 1324087980348211239)) (node (lf 44535120437257) (lf 6641602578033813061672) (lf 44535120437257) (lf 44535120437257)) (node (lf 778329) (lf 141297176461332) (lf 778329) (lf 778329)) (node (lf 3309867) (lf 1071933684510408716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 43433863553039) (lf 3539313) (lf 81366410772500) (lf 43433863553039)) (node (lf 16174686353) (lf 9372080975723843518480) (lf 9003083072441500418116) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 8043618181331607306286) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323209264) (lf 1098968479837356068) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 3691192343) (lf 954852741401444376) (lf 1044919782924828694) (lf 3691192343)) (node (lf 16711622809) (lf 8855148809891132719132) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206549) (lf 9371873833230728282170) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445145505848) (lf 1157555961688080488) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939732) (lf 810743601377476654) (lf 1098962979258679322) (lf 8117414157133615939732)) (node (lf 516157) (lf 6346436652957855711262) (lf 516157) (lf 516157)) (node (lf 999920078253867162) (lf 725157614727577612) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 882780298319052808) (lf 3178765) (lf 3178765))) (node (node (lf 128104447385737) (lf 1144027565989544014) (lf 134148203560998) (lf 128104447385737)) (node (lf 128107132035269) (lf 7379517376979811090472) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810649) (lf 1157536164841340948) (lf 1810649) (lf 1810649)) (node (lf 3350935) (lf 666610813532012558) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1335443) (lf 3506497) (lf 693632409685639182) (lf 1335443)) (node (lf 1044931881915941000) (lf 1135023665269669972) (lf 127550328553510) (lf 1044931881915941000)) (node (lf 1663051) (lf 9150404808059149271080) (lf 1663051) (lf 1663051)) (node (lf 2105561) (lf 1157552657516003348) (lf 2105561) (lf 2105561))) (node (node (lf 87420906365067) (lf 3211639) (lf 945837291111366676) (lf 87420906365067)) (node (lf 168229171806259) (lf 6641530511643681980440) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465169) (lf 8855337970971087274030) (lf 5436465169) (lf 5436465169)) (node (lf 16175194321) (lf 17247322150) (lf 16175194321) (lf 16175194321))) (node (node (lf 5838921751) (lf 1134996726496591896) (lf 90162772344854) (lf 5838921751)) (node (lf 4094124059) (lf 6641584557038233780252) (lf 4094124059) (lf 4094124059)) (node (lf 9002984002601856041108) (lf 9298140900131284402234) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775456441) (lf 5239505895649074839560) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 34636696870935) (lf 927837191689322542) (lf 945840589646413850) (lf 34636696870935)) (node (lf 499761) (lf 8043537107742221467678) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 76968028717068) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 882780298319118344) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92919001391241) (lf 3293515) (lf 7748326143371455447054) (lf 92919001391241)) (node (lf 11879686285) (lf 1144052854756982908) (lf 1108000964973576230) (lf 11879686285)) (node (lf 42336231399437) (lf 7600842279266732589100) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 107756703195158) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9346855575561) (lf 3375485) (lf 7231862348601457147924) (lf 9346855575561)) (node (lf 103915996881045) (lf 9297870665461944008728) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948497) (lf 9372062977818008420398) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028083) (lf 141300398063658) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 50029859676187) (lf 1116982328255512604) (lf 135247849373718) (lf 50029859676187)) (node (lf 1548349) (lf 9371729701549977747484) (lf 1548349) (lf 1548349)) (node (lf 1108007568621101266) (lf 9371927887421373104206) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 8389353531) (lf 9002650693891923230728) (lf 8389353531) (lf 8389353531))) (node (node (lf 999903581619609754) (lf 1080962877555081268) (lf 9002920919765170602010) (lf 999903581619609754)) (node (lf 2105533) (lf 6862999530218191224862) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 1098966829160628236) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 9003083039456151584776) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1155085) (lf 3539285) (lf 1107963581577871374) (lf 1155085)) (node (lf 131404458745999) (lf 6862900443329807499280) (lf 1071967769371164714) (lf 131404458745999)) (node (lf 121509793800333) (lf 7822338316140471222316) (lf 121509793800333) (lf 121509793800333)) (node (lf 16174915757) (lf 84671052791834) (lf 16174915757) (lf 16174915757))) (node (node (lf 14161191059) (lf 756694357259911184) (lf 909808493555695636) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 6862999526919656341528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1089988771796639890) (lf 9371927873127721943092) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 66528440148023) (lf 115459526115378) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073901723) (lf 1144003926154002462) (lf 945863679390810134) (lf 120409073901723)) (node (lf 12685058205) (lf 7822257242551085383708) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 9372081032898448162936) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 945830694041600008) (lf 2089087) (lf 2089087))) (node (node (lf 160532187643941) (lf 918836589504331834) (lf 909817289648717860) (lf 160532187643941)) (node (lf 116561924391109) (lf 8043681222930297585694) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070935) (lf 882783596853862414) (lf 14967070935) (lf 14967070935)) (node (lf 3309861) (lf 693631311784656908) (lf 3309861) (lf 3309861)))) (node (node (node (lf 112711552868493) (lf 3309923) (lf 7748542316153569624078) (lf 112711552868493)) (node (lf 7583703081) (lf 9371765723749927010320) (lf 1071972167417741362) (lf 7583703081)) (node (lf 131405666967695) (lf 9371756733043346669614) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 141298250334244) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525703317) (lf 734172511369134104) (lf 8781596016378737475604) (lf 117108525703317)) (node (lf 8120639529) (lf 9372062965723380514840) (lf 8120639529) (lf 8120639529)) (node (lf 121510330785989) (lf 9298140897932261146678) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371822294) (lf 1157540566511796298) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 85837127663781805736280076) (lf 783720904101576748) (lf 7231862351899992031258) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 8043735265026314502172) (lf 12819325111) (lf 12819325111)) (node (lf 6107586587) (lf 88519813185544) (lf 6107586587) (lf 6107586587)) (node (lf 2105593) (lf 9002749773083725561864) (lf 2105593) (lf 2105593))) (node (node (lf 57727112241189) (lf 1144024267454660680) (lf 9002920925262728740900) (lf 57727112241189)) (node (lf 12101532535098593320968) (lf 9371720700947792756776) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1056861) (lf 88520618459156) (lf 1056861) (lf 1056861)) (node (lf 3457327) (lf 1098955282677317644) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 319497) (lf 3227973) (lf 78068681195534) (lf 319497)) (node (lf 32438747504683) (lf 1117010366271782998) (lf 909834881834975270) (lf 32438747504683)) (node (lf 1486246157188956235) (lf 7822338313941447966760) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 9445732885817342951584) (lf 1157559254585868308) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124972175) (lf 3408249) (lf 6051225691885624573972) (lf 113810124972175)) (node (lf 64325524299827) (lf 8043483061248158040088) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965257) (lf 9150512897748741242926) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464106941382832) (lf 141300398063654) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107210772) (lf 774708756574732316) (lf 1044925280483049494) (lf 84628054252200188107210772)) (node (lf 4228341787) (lf 7895963154052764991516) (lf 4228341787) (lf 4228341787)) (node (lf 65427317907539) (lf 9298276008120105762874) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641107641) (lf 630578717978099720) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 52231030431771) (lf 1080959579020197934) (lf 882790193923768346) (lf 52231030431771)) (node (lf 1056825) (lf 7527046288075924013086) (lf 1056825) (lf 1056825)) (node (lf 6241820749) (lf 738678858970333196) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 1071931485487251464) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92369178460297) (lf 3457357) (lf 738668407033200654) (lf 92369178460297)) (node (lf 12684992653) (lf 6420151563962208682000) (lf 1108016358136594470) (lf 12684992653)) (node (lf 12249052440094493409292) (lf 7822230229749414133804) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136355549880488) (lf 141303216979990) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 9002749779680795328532) (lf 82209907429036952849055752)) (node (lf 1098981675520925844) (lf 6715371531134182948888) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1522266157846528083) (lf 7896026217641687826484) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028053) (lf 127554154201130) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1270064576834289691) (lf 783715955963707422) (lf 115454224187414) (lf 1270064576834289691)) (node (lf 8389107771) (lf 7822230220953321111580) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 9372062998708729348180) (lf 8120901719) (lf 8120901719)) (node (lf 7181393979) (lf 666607514460258312) (lf 7181393979) (lf 7181393979))) (node (node (lf 270367) (lf 837769597188259894) (lf 9076870025646728658970) (lf 270367)) (node (lf 1450145) (lf 6863008537417445982238) (lf 1450145) (lf 1450145)) (node (lf 9298154428528259072156) (lf 88520215674894) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3440925) (lf 639588116256112652) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42334217805837) (lf 3318163) (lf 945833992576647182) (lf 42334217805837)) (node (lf 1071961176731410574) (lf 8043492064049366286352) (lf 1098993765584617514) (lf 1071961176731410574)) (node (lf 1695823) (lf 7896161321232462676012) (lf 1695823) (lf 1695823)) (node (lf 16107798700) (lf 1157536165243994138) (lf 16107798700) (lf 16107798700))) (node (node (lf 29139004497941) (lf 819744752043212816) (lf 882786895388885012) (lf 29139004497941)) (node (lf 16510288055) (lf 9371756720948718764056) (lf 16510288055) (lf 16510288055)) (node (lf 48933972369477) (lf 9297996782744185028662) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684412239320891446) (lf 134148203626529) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8043618172539944263818) (lf 819747502097350696) (lf 1071967769371164694) (lf 8043618172539944263818)) (node (lf 16980091037) (lf 9150422815860589019164) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 88521021857818) (lf 14564270233) (lf 14564270233)) (node (lf 140204310388927) (lf 1107960283042856968) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 94569275629730) (lf 981886984287633466) (lf 1098968476816850980) (lf 94569275629730)) (node (lf 14228750533) (lf 8043744273325080887326) (lf 14228750533) (lf 14228750533)) (node (lf 14967038159) (lf 945844441963970574) (lf 14967038159) (lf 14967038159)) (node (lf 3424553) (lf 738667308058443788) (lf 3424553) (lf 3424553)))) (node (node (node (lf 918828891648401546) (lf 3285391) (lf 8781596013080202592270) (lf 918828891648401546)) (node (lf 11879702673) (lf 8043618164838932889616) (lf 1099005860212703282) (lf 11879702673)) (node (lf 131406606491851) (lf 8855256906177794457646) (lf 131406606491851) (lf 131406606491851)) (node (lf 139654084813006) (lf 882795691481792545) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 954848893111279762) (lf 783715955561054232) (lf 738675003700232214) (lf 954848893111279762)) (node (lf 12416639129) (lf 6420178592157042720796) (lf 12416639129) (lf 12416639129)) (node (lf 117112149942421) (lf 9372062982216054931510) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050111280234678) (lf 1098989367538040865) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 121506572230805) (lf 918828892922937388) (lf 84665214222362) (lf 121506572230805)) (node (lf 12819292335) (lf 8855419025868775440412) (lf 12819292335) (lf 12819292335)) (node (lf 121510733373595) (lf 1157552656710696968) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 909801896485896200) (lf 3318163) (lf 3318163))) (node (node (lf 57727112224777) (lf 1080976071694614604) (lf 9076843009546522525732) (lf 57727112224777)) (node (lf 15638012101) (lf 9150368779262130241576) (lf 15638012101) (lf 15638012101)) (node (lf 663585) (lf 141297176625172) (lf 663585) (lf 663585)) (node (lf 3277107) (lf 1044912086343630860) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1122313) (lf 3408201) (lf 1071934784021905422) (lf 1122313)) (node (lf 1342130966965370923) (lf 1117012565295038554) (lf 1107993268392067110) (lf 1342130966965370923)) (node (lf 120410282221707) (lf 7896161319033439420456) (lf 120410282221707) (lf 120410282221707)) (node (lf 1908841) (lf 141297579147286) (lf 1908841) (lf 1908841))) (node (node (lf 113811198697611) (lf 3506553) (lf 7231817312605183361044) (lf 113811198697611)) (node (lf 64325255864357) (lf 6420178589958019465240) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448521) (lf 8855419035764380090414) (lf 14027448521) (lf 14027448521)) (node (lf 135256306770130) (lf 141302814277670) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 119307280490633) (lf 837759151358033948) (lf 2818883606) (lf 119307280490633)) (node (lf 3959775259) (lf 6862963500321660567580) (lf 3959775259) (lf 3959775259)) (node (lf 12618104422856315822102) (lf 9372081006510169096264) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 9445854497302812229816) (lf 5682236760618164142088) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550798358) (lf 819754099167117364) (lf 1071941381091901466) (lf 86441664369572614550798358)) (node (lf 1564861) (lf 8855211861385427648542) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 88520081621004) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 9002893888271801679880) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294652559497) (lf 3457359) (lf 78068144455694) (lf 900812294652559497)) (node (lf 61026184060971) (lf 6862891436130552741904) (lf 115454224252970) (lf 61026184060971)) (node (lf 121509793849541) (lf 9371756731943835041836) (lf 121509793849541) (lf 121509793849541)) (node (lf 909419) (lf 738675003700289562) (lf 909419) (lf 909419))) (node (node (lf 114908697059465) (lf 3383707) (lf 909808493555662868) (lf 114908697059465)) (node (lf 1499191) (lf 9371702677753190219800) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 8043618184630142189620) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863572) (lf 134151224066090) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 120407194837147) (lf 900809546275553310) (lf 135247849406486) (lf 120407194837147)) (node (lf 4094009373) (lf 6863008536317934354460) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 9372081014206750490710) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 9002677715489687502856) (lf 2072701) (lf 2072701))) (node (node (lf 1319071) (lf 954863187500105782) (lf 909817289648685092) (lf 1319071)) (node (lf 1613893) (lf 7600896314765679738910) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 738668406630522894) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 666609713483513868) (lf 3359007) (lf 3359007)))) (node (node (node (lf 86321394720907) (lf 3473761) (lf 882783596854001678) (lf 86321394720907)) (node (lf 3288719405) (lf 9371702673355143708688) (lf 1071964470836232242) (lf 3288719405)) (node (lf 12322848423588720623630) (lf 8043744281021662281772) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 69826572574827) (lf 1157552657918656538) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1243039680132481045) (lf 927831143100301328) (lf 1071938082557018132) (lf 1243039680132481045)) (node (lf 3825655861) (lf 7527109335172172431384) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158293) (lf 9371846809433940754486) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775538359) (lf 945863679390810145) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15944730714125) (lf 927833893154439208) (lf 1098993765584617494) (lf 15944730714125)) (node (lf 4228341791) (lf 7822338307344378200092) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278219) (lf 1157502079175065608) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445881518900173848766) (lf 8559982879317617229832) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3154452519) (lf 1144016570873266234) (lf 1044925280483164196) (lf 3154452519)) (node (lf 1753288) (lf 9371927861033094037534) (lf 1753288) (lf 1753288)) (node (lf 14966972575) (lf 1157555955648282638) (lf 14966972575) (lf 14966972575)) (node (lf 3162411) (lf 909804095509151756) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2080514063) (lf 3457393) (lf 9003083042754686468110) (lf 2080514063)) (node (lf 16174686381) (lf 9371864802941729341456) (lf 7748542345840383574084) (lf 16174686381)) (node (lf 14966972559) (lf 7379535394676855488558) (lf 14966972559) (lf 14966972559)) (node (lf 139654017433774) (lf 1157552658589745188) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 2080579607) (lf 900809545872900120) (lf 882790193923571734) (lf 2080579607)) (node (lf 16711622837) (lf 7600770212876601507868) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771093) (lf 8043699252721969889338) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528306077753) (lf 1098993765584617505) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730837) (lf 981879287706239020) (lf 945840589646381082) (lf 121508719730837)) (node (lf 17114325167) (lf 9372026939125384740892) (lf 17114325167) (lf 17114325167)) (node (lf 120410684874907) (lf 1157559253780561928) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 1098953083654029320) (lf 3482023) (lf 3482023))) (node (node (lf 89464347826477860678582280) (lf 1080977171206242382) (lf 115454224187430) (lf 89464347826477860678582280)) (node (lf 15638143177) (lf 7822230227550390878248) (lf 15638143177) (lf 15638143177)) (node (lf 1827025) (lf 882794047583322132) (lf 1827025) (lf 1827025)) (node (lf 3424565) (lf 666610811652964366) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 22541666230281) (lf 3539273) (lf 693632410759413774) (lf 22541666230281)) (node (lf 33538124898317) (lf 1135039058432458864) (lf 1107996566926999590) (lf 33538124898317)) (node (lf 119860459298954) (lf 9371927866530652176424) (lf 119860459298954) (lf 119860459298954)) (node (lf 66527500509225) (lf 17247289366) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927837190414786698) (lf 3244411) (lf 9002704743684521541652) (lf 927837190414786698)) (node (lf 93089501971846011145191444) (lf 7526983234382605828120) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948557) (lf 9150666020136072118318) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 141303753916454) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972878685320454280) (lf 954852741669879836) (lf 115454224154646) (lf 972878685320454280)) (node (lf 104466222637210) (lf 8043555121041219354652) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038163) (lf 8043744298613848326220) (lf 14967038163) (lf 14967038163)) (node (lf 8523849819) (lf 639585917232857096) (lf 8523849819) (lf 8523849819))) (node (node (lf 122606218076303) (lf 927840490224205876) (lf 7748515301152875118618) (lf 122606218076303)) (node (lf 2105535) (lf 7822203200455068467230) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 882794047046451212) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 9076743914961557405704) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10403045515) (lf 3293523) (lf 945833992576614414) (lf 10403045515)) (node (lf 61026049810447) (lf 6198817656675055681552) (lf 945863679390810154) (lf 61026049810447)) (node (lf 13758980237) (lf 8043600165833586163756) (lf 13758980237) (lf 13758980237)) (node (lf 876587) (lf 141297579245594) (lf 876587) (lf 876587))) (node (node (lf 7674638256168252850316) (lf 3506559) (lf 1098959680723795988) (lf 7674638256168252850316)) (node (lf 65424633258023) (lf 8043555118842196099096) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953375891) (lf 8043735278220454035508) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982617780) (lf 141300398063666) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120407060603019) (lf 963859941058854942) (lf 130849266090006) (lf 120407060603019)) (node (lf 12685107373) (lf 9371765730346996776988) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 9372063002007264231514) (lf 14564384981) (lf 14564384981)) (node (lf 16980549853) (lf 74769341005832) (lf 16980549853) (lf 16980549853))) (node (node (lf 1351843) (lf 1116992774085738550) (lf 1098968476816818212) (lf 1351843)) (node (lf 178125984563269) (lf 8855274911780210950174) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376054815) (lf 88520215838734) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 76968632696844) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112710479093899) (lf 3162467) (lf 1098956382189010958) (lf 112710479093899)) (node (lf 3288703017) (lf 7822203192758487072784) (lf 1071967769371164722) (lf 3288703017)) (node (lf 131405666967755) (lf 9298276000423524368428) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 1157559254988521498) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108257235091) (lf 1080953530431176720) (lf 7748542319452104507412) (lf 117108257235091)) (node (lf 3825639465) (lf 7822338305145354944536) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400518164) (lf 8855364996966898057270) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310421719) (lf 1098986069003108385) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 51129237069837) (lf 1080956280485314600) (lf 1108019656671526934) (lf 51129237069837)) (node (lf 8523341879) (lf 9371864809538799108124) (lf 8523341879) (lf 8523341879)) (node (lf 52232909840411) (lf 141296371154952) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056889) (lf 7453223270889304653832) (lf 1056889) (lf 1056889))) (node (node (lf 1384489) (lf 981894680869027912) (lf 7748515306650433257508) (lf 1384489)) (node (lf 48933166948361) (lf 6715389554328785485864) (lf 48933166948361) (lf 48933166948361)) (node (lf 778321) (lf 725164212334313492) (lf 778321) (lf 778321)) (node (lf 3326251) (lf 1098955282677284876) (lf 3326251) (lf 3326251)))) (node (node (node (lf 3154370575) (lf 3178869) (lf 81366679207956) (lf 3154370575)) (node (lf 8855234388183685070992) (lf 5829873772398985314328) (lf 9002956974950468698186) (lf 8855234388183685070992)) (node (lf 1712209) (lf 8855274920576303972398) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323012656) (lf 1157559255659610148) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47832447000599) (lf 963859940656201752) (lf 1071941381091704854) (lf 47832447000599)) (node (lf 9150418326558640242840) (lf 9150296715071022415900) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134704470204565) (lf 8043735281518988918842) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955257345633878072) (lf 1157559260223012968) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117414157133615939724) (lf 819750800632234030) (lf 1107970178647638042) (lf 8117414157133615939724)) (node (lf 516153) (lf 6715371534432717832222) (lf 516153) (lf 516153)) (node (lf 999920078253801626) (lf 1157503178955145228) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 909801896485928968) (lf 3244301) (lf 3244301))) (node (node (lf 128104984289417) (lf 963886879429279828) (lf 135247849406502) (lf 128104984289417)) (node (lf 119310502109321) (lf 7527091329569755938856) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810641) (lf 945837291111456788) (lf 1810641) (lf 1810641)) (node (lf 3375425) (lf 7453151216593801478158) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 10872832138) (lf 3522881) (lf 738668406630432782) (lf 10872832138)) (node (lf 1044936279962452104) (lf 1144030864524427348) (lf 130849266090022) (lf 1044936279962452104)) (node (lf 50033081294923) (lf 9371765736944066543656) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777825) (lf 1157555956050935828) (lf 1777825) (lf 1777825))) (node (node (lf 96216999387275) (lf 3252619) (lf 1071938082556788756) (lf 96216999387275)) (node (lf 1482805) (lf 6862891440528599253016) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 9150485876150976970798) (lf 5436448841) (lf 5436448841)) (node (lf 16175194289) (lf 17247387686) (lf 16175194289) (lf 16175194289))) (node (node (lf 1253401) (lf 1144003925751349272) (lf 90163309215766) (lf 1253401)) (node (lf 34638576115755) (lf 6862945485923151052828) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002017000365523092) (lf 9371927876426256826426) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775325369) (lf 6051162634893771505672) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 52228882915351) (lf 954858789453594670) (lf 1071941381091835930) (lf 52228882915351)) (node (lf 499745) (lf 6420241643651337650206) (lf 499745) (lf 499745)) (node (lf 6241869901) (lf 141296639590412) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 909801896485994504) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110511187435657) (lf 3342667) (lf 8781343811501069385742) (lf 110511187435657)) (node (lf 103915460010125) (lf 5756068777307456864272) (lf 1071984262045827110) (lf 103915460010125)) (node (lf 51132458688525) (lf 6715425585324827770924) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789159081) (lf 111061479538710) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44531361882121) (lf 3391869) (lf 7453223277486374420500) (lf 44531361882121)) (node (lf 134702322458773) (lf 9371657641756916432920) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855378520966094717072) (lf 9372080992216517935150) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664576213) (lf 141300800765994) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50031738724379) (lf 1134996726765027356) (lf 3355787286) (lf 50031738724379)) (node (lf 4094124085) (lf 6715425576528734748700) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 9372026966613175435342) (lf 1777753) (lf 1777753)) (node (lf 8523702363) (lf 666607513118081032) (lf 8523702363) (lf 8523702363))) (node (node (lf 8191210140627843104910) (lf 1116991674574110772) (lf 8781596019677272358938) (lf 8191210140627843104910)) (node (lf 1515697) (lf 7379508364282998194206) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 1157559254048997388) (lf 16980353229) (lf 16980353229)) (node (lf 3326235) (lf 639588114377064460) (lf 3326235) (lf 3326235)))) (node (node (node (lf 24740957921293) (lf 3359063) (lf 78068681359374) (lf 24740957921293)) (node (lf 104465417232526) (lf 7379409277394614468624) (lf 1098989367538040874) (lf 104465417232526)) (node (lf 13758931085) (lf 7896125292435443646508) (lf 13758931085) (lf 13758931085)) (node (lf 16980222125) (lf 141297579343898) (lf 16980222125) (lf 16980222125))) (node (node (lf 14161240211) (lf 774708755769425936) (lf 945837291111530516) (lf 14161240211)) (node (lf 12752191671) (lf 7527082313574408159256) (lf 12752191671) (lf 12752191671)) (node (lf 1089990970819895442) (lf 9372026952319524274228) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 69826975031351) (lf 141301337702450) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6862900449933387776138) (lf 774711505823563816) (lf 1098986069003108374) (lf 6862900449933387776138)) (node (lf 16980091061) (lf 7896044218846057807900) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 88519813898248) (lf 16711885013) (lf 16711885013)) (node (lf 8523800687) (lf 1044909887320145928) (lf 8523800687) (lf 8523800687))) (node (node (lf 160532187676709) (lf 927843788759089210) (lf 945846087204552740) (lf 160532187676709)) (node (lf 116561924391109) (lf 8043699237328807100446) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070927) (lf 882794047180668942) (lf 14967070927) (lf 14967070927)) (node (lf 3326245) (lf 7231817308207136849932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 112711552966797) (lf 3342691) (lf 8781559984283183562766) (lf 112711552966797)) (node (lf 7583703057) (lf 7527109330774125920272) (lf 1098993765584617522) (lf 7583703057)) (node (lf 14966972619) (lf 6863008546213539004462) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735727) (lf 90170758348836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136316053) (lf 734173610880778264) (lf 9002956945263654748180) (lf 117110136316053)) (node (lf 8120639513) (lf 9372080980121890029592) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206611) (lf 9371927874227233570870) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371822262) (lf 1044946175029739594) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 85837127663781805736230924) (lf 810742501865848876) (lf 7453223280784909303834) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 9298113862040845713436) (lf 12819325103) (lf 12819325103)) (node (lf 6107521051) (lf 141296371384328) (lf 6107521051) (lf 6107521051)) (node (lf 2105585) (lf 9076536749378697986056) (lf 2105585) (lf 2105585))) (node (node (lf 57727649128487) (lf 927853684363739212) (lf 8781596025174830497828) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 7379481348182792060968) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 761889) (lf 81372517810196) (lf 761889) (lf 761889)) (node (lf 3522863) (lf 882782497342373900) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 188431) (lf 3260741) (lf 882783596853772302) (lf 188431)) (node (lf 58827026571307) (lf 1135024764781297750) (lf 945863679390810150) (lf 58827026571307)) (node (lf 1486246157188972619) (lf 7896125290236420390952) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2900074) (lf 1107966880851607572) (lf 2900074) (lf 2900074))) (node (node (lf 113811198713999) (lf 3424633) (lf 693635709025861652) (lf 113811198713999)) (node (lf 29140480991253) (lf 9371648634557661675544) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 9298086850338686091310) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 111061479538726) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107210760) (lf 783715955829489692) (lf 1071946878649925654) (lf 84628054252200188107210760)) (node (lf 32439015923739) (lf 8043537106642709839900) (lf 32439015923739) (lf 32439015923739)) (node (lf 65426781003799) (lf 9372062984415078187066) (lf 65426781003799) (lf 65426781003799)) (node (lf 136904835801273) (lf 7748263089678137262088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636696838159) (lf 1116988376039227438) (lf 909811792090644506) (lf 34636696838159)) (node (lf 401441) (lf 7600833264370896437278) (lf 401441) (lf 401441)) (node (lf 8389369941) (lf 1157515273583230988) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 1098953083654127624) (lf 3277077) (lf 3277077)))) (node (node (node (lf 109961364504713) (lf 3490125) (lf 738668407570071566) (lf 109961364504713)) (node (lf 846773498580074636) (lf 6862873421732043227152) (lf 1108019656671526950) (lf 846773498580074636)) (node (lf 114912724082885) (lf 7896017206044386557996) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957033337000) (lf 134149076582422) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 79724190736521) (lf 3506557) (lf 81366679339028) (lf 79724190736521)) (node (lf 1098979476296204436) (lf 7527028270378879615000) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 185823237144659) (lf 9371765743541136310324) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028021) (lf 141302814277674) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 87421711769747) (lf 810737553727979550) (lf 127550328487958) (lf 87421711769747)) (node (lf 4094074925) (lf 7896017197248293535772) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 9372081013107238862932) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936700964954) (lf 666607514997129224) (lf 1702429936700964954) (lf 1702429936700964954))) (node (node (lf 270365) (lf 900819991971561526) (lf 90162772361252) (lf 270365)) (node (lf 2105521) (lf 8043600158137004769310) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 141296773808142) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 8781289767206029213708) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1207006483456327693) (lf 3375457) (lf 1071934784022069262) (lf 1207006483456327693)) (node (lf 1071961176731410574) (lf 8855148803294062952464) (lf 909834881834975282) (lf 1071961176731410574)) (node (lf 52232104534031) (lf 9150539918246993887276) (lf 52232104534031) (lf 52232104534031)) (node (lf 138554572898476) (lf 945844442769276954) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 46731190542357) (lf 837759150552727568) (lf 909808493555761172) (lf 46731190542357)) (node (lf 135252682408119) (lf 7822239225953552613400) (lf 135252682408119) (lf 135252682408119)) (node (lf 51132995625029) (lf 9371783759039157452854) (lf 51132995625029) (lf 51132995625029)) (node (lf 1684415537855774774) (lf 134151224066098) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8043618171440365453450) (lf 837761900606865448) (lf 1098989367538040854) (lf 8043618171440365453450)) (node (lf 1564735) (lf 9297996768450533867548) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 141302814277665) (lf 16711884953) (lf 16711884953)) (node (lf 1153061708850118878) (lf 693629111956094984) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 98967322140834) (lf 1080966176089964602) (lf 882795691481907236) (lf 98967322140834)) (node (lf 14430101705) (lf 8855419026968287068190) (lf 14430101705) (lf 14430101705)) (node (lf 17114587351) (lf 1157540562485264398) (lf 17114587351) (lf 17114587351)) (node (lf 3457321) (lf 9002749775282748817420) (lf 3457321) (lf 3457321)))) (node (node (node (lf 918828892453707914) (lf 3375473) (lf 9002956941965119864846) (lf 918828892453707914)) (node (lf 16174686383) (lf 8855274904083629555728) (lf 1108013059601662002) (lf 16174686383)) (node (lf 122609439694991) (lf 9150404811357684154414) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654084812974) (lf 909817295487451172) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 954862087250813074) (lf 810737553325326360) (lf 84664945688598) (lf 954862087250813074)) (node (lf 16711622839) (lf 6641539521041959993372) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319253) (lf 9372080996614564446262) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 1157560357721391178) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 927836092177694764) (lf 84665751093274) (lf 103914386186381)) (node (lf 12819292319) (lf 9150566931048665137180) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 1071945231127920648) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 945830694041731080) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128457) (lf 1117004868713644108) (lf 3355787302) (lf 57727649128457)) (node (lf 13490495625) (lf 9371729708147047514152) (lf 13490495625) (lf 13490495625)) (node (lf 106390194915959185433296928) (lf 88520618557460) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309875) (lf 1098955282677383180) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1677860873) (lf 3424585) (lf 1098956382188781582) (lf 1677860873)) (node (lf 1417261) (lf 1135026963804553306) (lf 945866977925742630) (lf 1417261)) (node (lf 119860593524939) (lf 8043735271623384268840) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528037642313) (lf 90162369667094) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198828687) (lf 3539321) (lf 7453178241490100633620) (lf 113811198828687)) (node (lf 33538661720085) (lf 6641539518842936737816) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948559) (lf 9150566940944269787182) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 130852689133606) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635262088) (lf 900809546141335580) (lf 3355754518) (lf 828750302635262088)) (node (lf 94902964506261946789871642) (lf 7527046286976412385308) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564384979) (lf 7896161338824648720460) (lf 14564384979) (lf 14564384979)) (node (lf 9445854497302006923448) (lf 6051171642093026263048) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86441664369572614550798350) (lf 837768497676632116) (lf 1098962979258777626) (lf 86441664369572614550798350)) (node (lf 1564857) (lf 6862972508620426952734) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 141296639754252) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 8560199052099731406856) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597722763) (lf 3162451) (lf 78068681326606) (lf 9597722763)) (node (lf 34637770743847) (lf 7895909104260166680592) (lf 127550328553514) (lf 34637770743847)) (node (lf 13758980293) (lf 7527091331768779194412) (lf 13758980293) (lf 13758980293)) (node (lf 7449960523) (lf 738678859909857306) (lf 7449960523) (lf 7449960523))) (node (node (lf 114910844559503) (lf 3408255) (lf 945837291111497748) (lf 114910844559503)) (node (lf 31339772796967) (lf 6641602569237720039448) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605092925651) (lf 7822338320538517733428) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863540) (lf 141303619682346) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 102814874558611) (lf 918823944785068062) (lf 107756703334422) (lf 102814874558611)) (node (lf 8389107757) (lf 7527091322972686172188) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 9298239996915272777818) (lf 8120901705) (lf 8120901705)) (node (lf 8389566557) (lf 9076464691784659927048) (lf 8389566557) (lf 8389566557))) (node (node (lf 1319069) (lf 963870386754863158) (lf 945846087204519972) (lf 1319069)) (node (lf 46734412161093) (lf 7822257243650597011486) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 738678859104550926) (lf 6376087583) (lf 6376087583)) (node (lf 3440927) (lf 666609714020384780) (lf 3440927) (lf 3440927)))) (node (node (node (lf 95117487743115) (lf 3490145) (lf 909805195020877838) (lf 95117487743115)) (node (lf 3288719401) (lf 6862963493724590800912) (lf 1098986069003108402) (lf 3288719401)) (node (lf 100949364644900102929465358) (lf 9371909854331165917228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856929871) (lf 1071945232335880218) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1243039680132513813) (lf 954852740864573456) (lf 1098959680723894292) (lf 1243039680132513813)) (node (lf 3825655849) (lf 8043618169236979400728) (lf 3825655849) (lf 3825655849)) (node (lf 51132995510293) (lf 7822338321638029361206) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204444672215) (lf 945863684692525124) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 33537051025429) (lf 954855490918711336) (lf 1108000964973576214) (lf 33537051025429)) (node (lf 8523341883) (lf 7896125283639350624284) (lf 8523341883) (lf 8523341883)) (node (lf 6241869899) (lf 725157614459142152) (lf 6241869899) (lf 6241869899)) (node (lf 2105473) (lf 738665108229881864) (lf 2105473) (lf 2105473))) (node (node (lf 3691323431) (lf 918844286085726280) (lf 1071946878650040356) (lf 3691323431)) (node (lf 1753294) (lf 9372026940224896368670) (lf 1753294) (lf 1753294)) (node (lf 17114587295) (lf 1157559254183215118) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 945832893064986636) (lf 3244331) (lf 3244331)))) (node (node (node (lf 25840603766799) (lf 3482023) (lf 9076870019049658892302) (lf 25840603766799)) (node (lf 11879653521) (lf 9372026932528314974224) (lf 9002920942854914785348) (lf 11879653521)) (node (lf 16040714383) (lf 7600896323561772761134) (lf 16040714383) (lf 16040714383)) (node (lf 1974385) (lf 1071946882073083940) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 918823944382414872) (lf 909811792090447894) (lf 30238650343447)) (node (lf 12416524441) (lf 7822131141761518780444) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206597) (lf 8043708259921224646714) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950943320) (lf 1098993768604794962) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6936696433977169445004) (lf 1116987276527599660) (lf 1044919782924927002) (lf 6936696433977169445004)) (node (lf 17114325151) (lf 9372062967922403770396) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253867210) (lf 1107974028146950152) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3514795) (lf 1107960283042988040) (lf 3514795) (lf 3514795))) (node (node (lf 89464347826477860678565896) (lf 1117005968225271886) (lf 127550328487974) (lf 89464347826477860678565896)) (node (lf 14564270217) (lf 7896017203845363302440) (lf 14564270217) (lf 14564270217)) (node (lf 2105567) (lf 1157532866306408468) (lf 2105567) (lf 2105567)) (node (lf 3359031) (lf 666610812726706190) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 40133852274697) (lf 3162443) (lf 693632411296284686) (lf 40133852274697)) (node (lf 11068316686594672508940) (lf 1144046257687216240) (lf 1044950569250865190) (lf 11068316686594672508940)) (node (lf 119860593516682) (lf 9372026945722454507560) (lf 119860593516682) (lf 119860593516682)) (node (lf 1621361844068098120) (lf 2818842646) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 927837191354318991) (lf 3277179) (lf 738671705299648532) (lf 927837191354318991)) (node (lf 93091568025198314593337364) (lf 7600770210677578252312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432081) (lf 9298239972726016966702) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 10804936746) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969822190145161560200) (lf 963859940924637212) (lf 127550328455190) (lf 7969822190145161560200)) (node (lf 104466222637210) (lf 9297933718055750565916) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804653068499) (lf 9371909871923351961676) (lf 135804653068499) (lf 135804653068499)) (node (lf 8523849787) (lf 7748272096877392019464) (lf 8523849787) (lf 8523849787))) (node (node (lf 122608365592731) (lf 954862087988478004) (lf 9002893898167406329882) (lf 122608365592731)) (node (lf 1548473) (lf 8043564129339985739806) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 909815644810723340) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 8781695088973470040072) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13624270987) (lf 3342675) (lf 1044913185855160334) (lf 13624270987)) (node (lf 61026049777679) (lf 6346391609265000529936) (lf 1071964470836232234) (lf 61026049777679)) (node (lf 14027432133) (lf 7527109346167288709164) (lf 14027432133) (lf 14027432133)) (node (lf 7181262891) (lf 88521021145114) (lf 7181262891) (lf 7181262891))) (node (node (lf 7674638256168252850312) (lf 3539327) (lf 1107966880112754708) (lf 7674638256168252850312)) (node (lf 65424633258007) (lf 6862972505321892069400) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605092909203) (lf 9298113875234985246772) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 111061479538738) (lf 2023543) (lf 2023543))) (node (node (lf 120409073885339) (lf 981874339568369694) (lf 134148203626518) (lf 120409073885339)) (node (lf 12685107357) (lf 7379535384781250838556) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 9372081016405773746266) (lf 14564384969) (lf 14564384969)) (node (lf 139104664395965) (lf 74769609441288) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351717) (lf 1135007172595253302) (lf 1107975676205776932) (lf 1351717)) (node (lf 178126521434181) (lf 9150422816960100646942) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604047) (lf 141296773971982) (lf 8523604047) (lf 8523604047)) (node (lf 3178789) (lf 1107962482066112524) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112711552835723) (lf 3195235) (lf 1107963581577969678) (lf 112711552835723)) (node (lf 3288702993) (lf 8855220860888101011472) (lf 1098989367538040882) (lf 3288702993)) (node (lf 114912858300559) (lf 9372080991117006307372) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438324303) (lf 1107974029354909722) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 99516339626131) (lf 1116982327450206224) (lf 8781559987581718446100) (lf 99516339626131)) (node (lf 3825639449) (lf 9371900836136794882072) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 9371900852629469298742) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310421687) (lf 1098986072023400516) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 85835946946058649289785356) (lf 1116985077504344104) (lf 738675003834531866) (lf 85835946946058649289785356)) (node (lf 4228243487) (lf 8043708243428550230044) (lf 4228243487) (lf 4228243487)) (node (lf 6376087579) (lf 738665108095639560) (lf 6376087579) (lf 6376087579)) (node (lf 1056881) (lf 7748371176069194350600) (lf 1056881) (lf 1056881))) (node (node (lf 26940786663461) (lf 1080973872671359048) (lf 9002893903664964468772) (lf 26940786663461)) (node (lf 57729259970569) (lf 7527046293573482151976) (lf 57729259970569) (lf 57729259970569)) (node (lf 778273) (lf 738678859507204116) (lf 778273) (lf 778273)) (node (lf 3391789) (lf 1107962482066243596) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5301854223) (lf 3277173) (lf 81367216078868) (lf 5301854223)) (node (lf 32439284441139) (lf 6198808653873847435288) (lf 9076843030437243453514) (lf 32439284441139)) (node (lf 5436465229) (lf 9150422825756193669166) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 2818883617) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3691241495) (lf 981874339165716504) (lf 1098962979258581014) (lf 3691241495)) (node (lf 1531963) (lf 9297870667660967264284) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 9371909862027747311674) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554793) (lf 1157560359734657128) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117414157133615890572) (lf 837765199141748782) (lf 84665751126042) (lf 8117414157133615890572)) (node (lf 516145) (lf 6862945487022662680606) (lf 516145) (lf 516145)) (node (lf 990912328639266970) (lf 725160913262510092) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 945830694041763848) (lf 3326221) (lf 3326221))) (node (node (lf 128105521160329) (lf 981901277938794580) (lf 107756703334438) (lf 128105521160329)) (node (lf 128106595131529) (lf 7822239234749645635624) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105565) (lf 945844442366623764) (lf 2105565) (lf 2105565)) (node (lf 3408193) (lf 7748299121773691174926) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p41449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c66a8619180e1d8c67787570bfe0ec41d583a50c9619249a58caf0d360ccc28683b5088e0f0c66f85330b1e1cec45587731086137406580d3108305fc59e450d8ec21d94676876319de32bc34d8ef90ece33ac30b8cd50c32301c30a86090c0a17fc27f8ee10806337c269802b1c1a03cc077806727710c263b0876713821d8c325864908424f2430987610eca33b43b38ceb0c2e335430c8c070c121854302840300562b4c29d82e70052299424882670366005434b876319de1d5c2ff83b1074a14343558501195e032c19981110f2e1e643b887730fe6229c3c28801053e1cec05683930b2e16240228309167a339c667813f02f914363b0876519da14ec173876719d612440d986970c32301c30b876319de1d5c1d583a50d7a337c0e4858f0552032c08887970f321e743b887730eee2104429889509ba136c2f786f9077a1434367880b1132220a9e4c7670ec61924325876119d61d94676861719aa18646038615075e0eac1e186bd03924f1e1f7820a9dd33ba42b08ef0a78b38443788e04a7870e941d582aca7830c6c6674eb79d6e0c4476853bf877a4ef6307880b2777226442e53b98bfe0ec41d2817f018605f29dbc59706724ed60b193b38f621ddc457873a98e71d844e092b718e64ec6063800698e73a6c3b083af073a00f475b8dd7048e08e463953af86224baa9d6c03d02a14ad621292b4a757031c9d4c03d000d4e9e14d81c6a74b1d9c3b18648a7471d842e9860ca743167c09e817ca73f189438c4b1fa73e0cb41948b1ea73f2c5419b8b4ea73b0e4c37d939ba6d620029ccd36902cd4e5e1ce85f7034d04de09d8137000d4d962f7936509b94e562f793311166213a06fc345036e037c09c817aa70f06dc2cf9386a72706dc19f836507654e461b682c6a71f0e9c9c6c397048d4e2e03d807915294e2601c8006a70f171c306414d8a8a140a0a5c14d0002052a9bec5c727064df29c2c3c30b42112a9c1c5990b360f329c0c0c301d52b0654f807715814dfe3ff8392a523183c9488210a6fb12541f5860ca6f715f42615359a6b20e4a9bcc1c904154dde0de8200a6eb1a3c37345e585aa17929b9c2bb217d4dc601c8068a6df1d643ae8ae4a6db1de442d536b8ee6223a9b4c5ef0f5622a4428415f9bd2057a3efc8a90fbd0a761a8829ca6cf06dc2d4806702f94d9642893639152210242bc77710ae17ba417c3370b26088421687e310b220ba9b0c2d50d8e4d7e1c9933126b31ff4459c8b511650a7619382d504fe0e4c9ac829ca6bb22a43f9535b85420e4c9acc7f311521ffa9abc54b0e2d4d5609688390f43221c3d053538c521c62551caa50d362a8a6c7c271068607246c78d8d07654d461388343039208ba2f2c3310bc94d3e0dc93370c0a0eca9a6c16705421eb43fac8910fe94d2e0e4934986860aaa2f2c27f06a2179414e41178372045a0d0c1b503414d1e2a2934589364d0e1e184029bd31ec41c98777100937966f28de907654d067508e9f07654cfe7408e8507654cf61b283189bdb21b43ec4deb9bd637b41d9533b88164ace9598212a67306e42a6811ca66f06e408e5335904220e2997c339265d1d263ac85bb0e9110a62038428a6671d642df8748a6631d643a4532f8eb6165c1c981670ffe4cb645487aaa6571d7c33f9329872621d443b8802a64f20e4971c8871139220645a8846906322d4418476d907a1a8c3b688809b7f0a9c0e8485f90be183a2f2c7f30fea1dc43b987ff0f5a0e4c2f281668e5308ec11f8dbe828717dc1d8839d02860692393c60907620ebc03280bc8e371d8c3b0871b0e461ca43968d3e8e431a4c971471b8ec61d8438d8d070e42344238dc7270e363412992c23904294c8e22692b88edf1dbc3ee53218c7e103c95982148f971dbc3e54ce98ece1d9430d861d19d14c7e3b387610cd920864438820a63b202c44c87e8a6374b9c76982c11c451f5e3eb81c30ed61f0298cc4d125ed1f1e3b787c6a62f18e494e531588420f02989c7670ec64bb2988c7690f7e071a987c7d70ed620e4258530da5ae1f52985c3c126134a9c41b530781c2001a3c6c8990f194c160aa812a99bb198432d8cdca607142c25953018d361a6497fc28325fb4ba425852fb909a20f2431c8630c1d4be634f92f78c1e12c4431c863107721b441d52f587da18aa979d295096620dc3b4880b077a4bc61ec83d2a5df0c3c96152ed886e1922975c4b3050a4ba641e884d0fdd4b9e15e92e0a5cb0af4961c60f25860a12971c7650ec20eac1ce82c70dcd4b8615d8e32a5bf031400352dd90c6183a96dc291259e4b660e387e925af22643df52d581be001a969d2cf25a34b0c30752cf85220a0a966c8990ef54b2e9478820a5931d943b184ef0d694b1e14992c58c1e0a0c961c863258321b43f652bfa526084a95ec03701394aee21092aea5734ab420752b7874a0e7418c52b5881a4aa41de52b38fb64ac64268824a55f4ab420652898c724a22956d29910414aae20683c12553207c953c89910154a9601b80af01394a8e3b38761192a326c32c840ea54300dc003529f8fae084a94ec60f2522085294dc8870fad4a663b5929790c2183a94ac50b07ad4a2694492938c1e4a463eb928f910e21823e4c89b0f914a36716823b1c414a2e11d863904294a2611d8214a50f1234132861b0cfd4a161d783ab0405) (ReplayFast.packedGroup 6 0x19b2a11c7670ec20ebc1ce80730472508a9cdd39b0725509e0d88111015a1e644488784a84b34c407e8308a8431d8c3b087671a861d946a086990d3634ac0738cc68fff08f474c47f7916a1fda02ec3af07560e941ce934f0ece1d8450f805d000e0ec41d5860502361d8c3b087671a861d946a085ff0bee0e7406180c501ba036c06c81a51a561af45ba8bd70d323974092857b1a7101761d883ab0c0a046c06587630ec21d9c2fb839d006e06a45eb87ff16ea017402d864e8fff06b401c80450ec61d843b38d430eca35043ab83a50b2e0ce4a0a87ab0ee21ffca128c5b2842307c172825d07260d6c1aa8309267a342aa10c7610ece00ac0128d1314ee097ca10542580be4e92a11c247194150863b38761091e06bc3c18605075602b400a801f266e2b8a9b4c1af024a16dc9b48164a83f1d9c3b086090bfe0ec41d783a50896105401f8041082634e405e817d272e349c53b8b7517ae01e40928db2a83b0b9c37c811128372254a0cc8590f393a967528edb04763a32a0bc03f000d4fd630d93f4a753030c9d454158672059aa09c0c509894f5634d93d4a7cf3b4474d83ab073a38c416393e6a8231d9c3b1864aa6f30ebc1d59378a7c718649f1540f8bde02a43ba8854a81b5014427540b8bde50263cc889110a51dd63ba8786a80f21bca02c8b50f691dee40f87690ef6014aa01c11119ce059a442c89b110950063b287630ec21a3c37286e70d6e142c15a8287095e4ba414053ff80724e5a9fec3ab073a0b1a9fdc62b04054fe62b093aea7ef030453b41cf837a073a9fac0211ad94fce57286c515c14fc63b187610eca35143b38d430c1218142018d150c2e007c6b653ef8d8a34c29f6c7650ec61d846a286c51a694fae07486b48c671d9c3b286330ec235045718c1f1a2618740118d6ca5c33b4c9708e9ca7d30f0477ccef903894f9e15d8308a7cb1de43c553e3803a35b29f0c1831ba14a7e30782ff10c21dae3b5929ea7bf1d943b186050bfe1adc35e86910a014f7630483b1075e01c40378037017d4d360d7934ca7b714ec08853d78c120ec41d7802901814f4e16493d1857a0c229e7d3bd0781217642e860ea597183c965840a9dcb031c2814e7d877a3be40e14ced81d20aa2675c3ab074a0aaa673c7ab11521e5a670c77510e9015e02b800699bf14ec9e04cd58ece1d94316802b0c55301e3b387651dfa39f40fd8632967b1d943b086e695a71bf41f3889310ee2062532c3b501961422438c7790fa520563b387650c551dde0e482b28ee700ec00344b78082001a1f0c267092202b2184c7610eca33b43b387630c0a17fc2fb8649096e0c2429685330a6e14ec6708cdf19aa2b4c1e184ff0a02039c35b868f0a490c2625b87670ec6192418487610eca33b467786050bfe17dc9e880cb0ee61a5c34c869b19be32bc27f80e701d20ed421b83c315a62cf466a81b10b2e0ce41f087710f56058c090857919ce15942b38ee487c31d843b38ceb091a20541f04773a7a2032c18487610eca33b43b38ceb0ec633bc3ab860907620ebc3b98b3d035e165c19c93c10e760e2417282e7114e22bc6038ad30ee21ddc43887b10d02059c2468491008a3354532802b01811dce9e880cb0ece1d8c324864b06121d843b28ced19d61d5c9e986fd111a223c44a87710ee61ddc45388730f3a4f5c56981b1022200549e78a6527b3099c2488680a7af1d8c3b08cef0eae03940718cdf195e163c9eac3330e754f4e17382e115a6038c65753d1896e1d9c3b186490c961d842ff83b1074a4f449e98b3d00ce05fa9e9c3090ec21d94676876719d61d8c67787570c0a0ec41d5859706721cec9e088a707120b941738771180e2b4c438811f0d0200ac2468cd4a7a31d843b28ced0ec633bc30285ff0d2e1a642818cdea7830ce42cb86fd0e76220e44688419152229a25bc7670ec6192432583090ec21d946768ceb19de1d5c2ff83b1074a220c60382e504ca12dc06593c127a21bf4446888f0ee21dcc45388730d02178c248873b14ca0ce40328840a7a312dc06587610eca33b430283b1075614ec08d8ad2a78312dc06587630ec21d946768cef07560e9434b869b055a32ba25bc7610eca33b44418c0705ca12a43b387630c92192c1848cef0eae18141d883ab279a337c9e093d1096e1bf434d8caf27a64f549e78a65003a2b4c073811ea79f18241d883af279d4f563b387650c5a35b29e9c7610ece33ac132876519da0b941848757002a07dc3e687cf0ee61dd4439879b0d0217b4246849102223354532802715a512de3ab87630ec233bc3b28ced061212a44418c0705ca4f3466f89c10a5a338425b8612a7a31d843b38ceb04ca1d9467682e50ec6192432583090eae18241d883af111e224c3b9877510e61f3c34081f70922005453293cf80ca03029e6c6990a66163c37e84db26c622329e0c8830ece1d8c32484210c96085c18487610eca33b46778cdf2796381427784ed1dfa3b6434d93c107814f2e3b287670c594f26307931110b94f0640987c7038d3be63e28811909a2042441c7670ec6192c3b0876519da33bc4e083ab074a0e74639934b195e1a6c75b93c086131d844e08309110631ce348861291071d843b28ced0ec633bc3b38ceb0c32301c1d5864b269632bc34d830918e63adc667450d8ef21e7a184c3090ec21d9c675876519da)) (q (ReplayFast.packedGroup 6 0x1cec453877110a2223437c86bf0a4a34c428785111b4235ac05385ee9a731d843b387631a86165c19c8015259234ac69c8ae30eca350429d82e71b0e1a5c070875707560e7439d88a70ee2223437c86bf05960c2415f82c11d0d361e3b187610ece350c2cb8339002a4b246958bd71a722b8c3b28d410a760b9c3d580cd198e032c9e147ab835e1eaa69ccbd70ec61d843b38d430672165c0d787570c0a0ec46c34bd7863e01743b387610c1218142ff85f707620eac1ce8121034a2f5c0928d390af24d0c571811b09da4ed622593a4a5930c7c3b087670bfe17dc1d8839d259204840d28bd7024a15f469c52c98ec21d943b38d410ec6350c34c83390b2e06bc3ab860507620eac6938ae30236032c9da4d278a6606bc17380cf0f5704446738162863f0c7c3b387610f5634e402080e127de1d9c3b08a1f0c0a0ec41d5839d0186050c08d8bd715c603dc07c83091a624b2416547ab8ece1d843d585f70b66349c1ce83b10b6e507c5eb47ab8aa61eaa9fbc22f0c951eae18f80410242054c2fb83b1073a107c9fb87ab01860524a0fc46b03511eae02e87670ec218141d883ab0236360c3d58ae2a7ef1d9c3b08a1f0c0a0ec41d583a50196046c57180cd019e331c69582ad1a171aac309431f8ece1d846858d390ec61d843b38d43074a0e74392831e8f571d843b287671a820b9c29d87631a860ce42cb81af00ba1d5c30483b1075e058c3d587710f2e214408885ef002a029c9fb4d878756507a685c7630ec21d9c6a183390b2e06bc3ab860507620eac6858d8715c6507e08d80cb28424ed26c3cd0b0ec21d9c1ce85f701c20ec40d28bd70ec6350c3b28d410bfe03e407b8d310612361c69584b50af5361e173853b0672165c0d7875707560e7434c80cf02c61eac6c382caa7df1d843b38a1f000d4d0e3b08767073a17dc07083b1034a2f5c50f860501f203dc6988309096a1494964c6e10c25342e3b08767073a17dc1d881a517ae048c68583a50639361e3b886bf111a1be23f9c7670ec6193a070c7630ec21d9c6a1859725921dc407087570eca350445393d5198e0ce439d869719d503863b187670c921d9c3b087631a861d946a0833925921dc445385970eae1cec34c8d2b0d2e4f5466380e100ba287c30285ff0786507c983850881c34b243b888a70ec61d843b38d430672165c3b28d410eae0384a1e8d2a81c31d843b380e10fe6331c0668ae307620eac065860502351fce07080cb25921dc445387630ec21d9c6a183390b2e1d5c9e186970e7503866c381bf25921dc43f987ab0ec61d843b38d430672165c0d7805d143e1d946a0860907620ebc1d2839d282a058c09093ef198e4d0c53b80bd1bb603840038085063250d45eb53438ece1d8405180472686316a9f7c69b05c20a829a1c1c90061361e96487710f561d8c3b087671a86165c0d7805d0eca350430483b1075e030453b943f1a56510c34b869b198e4fbca0a804718b607246c38d130c66039ca204d878ec21d9c30492c90ee24e94a1f8d2b0c0a361c9a153ef8ece1d84a1f8d2b0f5618142ff80cb27de50ec28454438ece1d849648771114e1d8c6a183390b2e1d5c39d53ef8ec21d9c1d883ab0c0a032c08f8ae3019a331c30483af00ba030453b8d130c664fbc0e4804718b551063b087670c120ebc1d8805d018229dc30283ab023e356400f8ae2a87f1d843b388a70ec6350c19c85970eca35043ab943d8d321cea9f7c7610ece18241d783b100ba030453b87631a860ce42cb81af0c0a0eac0b38d550196007c08f8ae29b0f1d843b38609075e0ec402e80c114ee4b243b888a70ec6350c2cb87651a821d5c3168d87008e316c0e493d5198d4b263b08767035e01743b28d410eae182430285ff07620ebc3cb888d25922b8c29d82e7021e043400a80cb019e03046958a77003e344ca1d840327de1422a1dc3c327494fbe34b86150df94b263b087672876331c44687651a821d8c30283b107560e7408d942101ce38c4695853325920b6c18482cb0d1e1ad2964c3b10756181408d94211c620e743b087650ece35043ab86f90d7e0b2c18493ef0d224b22a1dc7610eca1d9c6a0879728722b8c30283b10756046c3b187610ece350c3b28d410d360a1c02e8a1f1c621af49d284fd01ba507c003543985c206bc29d80cd021950de0d88597019a5052a1ac1231a154f169e28e0ca8671e6c3e7c8770f9d500e0d89402a863148416553758eca1d849ba53ef8ec21d943b38d410c0a17dc719852527dd50be3b2876309d61a4435a542d8726043c400942b91221e62a12c2a927bd4ffe0618006a7cf20041c9528d9c6235d40848e0c99430ec401b93fe897317fc1d883a5025e05ea18fc31d1a1501763b0876700ba2b8c50f83ab074a328418f8007251a4f9c15687670eca1d8c3b086050bee0eac1ce9425058e1ad418480fd1a6212e459e8524a7cf1d9c3b287630ec2331ca1587630ec21d9c6a187651a821a6c9f3542b8d6e50963b387610c0a17dc1d5839d0d1e1a44167852528494a363b387610bee0ec41d5839d01860694946431f8ec61d843b38d430bfe17dc1d2839d007200ec18f857d2847342c3928d38a51b2f5c07b82c7061138863b387610cdd328670e87670ec23884a118daf2856328494684770ce550ae70e8e21284636bc3b08767075e0e74124942988ee) (q (ReplayFast.packedGroup 6 0x2d86a1785790ec61d842ff85f7078610e469780cf1c0637ec2bb85611a7d2c963b1876116f215e434b87651a8a01743ab83b10c0a0eac14382e127be1af41da8b6115ce047c00a8b2515a7123430b853715a52d863b28763050e15e49ef86bd0ec2351402e80cd1c0a185c592d43b1a29024e1658092964300e49d84b119c0a3b642698ef08af315e4a084ae58aee15ec20a93fe8127024c67745798af2010a571c0db000d15e69d2843d0ec21d8c9d2806716f2017c51293ff0ec61d8451280070ec61d843b283b10bfe17dc1ce80c50af2069469f8bd9024a1f547288b111c8d2b869fa8d14914f06bc19c87708fab1d8c3b087651a8a18142fb83ab073a14941658d3506121b140818e328ee3165c9d994148a2306bc9db431f87de0f22021c0432821024e3b1876127da0c7c69a40438126010c34b87650ec61d843ab86050bfe17dc1d883af07560e9411781bd14ee05fc00380c715c6046c3ea8a8f15ca2b9c2cb83390e76229c3b8888d16420c249ba82db0a4a2b84288852d0df12c861d583a5075e08bc0de839d0f7a0b2a571c09300860e941d7822f037a001c06387650ec60eac1ce8e231c522c8471182b526ea4b9c70e47d5820e0e941d7822f0086024c53b81bd000e031c57185ff076205fc34b805d0eca1d8c3b087570c0a17dc0848b2506124dd407e85251a6a34cc5b587d5019a1864661935118352c963b287630c0a17fc1d5839d05961a3c35b86b526a2132c28086331ad650046b34ae38eca1d8c1d5839d1be2376c7018ae316430c241658b118d1e500426586b495c70ad415f93751c2129de0de93fe94ab06c4173853b021a506c37e480b915e1ec642c87b08fab0b9c66f47bd8d1e184a319c3ef006514463b2876127e50c7e07e8e3281274adc0494095812a2dcc5a88129160102563198bc3024a341a049c5ff00861d943b187610bee024c2bd80910d22275435a84bb000d024e2ff83a5076205f43b08609075e0e7404a80911a0e024c05e939714e62f0c0928db300ee091c53c40938ec2024468385ff074a0ec40be8095008618142fb83ab073a024c1dd831f1c9a1584728811b034a385456d8bc301ee03e4184943119fd0eee235841e81271d8468385f707620e7409281a5178502464058313062a3a82021c6970ec217fc1d883a5073a14440be8043007e0c7c18c8a7701261ef453c809107762dcc5a88b010252202a1ddc3a5073a0c6453b8a550faa50bc1dd47bd874a0e7418c85ff076205f402e87670ec208c4339809515c633ec32e8da30f7a3962571c5ff074a0ec40be839d063202543b38761046219cc02e880b024e349432e8da30f7b055470340958ec21d8c5714093874a0e7418c803f14ee01cc3b187610126025453c87bd15c72de45b9872516a129de2ff85f70af91ef61d2839d063229540d787630ec21d5c6888d071786165c19c873b0b6e0d7c09288b1032e1de63bc87bc94ab1d84319880b9c820c4472347d58ec2341c5e181251c9a158472847698756046c01740438086504238dd3290d0118ce093812317a90eee30485ff2769010e28883a5073a0ebc18c80430ece1d8c324841508264c7c1268a7927fa0c241dd81d31d0a3a6411e8dba87770e941d793fd061214441ce831900861d9c3b18649082a104c98f824d14f2108498982170eca18cc35e84cb07a60f641dd46338c120ebc1d880bd0ec24d443198a5487773a941dd880b0ed21f540ec8e3d1d0a1c6c52dc315042518ce1d7839d074a144402187670ec61924209931f082a08bc18c82a726a24ff4184805d04ce12440d985ff074a0ec40be83af07560e741268a5b14ee29e43198e3d02aa3792319c7630ec2074c3194a798ec61d846538c9b0e4a320a53bc7611afa364c6cb8d8b04720c5464145118a224e9252dc05d0eca1d8c3b08b7716f22d445888b61164a0b6c19683510c3219749954a3b94ee28ec0268a5a94ef01240258b208a2317fc1d880410c120ebc01e80bd0242000c3b287630c0a17dc225942f0a224e1468586b70d1e14941ea47779d2a3bfc15e8ec88a2317fc304844b285e0e941d8831f02fe1a5c3b287630ec218142fb83ab073a1af4a0883cb26a20fbc1f6811f0aee0c6c28887771a8a34b453c8c2115ca165c19c8535019e007417187aa8eef0ec41d58605023e01743b187610eae2b8c29d82e70eee29ec53b8a5495c701743b187610eae2b7c55a8ae70a660b9453bc61927811dde02e87630ec24f8c319cc1d18461c94605451180ba1d943b08b77162228ec9f18a8e863f1d943b186090bfe0ebc1d293a5089613f418f86bc81c30fbc017405d874a01742ff83b10ec21d9c0708b7502fa4ee450f87631a86001c09b93a128450c7e153822f282103869d287610eca1d9c6a083af073a0e941d58d39269e2b8c173853b0c120ec402e80c114ee0c7c3b18d430672165c28880e10d321a6c6958cc717ae4e146898633003e35543d5804701961ddc62d40e18a22182402e831f0ec21d943b38d41075e0e741d283ab01c234e49a78ae305ce14ec1d880c114ee054c3b18d430eae35d49e08da70212007c00e8615008e38346898c1f18b64e149bc80f28a23182402e831f0bfe112c3b087650ece35041d7839d074a0eac0708d39269e2b8c173853b0762030453b87631a860ce42cb81af0eae18142fb8697285e) (ReplayFast.packedGroup 6 0x20543b187611a2a053451283b10c120ebc05e84d704c20f2c1e4805900ca4c1c0e8426180ba1d8c3b087651a8a185c02186050bfe3b6427f82611a5d135e40a805d0ec61d843b28d451a2a185c0a68a25018a001c60e8e2a84c301743b187610eca351430b8a25076e13446918ef100b24b7a0a6c1bf00861d8c3b087651a8a289402e83b10c120ebc1d583a5029a29ec05f80bd04c2345430b8c0715c20f2403282ad03a1098602187630ec21d946a2805d07de0fe40148ae11846186477e414d80861d8c3b087651a8a01741d886050bfe0e940a6826102fe2de426b83ef07f214245708d2f1dfa38346d380d30c32011c6648c230392317a26bc3b1029a028c302876884c3005402e849104ce06cc3b187610eca351402280ad0f161e1c404887710b620743cd82611a2a185c29b83e484c3005402187630ec21d946a2805d0eae0ec430285ff0bee0e741f783f90a1234bc29987f315c2375c77e8ee10c32135c61185ef00562b9c1738261021d2b863b187610eca351402186050bfe142469783ab074a2d823f9ce0d1bee4f1426887211c05053602187630ec21d946a286050bfe0eac1d287f3008a2b8468a814d1c1a2c941f685091a5e2d8634e82ad19912c960218e0d0ec61d843b28d450c0a17fc1d583a5278a0ab4664869d1a5e1c84281414d8ec61d840228ae11a2a0ec41d58605023e2b9c05180430eca351402e85ff029a2de40678d2f0a120fb466f8b6095c31d843b183b10756181408f8ae700861d946a2805d003e34946ba8b251ab11fce3b0876307620eac302811f15ce06fc021805d0bfe0e940bf8d2d16f2033c0668d2f199214243f980470092317c69181c90786308c9e58ae08fe70ed43b187610eca351402e83ab073a3554692801d1a2a308c1e18d8f0fe534b66c18d59014a36aa695c03b00d5349629d849104ce06cc30b801f015a0f9c689c78b1a17202440e4cff876217dc1ce81a899df03dc1638cee829b010c3b18761144a0ec430285ff07560e94065811f02f62b9c01c8007018e05341568d2f01a2332266fc0cb00861d8c3b083ab074a2de406780cd1a5e33241e182b3039201c266ac05d09221d8c3b087651a8a2b9c29d82e703621d5c088879d10b221e433e4cc781de4ee40794ca180861d8c3b083ab074a38341598de119920a446f84c5b819e1644a014bd7802a010c3b187610eca351402e83b10c1218142ff83af0bd2178c248848914f6348c05e8029004e0194031804518462b9c62f8b7905ca0cd4a0180cf17ad308670282b30536332260fc05d0ec61d841328267184600a453d4b2580861d8c3b086050bfe0ed426c8b249837010c3b187610eca351430285ff07560e94159850919921a7469747898f12216443c93d897af032c592c5091a5d223e1278ca68ce71d8c3b08d2900ba329c32e87630ec234a43b38ca70ce601ec6ea47d590f210a642c878887c3099c24880a884c306a40c88bd88087010c30a86970ec61d843b28d450ece1d5c21483e104c22b9c173853b0dfa223c44888730faa4f5c31647d58c2a01743b187610af31d5c9ec8a7a84c3010c66a826087c3010c13087630ec20f8466a8ae687c3011413080150086185434b87630ec21d946a2805d0eae06c4173853b0dfa223c44887850af20f8453d45798eca098402184290ece00a4316426188521d8c3b087651a8a1a5c1d883ab0af2181408f8ae705ce010c30a87570a761bf4447889110e60fb49e587d5079e34a402e84830af24f7c02186150ec61d843ab83ab074a0aa40e48c5f04c21a023eac7610ec60ec41d585790c0a047c57387650fa92b4e3b287610dc91f563ea868f0dc91f563b1876107560e7404944298eca010c3b3862a808715e43b187610eca351402e83b10c0a0eac569811f15ce2c943b187610eca35141d883ab0af21814569811f15ce14ec17383a50bfe010c0bf804502f600e434b8a2500ba1d5c3048403076a50bc00384b902722f6469f87d50d7e1a3c37c86b50dca22341e183cf1152348c69488290912161c2144ad3874a15e42ff83b1008605fc0bd80390d2e1d8c3b087651a8a289402e87570c0a0eac00a8007018e12e45ec811b0faa2b9c34782e70d6a14041da8ad307de34525bbca7b16c34f8c61140438ec21d8c2bc87651a8a01741d886090c0a0eac5b08043023e100c5738b259a2a185c5bb40438ec21d8c5928cc916f206bc2bc86970eca3514512805d0eae0eac1ce801518360b9c29d8bd70c2e186468a8c230052010c53d804504ce124405687890f0e216443b88950f361be408786bf183e001c6508bd901ee0b3e1678cee983f0eac1d2800100d207241544bd78ec61d843b28d45183614ec173801516c22de40d785790d2e28943ab83b10bee0e747028bd70dfa033c44a8d2f10b21e740878043183a001c06384bb034a395469f812517b130763b18761194200e401b8bd927c2395260dc7630ec215e4605c3b10c0a0eac6054bd78ec61d8430285ff0a022c446974b618ec21d8c2bc86970eca351402e8757076218141d583b516c234545eb801515a60b9c605c11b15cd2f5e02e87630ec21d946a286171c0a0ec430283ab023e35b45bacb7515cd2d863b08763164a33245bc85790eca351402e83b10c0a0eac1f7811f15ce010c5b093dd26f2308c30c8b779c0a35b45bac1091c55)))) (q (q (ReplayFast.packedGroup 6 0x9840d98267092202ac5bc878102f604dc25c8139116a04846888bd91a7e1ed41aa85b7032d010e02183ab074a1d843b18605012617fc2848d2f0eca35145b087610ec60ec41d58605023e2b9c021928c831f17fc3048093274a112c02c803f031e00543b18761144a0e941ce800727722de40c882998632024468842618126010c3b187610c0a17fc2848d2f04c2033c60542618ec61d840218605012617fc2848d2f0eca35141d583a516c238320c8c09300861d8c3b087651a8a0ec430285ff07560e9409080c3023614241568ae71a5e33242c883311a4d063e3b187670c9218241d783b10182024c02c85ff073a112c01f846b013a4c7c1244093829a024a08ec2c70dd5024e02e87630ec21d946a280931a2a185c0218a250c0a17fc379818f0796001c08e8a771dc9047602e87630ec21d946a28d150c2e4adc72a8ec90ec61d8408e40938ec61d843b28d4500ba0fbc049861918460eac1d7820881270fbc04983ab03221d8c3b083b10c0a17dc1ce818f14ee069471582610ec61d845ec83ab073a33ba0c7cec900b21d8c3b083a5073a00f40c741919ada1d8c3b083b10c0a0eac702811f16e9063e18c8e55023b3abc1878d1081271d8c3b087651a8a01741d783ab0416308c30c86f280b31d8c3b087651a8a01741d783ab00b2024c08e814d1ba2185c30c8d15278e308a0a6c7670eca4bd208ec09300861d8c3b087651a8a0ec430483af031e1c840a6811d14f602fc1fc8814823b024c6a5805d0eae185408e80450f120f820c7c0931b92010c6eb87630ec218142ff84d71b9d04763b187610086024c6eb8059183633fc5ec8a250ece1d941d886050bfe0eac31583f9031e001c0628ceb023a13fc663418f812635f402c87630ec20ec430485ff074a063c0be8db316f204940248d3f1a461054225418f8ece1d8c30485ff075e0e9414c4093876218141d5818f03220fe408e818f03220fb402c80430c0a17fc1d583a5012613fc15582ce81271d8c3b08ae70ec21d8c30483af0762063c0c883f9017e29ec2fb83ab073a06a45ec80791a520f3c2bc8092859f1d843b18cc915ce01640c7819107f20fb416780cb0762185402187651a8a1d5c2fb839d1a5e1a7452a81a917b203bc0c180c31cb90b3e02187630ec20ec430285ff07560e94159811f183614246648ae7059e38320c8c18f00b2010c3b187610eca351402e86050bfe0ebc1d583a503220acc3398cc90c32308c10583ef005632842848ae7059f0344697419180b21d8c3b087651a8a01740c88619250a308a0c8c0cb031e1d8c3b083b10c0a0eac0c88ae7059e04720c8c7630ec21d946a2853b03211bce0218efd1cea1d8c3b083ab074a0aac764829119910b3e0c780590ec61d845128767076218242ff85f7075e0e941ce83ef035238ac5ec81831caa030c0038c1d05330104117844b0c9d064614c801507de2f5c0c8429980b21d8c3b087651a8a01741d88609075e0eac05f820b16ed06463b187610eca35141738d4f00ba1d5c6b68111183e1e7442c88790d01063e02c87630ec21d946a2805d1a2a123430b8537059e0f9440c88770f3620546a786730196063c57382e70221063e3b08763031e332402c805d0eca351468a8617059e20543398d4f091a14dc1f288171122214c3ab83b10bee0e7407380e3035238ac6978b7917b206442c885ee831f0b3c02e87630ec21d946a28d150c2e205402c86730196353c0218efd1cea123429b83e5103221dc3cd881b10b220145128757076218242fb83af073a0b8434e8299022234bc57380dd000e06a47158c1d17b2063c05e839304ce29ea339c0431dfa39d43b1876107560e9461042cf8ec61d8468a83b10c1218141d783ab002a02fc53d801f04c30474573414d9bae37443788dd880b309843b087630c120ebc1d88059017e29ec0d9814d019618142fb83ab073a04740d48ae717b2007c68a82cf079e34a403c8cef1b5d0b3e3b187610eca351429d82e707560e7469a80f90b7a04343ca88b5108e145435f93ed059d098602c87630ec21d946a283b10c0a0eac08e8ae70a760b9c13045798d262b4a26bc4ff09a234ba130c05d0ec21d8c30483af0762016405f8a7b04ce06cc0a680cb073a041c088879d10b221e4130861527e23354329824d0ca61d843b18609075e0ec405f8a7b0bee19cc989847a84c301743b087630c120ebc1d88059017e15e202cc14d019606fc3b187610eca351402e801500b2307c1308029004e308c573861905ca1da40d8853b28660442130c05907de2f5c60f8015029a032c02187630ec21d946a2805d0eae0ebc1ce8a7b0366098430c8c2300562b9c3798e9b05ce14ec0888dd70f3a216443c84d70cf91bce3b0876300b21d946a2805d04c21864611802b15ce29ec0d983ef17ae307c00a814d01961d5c1d7839d0dea1bcc088879d0f32216444888790f0a02ac33e8653049e329c11f823d1d0909863b0876314f606cc02c83ef17ae307c00a814d019606fc3b28d4500ba1d5c13086530cfe21d443d887710121e6c3e98769184600ac57382e727b51da617281f684c301641fc8efb1ba21d8c3b083af073a098474a4059802a06fc02187630ec21d946a2805d0eae0ebc1ce8d15091a185c29b83e5180e206c42c8879102a374402c8a7b04ce19fc74a84d78ca6098611f888e80b3) (q (ReplayFast.packedGroup 6 0x36ae21084cb0799369e37886a09a7334e43074da1a52e4b7494d92c11aa9365e2a780ee888b11141e64d3f9a7e0f4a6c9cd2d081e363e2858d409b17158c1e983d5089a142c20793351a59361e23b83d29b070a3c6ac4d7d87b211341e94d7589a634da6b5c2911ab34b641404d55861e353e1418213050e352e10b81d09a871bc4366c85f110a1b3230fc6c90c3e1d1433b866c9a8311341eb4d3f889a102a69cd2fb095d34de98584ae9a6b00e40618169029d34ce007903e9a63102c95483b89a5f158c187840f050a1fc44134d2d8ac612ca694c67d1a4f33844284d2589fa0f32572c59b15c9348e1ae93608f3b14e43ce48198aa6206262dc1af2731057e0d7815e980718dc95148b58cc222d2049c1b101251dc60d7877095830cc49a64a558eb64f02454c75d2839226e2c5936891330bac9c845e5835e1792448c53518b5221e3ad93cc90ff4e2c560487d835e4cba43bc04118051e7e29a879e90db1d7452a42cf83620b3a2bcc58d0af121a63ae93d490cb06bca0a485980724ffa426c765273d206e17582c690131d949a946fd8eba1bf237dc75d0df51bde3ae86f682cb06bc0b24163835e058a0b0c1af02c1059e0d781668df31d7437c40ad836602b2054c1b3015119ee3af867a8cf31d7c33c46818ebe1a02088c1b1022104360d8810c821706c4085410f8362043a39dc75b0e7519f63af867c8fcf20243f347b390121eca3fdc85910351eee42c87ba8fe31fec3f847a78ff61e9a3c9c7fb0f251dfe3fd877e8f4b21343d24791909a1e4241ac877106920b643b882c8fcb21dc3f247e190ee1f82424c8911091210e4488842902f224440b4829915220a23fcc8a90ff1216e436887e8f4721b43d1478f90da1e3a3bec8870ef9215644d886890a7226443e460f90ca183a2f7c85b0bdd214642a85ee909f214c2f7480590a217ba401c84f0bdd0e4e40283928f33200c1c94195835a06520cbc1ad032d064e0d68192815706cc0554199835a0662246c48d0f311d5e3b187569a2b1d949ab478b83761e2a3b4c1bb0ed101660dc805883230ccc0c843e183660f8225cc58b0971342e3af93d899f706dc9d04cf989364e12677c2f1269503060dd80c0817706ec05d40bf837602fa0bdc1b702f502f60dd80bc82f306dc0bc4177836e05da0bec1b702f906a60da81a8834b06d40d2468d8ece1a32675c63f081933a63af9286823f06e408f41198372046208dc1b902351c663b287188eab1d843aa47178eca1c5a38ac7650e291c4e3b287128e231d9438841cd837a07320e5c1bd039507460de81d0834706d40d141a7836a069a3a9c7610ea51d463b087508e9f1d843a747438ec61d0a3c4c1bb0f111bce0dc86f281bf167c06f4ce586924d9a671c1f510030e4c40087cd91221f3266fc2850fda084a403c3930bde4db440347fd8ffa0e4a66ac3931012201a669c285042a1fb66f687ec99a3004c8854b75806e02bc036489d88ee0f5a430c21103aa070a41ec60f25862194430884d110e20f444e8b75096533362b0840f10d74cd425942518c1e4a3c435424b84960e6412846638c6a198a32fc7bf0385195e32f865700b9324e2a992b8992318d431d8eea98171d8c3b08c7719221c7c6474c038aea107a5f6c699192522264368888913f21b444f4beb8122300a5f3c76517d6302c5f6861717cd1ffe3ff8239047e3aca3ffc7ff1d091efe30793bb0f7d33262ff85f70afa031c2bb4b6196c22c943b1830916c21c7c6724cc7873a0eac16483a51d323c0c7658eeb057a331c77980c7063a39641898b60998f0c243b287630ac23394671871f0d824baa650c7670ec6017469b871f1a01321e31a8747184532162b392b898bf18ec2b3840e98471ccc94c889c90c715944314beb8ece1d945f54c219d323b2c15d8e2c983f086c1094c1da636387497082bf1d0d306e39993270965302e30c861b190d2fae64e8beb0c3a3212603c39d07560b246ea8dbb1bb2370c3a393d0980b211c3b3876119f2196c67d47dd8fba1ccc3fd88a298071d9c3b2876118ee320c63f8c7d18ce1b0c32c8f0290c7218c2594bd78ece1d945eb8ce919a218646694bfb8c7a4a725ebc7670eca300c602861717f52e8675c83af073a0eac1d2933f27a64d025bcc2bb2585198e3a3866296ef004c719477787560e741648777061120964268421104a102a433c8670c1d2dd6363873296c31d8c1848ccb0e3a3332592c72b0e4a010a570c31525392b4e31f92ca94bf18fc99d48b58cb2297c03c8ba0911f196464a487588424b2a40cc819108f198432e805c90331d9c53c86590e5631f240ac07900f62e7a3f9c5670fa718ec95747b5888e19223cfc1af019e0b8c088479d82220f94685879e8f331d7c132861b0d011e2e13980bc8f13129413d80be8f0f126c2cd860c8cff1d7c33f4769894602f23abc6b30b461d0a0bfc1b702fd1bd6a0287948de70bb402c46738a7e173424a860c8af30edc243842c89af17bca068198897306bc195812702c50ec632383cc859f14bc07c810c853306cc024859502cd09860d78335008e059a0c8c75b0b1e1a7c39d418f8d22031427784c681270b9c29d85ef2812043202cc5430235010e0c7804300b200dc3b18761144a0e941ce93ff0531010e02c803700e61d8c3b08a2500ba0ec42ff83a500860054057800714f6) (ReplayFast.packedGroup 6 0x10dc2bb46558a161d9c3b287630cb219546518c8f079e18ac64486171d2a38ac15d8ec88cab19643b285ff0bee1c7432a8c97191a1b8620885768caf3b4471882bb1d35195638e8699097e3b1c25692fb0ca912fe38e8a531c520aec74941438ece1d943b18c6f18da31c432c8c6b079e18ac63486171de23bf4764871d14a504763a38b771d3902460a187630ece192425f843d180e0ed4052864b0c2238843b086050bfe17dc1d2839d0636047467787290e4e2c4439084ff0dc202441eb81a9181620649d9855314f23adc32b80430d36319232bc6570ece1d8c45a86591b9e327c97c8c6294f31d9c3b08bd7190502461d2839d06361d8c2088413000e4ee467f814b14f2024463d871d19011b861d2839d063618443b387650ec617dc1ea83d30dc2104420981a9000e4ee40a5809118ea318463c8c7d190231fc5918c6705aa1a74298861714a92c4634a83a5073a0c6c1d582c91622104460e8b6096230e941ce831b10ee2faa08ec3a5073a2c4418d81430ec61d9c32484bf180e02943088e2107564f2c08e86950592073c15680c5000e01042098bea823b04741ea83d317ce1b842088e951d9238ac15d8b60823b1c8430887650ec217dc1d583a5073a073c1568ae5023a20661e7881918152c463b187670c9212fc21e8b110c951ca601f846b013a4f5c1e94143897e02943088729007e11ac050841f0286001a588c3af074a08ba394c3af07560e941ce87291b764cfa447c7471d7120663b388471032223c53c44bf9c420ed43b187670c9218242ff844b0c96019402f84bf00ce08ac0528217084217dc1d2839d184215dc18d8b1108f606a40a58091180a302c53c8bd78cb231f2588c611097e0ed43b387650c0a17dc1d783ab073a4af404c844d034a216408d8cdd0dc20f3c315802f040635b473281c30f8a20441e083bd16220f7c5eb8d671ac60aec6ae4cdd8eca1d8437582b519ba18dc9654cdd9d8239c46c18dfa98430ed471087630ece192430485ff0896192c032805f097e08ac30886050bee0ebc1d5839d0a4a0f5c1ea93bb08f6080c2018099005a069442c811a897f184400386090bee0e7459084bf19b9301e1da87670ec6192c3248e210c1218142ff85f7074a0e74348868f180e112c2bb80650456017c18d8c211a6a149466ec1a507ae026423d4c2187560e94a124c078d1e02947108c1d074a0e7418d876327fa0c246038c670e3e31c2603c3090ece1ffc66e846b180d195632a860e814b38843b187670c92029477593131db6308474c8ecb08423bec7818eb31e030c4431e92e49df71c843478ef31e0213441e08813101e1fc441d8285164a12c2734d3cb1df530867108c209ae31d943b080431a7a1a6c34c92fd0501294e38f9300814b4f0c7108dd50ec61d9c324864b0e4e182420285f708f617fc1d783ab07a64eec9d88da308960fbc6b882091cd21ffc0528a52a7631d9c3b186490c12181422393b108054f0e20293c3089a38843b387630c9210845698eb2a7631d8c3b38649084238841ec83ef1db60ef49d88eb28c43217c42a8620a7870f4c3b187670c9218242fb83af073a4eec9e0844707de030404e809f007a06929e0c6090c0a17fc20192a508954eee3b387630c96192430485ff075e0eac9e5814d07f2112c11582009b7708f411d8dbaa52308ec94847b58ece1d8c3da93b4a76f108432753b58ece1d8c1d783a5037a4fda9d9c8470ece1d943b08c9d0cb232929d8c63f27794e860f28e98a73f00ec21e841a8cbf086c32f4e758622337a734cd711df607a474c4d6d9cca00c46b64e659cca39d473c8e6904762f9a6b6d39f1ada07946b1539f83c607b474a539985de1c5a9cbc5a5067e05f29c8c5990af94e2e1b981a6a70b00ac17b811ea6f3028404d937584da03027c9c00d1f2537b61878deca6db002c7b753699fae00dc81e53679f8200dc80d53618996154c2635357802644f29a9c013240d4d3e28584cb09894d36160900ca6970afc1425343834a028299dc00d1e8b004c7a2532f87a614fc2924e519ca2393c1d9531b83ba4c6a994c2bd03b54c9e15e8280a63f0fbc104531d89a242f298dc1cf039a0a1c10b82810fda0842983c54902354bd60068f88a5df085c10952e7892e0f4a6c9c563252e183c41092fb1b254b866c78d2ca5bf003479152d98ce209ec04e52c99b5e4ade3ed87ef1aa94aa685e80c322f54a8e0fd83f90c5d4a662578e1187b2142c1ea48279c22209a947c3ff07954a3698e8282a50f4c741e0528588c23812772c2ef0e293b662308eaf87e20f4a3b5c76b0f813a863f6828285a30fbc1ea42cd85a20e5c1664e87857e4b0a742c2bf25dd397600991109cb30fb41e44e55818a13a4263461f8de2187a69fc3d91a7d393615e8f409c8f03340884e418c5e18ac17c87149c7b07947884e3389d60f321dcc4af107220dc41092a7081635f41dc4dd987da376c1e9844d2596142c2108dd9078938b62078e23a66a12c270ec2bf1b853856193880680a30ef4028877f102538463b782109c1b0fbc1e54e0785ce201a702c3e907a5380e1f683d29bef078c0e14df1847a08426f6c2bd19a537963dd83929bc320d44284ddb87da0f526ecc4cb1a71375e1e583c90a7a16843064dd18a821c526e4d30d0421370e14882809b6708e41084dafa5f64ac42b18ceb0962))) (q (ReplayFast.packedGroup 6 0x194276dc69107493b4e3f58839050612c41438ed1899603c2765c5d70ea13b2631c860e9d8f134c2584ec198ca171c20e4ebd857636b2256c4d11c5212b275cc50f25d53ade0dd81b508d6026a759c1e31cf93aae675863f25653a9e0b18195280a1ea21bed42b27cd0dee1bd837d1d4b30840b34e9d8b860d8c0cb4d53837606e40ee801d006a354a592c0cf019a2c926d1c4991b453a6e11581d09d3315942594e958b3e05fa749c3f907a5014621280509d230ba40e74e8d806600b429f84a3076539e613384910cfd39c617386f89cd3175c0d44e658aca12c2718c5450a7a0f52114c22904460c8a716c4d11c5712bc714d309077d38861a387569bf700fc235841a9baf3324973868c87630ec435e4dd588e2106a6e7c793102536ee1bb85d7034d368e136808f0179360e137864a9ae30dc43a84d6d879a10741e485450b8e166424a83b29acf0f4c1eb8ca38b8a328a6b1c4250779357617682c69a7717449c54d138ac238b267fc5610961339e2d4817e99bb111c2014cc989421a32663c5d30ea532962e385cd099120062e4875083e720040f94ca38a7e1e1a650c451081d31be6379398993f10d41f583b2993b0dbc2e881a899370dbc2ea81a899330da40d44c978baa175c33a4c9584e20cf41914c9189fe36fc2804c8f8636051a646c3470c821d5c1e64c8b8c961934644c3470b4e1d0a641c4970cd209bc3464c818ba2068a63cc5cd07651bae31e86ea98eb0da42e58145034931c67728c6f8daa184a636c6db1dc931ae2a0871698d314f425a852490130be44044c6786a20b549bf421f8b2e4cb43ef8165062a087a371c5cf06e21b8c3a84c65886e106a631c27b018131862a7811a9843339c0864c1d8a9e1c62605caab17ea033c5824c07888e0f22602c68317de300e1ba866c97df1a0c3384bed8b3616842634beb80de01ac13980be97cf1a0c32640438086375a3c3c0430f0d19ce021867297af010c9be4bb980864e1a306c04327250ece021860c8647010c1d9432186220c5484942b186420e5419142af85620e7c1574ba1923a27fc09389c88faf1f5c5e94b93824a2d3a5c4c31117f52dde6408c830e3a31ea5b0c31125892cf63f88282964b3be41df4b1189aa4bda53cc5c306c6201a529c29300b922d65ac8bc7024633d2447caeb1726049c5c44875815e00ba423c16507c21dd43d7482785ce14ec37d867f19c2224a412d2970c1e208497d840f089a4c0c1eb48198a164c8c1eb47ff862a08523eec67f0faa02aa3ebcd0502462dc23e0c31125391ed62b3831526411dde68983e48caf158c25840a5814a195a3b3d2c105011d9695684088ec700e40b4806e8ec305a406180f08e5308f494e4727808215d420e472197722eb407e8a988d9b1c745e146cb807610e420d46c9857e1b32331c76f0429195e3a386c88cab214c42e464f8eea1ee2205c21b274d0ebe25a8576873b18fc413840a8087010c3b38761075e0e741249429048d182669d871f1a05094612886628bff11ac9cf45f78fba0852048c4210779010e04880430ece1d8c3098649087a4ed225fd2fb102212fa256c4d1095912fe26883bf1c2212b21d5c9930cb226321d2c1bd0c25050e3eb8212812338843b387631922050c7758eb3074a11341d58e79097e024410b864a8123070c3e280910f8112fe71081dd274239a21d5c3ab045650421d5c6091c420e94226865702863b6c7598eeb0ece1d8c2ff8da308961094327821714be0c4476543a58cae050c7108eb3074a1ffc6ea93a507a638847758c910c1217fc1d783ab08964f0401b92a527964ddc0038cc90d96331a1d2ce2102863acc7108eeb192212fc3b387630c1e219c958876f19d60e9410844bf964a4a721d2c217276d0c26420880485974ef41df41438596050c4478ba082870e741d283ab075e0b2c9a08ea70636010c3b287630ec217fc2fb8721167a1b942bb8eab056a142c2b08ca125d612cc41f87f105020a1c0a18d710d6e3ada0a1c65b02850b2e1d2839d0636388464880430bfe17dc16583090e422cf42bb8726861338846488ed31dde0c4432a84be85971afc1d5839d05961afc3a38c1d061112fe53c84be8e4f0ad43658ec10dd70c4496146cb80862cf43b087650dca142c15a87211c421d9c3b186cb1de63b1c1888cd319be0a1442382170fde209432746cb8ac24ebc76584b31072208420788471805195e02187b50c25195642384be8c0b158425944bf8c1e4ac4433876f0ece1d8c965840f08422c94977864e829b1bc43a3811d8d96029644492dc81234ac494d840f164a084a02ed2d10501010e02180911c423a943b187670c9210dc0528043108e10847108c9100ba4b2c748405d814a010c11d87630ece192421b8ea70ec61d9c32480a50086211c43a404381221d8c3b386490eca1d8430285ff023a010c65284bf0e421a3c32a87610bfe17dc21b814d0aee326c774814d0eca1d84652805d075e0eac32b44bf8eca1d8408e8ca500ba02441d783ab097e3b8c0a686571dfd12fe3b28761023a329402e8091075e0eac25f814d0eee195e30c861717de4c7c64546559dc213fc5f644bf9d1a0eac1ce82c927a23af208ec3ab073a0b1c08e41438e3e326208ec091014a1d8c3b386490eca1d842ff85f7023a1c8434786eb0286195c32a8c9f193a1c7425f8c951d7a) (q (ReplayFast.packedGroup 6 0x1b7436f8a6b14c6040c70943039c86396c1d481bb074638dc155829114c1027e5a78c7f036a06dc0a585f9075206ec1d183ad07360c0c3a88721157e36c404f847115ce392c34993c4957f2d446a686130da2390c1888abe96a328ec4bf4abf8ca606d40d581b703722e5c55f8b230b6e01e42c58c770cca2d42390c1b5036e052c3908ae7836a06dc0a5863d25ba4b04721831118f91c861d481b507460eb41cd81b90d261b7436f8e511c8615841888e131c961c849dd80771b612b660dd81b5000638e404c82391b610c0e3298ad9036a06dc0a58e5b1a9a181c1d48c9106061c6456dc6830cdd0c0e12c81b5035606e456d830b06061c945738bd91a8a16dc03b8b77032d2b6e12c81b5035606e45e18adb1a22343c2db807706be065c39c8b7785ce379256cc1b5036e052c72d860707521d1439585b50e3a2ddc5e0836100ee065c3dd88bd26621afc38a8ad8969f31fc2fc83a30c020e6c3a9880b0e862d3a653c6930a421322648cb770e4a329a5a7c1b5036e052c72b8e4306222ddc11d8e3895b306d40db814b1cae35340d581b91a0a2d3c56c8d0d0b161bc429d8e5314f61a0c6844c7f836a06dc0a58e43062208c45fd4c7d9cb6390c1d292cf1c6d202e35381b5036e052c31e81b90d2e1aa463e868f1c86397c1888bbb15ae341c40583630b861d1c6808e570922295c337886f046250140ca80f719a5295e133867c901706dc5a48a571882190c3228d0519ea165c19c80491015295e0db8b49036a052c52b8335008e1904682859710171cec405816498fb1aa463e81b5036e052c51d4c7d939a184a354c1b5036e052c3548e4296a331f463f853b14f7099c2488d2894eb14ec70346cf8e8e1b3a354c6a914e70c44538c63d257d29be01d843d08391aa60da81b702960c4435383a907460eb41cd81b9042e097c52b84210d52362421e84471c9639242ab85611ca2063c6ee8a6f066a05943d787e1044206fc14782a9158a0a0c067928694df06d40db814b1bba0ea41d18b510e3a2d3c53d8e3705520a3c59446a9836e1aa402389150c25295e10b81bb036e01c46c4804b0eaf011c5a046a9836a06dc0a583a903760e8c1d6839b0c221a3c3488e431ca20c442b08e4b0eae085c52b80710ca2362410d8e370d52074252bc21707360e8c1d483ad1ca2181c0db8601087a10dc6c48e490436011c71b8dbf192237742698b448eaf06d40db814b1cbe18f473a82bf1c251a9e0da81b702964f2c35387571c8606ec31e81b5036e06e41888a45145e28d45398a610b6e162c1b180cd06623a9c07b8cde8eaf0e8c30081b5036e052c0dd93cb14e21d0c3538d4d03560eb40dc87571c860c445228a57145e28d453485b70c8e190c2c58535019e29d45378ddd09120a9c402822f265a01140b053cb836a06dc0a581bb14da28ee1888e428d4f085c0da81b702960ea40dd83a30c020eb41cd8a710e861a9c71b821b1b1201c421e8e4b0ac239440c78ddd1c860aa4188828f14c11a9e1d18601036a06dc0a581bb14e21d0c10b8a7b1b121a9c53a804d14761cac51a4a7594ce1cac53a46a7836a06dc0a581bd1b7e37740dd8a7107520e8c1d6839b2796392c21b8e49074a1a9c3488e431ca20c442698a68a79706d40db814b07520e8c1d6839b0ac23b6c7284a7b874618043a181b5036e052c1d481bb075a0e6c0388e9b087a1d5c35480691c9600042b084c71ca129c653887250e3a29ca538ca710e5629ea9ddc03f037606d49dd53c783f607329e2c5611ca14e66171939890d721ac20653c3857a01729e0c561255d0e7611c839ca73b114411e839c97ab0b9c29d939c8d9b1b34392871f17a91b363668bbaa77308c40dd81b5089a027c9dc53bb846202629dcc07b1b614e9628693e527492dc65b8849104ce201c1c9815902ba10a4a0c83e1030604325b8c26716e1024e133853b05ce0ce40498b71831a062c0c38393085250645b840938672165c24882670a760b9c40385ef031206149f283e102aa024a9dbc1b5177606dc1b1835b012a4ec466553a7a83210a429c93a6a76b17e41cd86d70ea14ece9d88094a7430b8c131801d07264e6421493a0a76317e41cd86d90ea14e9e00f848f274b04449d0c15501594e6600e826306fa04429c9c04501590b0e3fe87f705852bfe0da81b70252049c3928afea71706ec0da8a4504ce2ef29c3c1b5036e2efc0928b4c972706d40db8b92a6fb06ec0da8a45092212145de866517694d560da81b703722a1c0928a9896e30f840aa810c96df06ec0d581b703722d245b88b6f14722a345b68305061a1d6c17382670922335443d867c97a32dbc0918bd0a647048c2cb8bd2a63f06d40db81b91542048c54653138ffa1fdc162530981ee0b646f28198a60706d40db872b0e3e1f5a6f6c1b5036e1c745c9cb931781037606e811a9adb08ec6f646cb887235b436553018b424bf671883b2a5f3167c0bd52ef87a60f5c1ec850b1c5542b697790ad09a6477a977c4d109aa4292973c21b03854af60d781b3035a28cc0138af2a567168c1a680e502fd4ab62cf817c9e0717440d24eff806602fa77ec2f50d621c6277dc273018113de27884f707653be621b841c9de70f5424a83d69de30d0c1544eef869609a41174eeb9d3215949aa4ee9883a124c20f4ee3892e1a32770c22b1d36111c646c64d191a) (ReplayFast.packedGroup 6 0x190432287d7111e011c10f4093813e0ea40dd81b5035606dc1cd81b9139a2eec56b8a6d02ae06140c6837b0e721d7429d80930dbe02541b185c316e234041c1861502b633dc6418c7b0f7a096403b930905921c820adc1ab013e06d45dd81bb14da06e456b837b0e721d7429d818d02ae06dc04989cd0dbe02541b18b711a02170c0c2848500f2056c12f8c410c861f5c2cb8857115e1cea0adc799100e1dd40ae80a8812706e456b837b0e721d740dd8a6d036a2eec04f81ab074618040ad8d010126061a0adc1b51776027c2fc81b70736056c1b1835f012a31ec184c6670ea5056e0dc8ad706f61ce429d875d031a06140ab81bb14da06ac0db860b075a0e0c30a868d02b633543d788b11882011c6d280710c821f5c2cb873a82b706e456b837b0e7214ec3ae818502ae06ec53681b51776027c0d581b704be09646208c7b02b6191433387d719ea02542cb873b0916170c18443838eba295437e8d05112e190c66a825f18810dee0c6818502ae06ec53681b915ae027c30383a903564edc1bd8d510e32185438d8d01109a188c6048035003a35ca1bdc09f276e06340c28157037629b40dc8ad7036a2eec4e681ab036e1b7c04a875906f634041338b7119aa178429a88b119fa1cec3568d0486f706d40db809f139a1b7c51d8094831b06140ab81bb14da06e456b81b51776027c0d581b7071a0b6417382df0e421ce465a93b1012a170c0c686af0d621f5c67e85970a6a033c39d8771115e011c0248857188222d424886451a0106360dc8ad705ce1ce416c8721139a181c63841858746180434b8185030f1d0c6824185837629b40c38c41008e097c0dc8ad7036a2eec04f859707061ce429d82e7031a032c43e818506f506361c187390d3233f434d8cb503722b5c173818d037629b40c38c41008e097c34b8157013e181c1d483a30c020acc28481bf0786088467893a70fc50e0e34b81bb14da061c620825f070634043ad815703722b5c04f8607075206ac38c93b7109a188c6048cf105c64e9c1c9418d8d2e06ec53681871882097c1c18d01008e06e456b8607075206dc67a8071031a1ce438c884d0c46354c604418d837629b424581871882011c12f869702ae06e456b81b51776027c30383a90746180434d86990a760b9c65a8cfd031a032c1598509037e0ed4417418d8b2e1d6c43e818d18b5061e34b8157037629b40dc8ad7036a2eec04f860707520e8c0ad87d70eb6165c3d7838904c6099c6048d01109a191439c8cf50d3614ec2458049196a072415980cb02ce316c3d68187285604323d7c15b0fae165c0dd8a6d036a2eec2fc860b070634043228cf5091601243d78775105a02a4215807300ee01e42028c7b19ee19a423d47af837629b40ad87d7070634043228cf50092055c0dc8ad707520e8c3d78299286e032c1568cb48707165c3ad8157037629b40dc8ad7036a2eec04f8607075206ac0db809309221ce438c93b70c2a342c43c887b19c210a466a8a6105b230243908809276233c404a85390b8621420adc157037629b40dc8ad70c86191c6808cf5009216540ad87af02ce032c1c180cd19690e0e1d483a30559056e0dd8a6d0922099c2fc860b0eea20b467083e1085619f40398451080a194c23d8cf682af027c1c18385066a056c19881570672310465a8d050c8634045a781bb14da12440dc8ad70c0e02b4a1384290a6a14ec43c8cfd0e721a0430a8efc969f06ec53681b9002e2b5a59ac73b09160c2238dc26709221c6a573c1b7037628e45a4809f04be099c58e864314c52b6e3208dec95b312446938d0a900b122c0248805105210aa053c1b5036e027c55f8845024a24cc36f80950b6a1d640dd8a450b164d5434b81ab03721ab435780f3176e2e9429a80cf05be029a422c09f157e4d5434b81bb036a06ac0db81b9122a28d457886df0b6e02543ac8ded0d5a1abc0798b451652161429a82df01a2029e2b385651bf2136c537884526c635fc2868805014e044255fc09f036a06dc093812912121b7c395809494d706d40db809f12421b7c04a8af906aa4c7c34b81ab060a4c0c18986ad0d5e2d9459882df01a24dfc9ae829e94c706d40db8b6d02462f3a51dc7bd1475298600e82e3015a056c66a4a3b8c0e0ea438b81bb14da06e456b86830c4a188c6048035003a35dc3a38d6e8dbf17e41cd86de8e73027c39c8d0290171e643e781f68faf027c0da81b70fad1db60918b308e7306d40db8bd08e43027c0da81b719962eb40928b348d530af44d646a785221db42574609884234da181c469083d052e31c9290813f06d40db814b013e38fa128c63504a1027e0da81b7029617e41cd8c7f0606027c36f880a813f06d40db814b18fe027c5a786070bf20ea41d1860107361d0c72d86a71cbe1d4438a8adb1ca61bc43048d3c8d4f2d3c35f81b5036e052c72d83a30c021d0c04f8c7f0ca6353430383a90d521c84353866f04b21a0c38c8a3b036a06ac0dc8bbb15ae34146838d0306c6170c39c933105ce4d62390c1b5036e052c31e81bb0e8a390c1888bbb0e6629b403b88a1277236c49588cf708e2103c72546a9836a06dc0a58a3b18f5027e1d186010d521d0c04f46a9836a06dc0a58c7f060617e41cd86a90dbf1ef43a8430395b22d4204fc1b5036e052c2fc81bb0736027c35387511c860c445228303074a))))) (q (q (q (ReplayFast.packedGroup 6 0x12c056842d002a007c1da8b3f0c4e100a0acc093013e056c09281b702ae2c1c0dd8a35036a12142478b43167e189c0ac818882af027c0498125052e06ec0db8a350b6e00d49aa82e70a761d742fc81b503560e6c127848b090a2d045a1864117261c740ab4297836e16242c38b930c822d02127c01d04c6087e0c585ef27ca02aa0adc093036a06dc04f815b031302541d186010e8637b20aed3a50bdd056e04981b5036e2bc42c581bb148a00d404f93550a761d740d5815d02b618540c48ad9177906262fc839b0d061d4a0adc1b5037629140d5860b075a056c5de868d02b2194c9be8667176a200c5cb883100f611620adc5f903560e6c0ad8a7a82bb027c2af809282b3182c1d686650d19029e36e8612806b024c04f8607075206ec0da81ab036e06e401a81250b16049c5228a99177e057405388090e3221345d8861502b22ef49c585390ebe342c43c93a710ae0b642da93b30e41029e049809f006a04940da8127177e24cc0db80a682bb024c04f8035024a06d40938bbf126606dc5bf815d014f1b7c0538ded0129057604f8093006a049c0dc81b5024a2a640dd8a45003a098c5df89330c0e0ea40db87150e3205640ae80ad008e01244478bb30c8e184c5c986d10d9905760da81bb148a0ea4303871902b218540dc8a99003a098c17186010f0a10a4a15881710f21e7c3408bb7177a188c5d8853907ce299408841598922123c5de8623176100d6049809f0c0e0ea40dd81b702ba211438c8159043e4d5451a8035031212442478b4b0c462cfa0c4c1bb036e28d4583801d04c6093c0554035837606dc51a8b07003a098c17181b515e20ea430387190c2a06ac1d18183031200d45a5875f1a161c6c43c887b283221c408581f7019606fc14b82b3165100d60dd81b90c4600d46ad424f837606dc51a8b07003a098c17181b515e216dc1d486070e3218540d5860103721e1421493e52856205c43c86811696188c01a8b3f1a8e14e41f385ef02220ed42c280cb0a122d1210fc3a90c0e024c42287190c2a027c0dd81b5036e0e8c0dc8129146629f457482e304c6007410f8afb0c461a0c01a8af31ade35cc29c848f060a1f440fb81f5037e093c055878528560444065829b05662bba127c1b5036e0eb41cd8073047e093c5764305836e06ec0da8a33091e06e453e8539030d087e0da81b9036e027c049812914fa06ec519801d04c60b8c2488d0b10f221ec2148871015600440fa4159813e024c0ae83a90c0e211438c861502b2202410f81bb036a06dc9aa8a3515e22d2c59f82670922342c00f8879085201d4055421f8752181c04988450e32185404f81bb036a06dc0dc8129146629f457d8af30922342c29c801f031b21e40c3c7fb07c905760da81b7270e04a457e41598126181c1d481b702b22d34422884c82b3024c04f8607075206d40db812915fa2afc4264093813e181c1d481bb036e024c4908b49147205741318267161e298c0ac8739109a18943de871682b3024c0ae809f036e2d240dd8a3904ce298c0c38263161e0e240da8af903722a341cd853b02b2043c07b881b16750566049815d15ce1f5c0db81bb1472097c58e809f1692099c531864516b2164c2458391036a2be40d5942b109e17040ac8b5e8317060c0c5940b021d061e0db81bb1472098c58781b9151a0ea41d68015003e2d4c3138208830b14ec173942c82bb06dc0dd8093147206d457c8075030a05740db80931692027c0da8af906aa06e454681bb147224840d583a30c020c143a186df012a1d642e18a6b0e720b9c3fe8799280a1dd40cc800b015506160c287d7036a06dc0498b491242027c2fc839b062a1c7c39b80950ea21ef475a4185836e024c5a487d7065a1d6c0ae81b515f20d540dc8a8d037628e404f81ab0e3e02540ac8b5f00f217049848a7516764ec439c41598bf20e6c0da81b7013e1f5c0498b490e3e02543a887530ca624840ac8b6f0da2184a0aec1b701262d240da81bb1472027c2458491090a22d45318b5f0c821f5c0acc09f0bf206d40db839b0e3e055e04a86650ea5024e04f809302b20574186815682bb06ec0da809f0126048c52681b70ebe1d6c5318bd30c82190c5e38071009235220acc1bb036a027c0498123149a17e41cd825904ce2e7c5318309037606d404f8093024629341338a63036e097c44786430d9a1f5a0abc1b5013e024c091931f036e0e8c30081570a5e14d429d8bcd17961ce49da809526061ab43a14157836a027c0498123263e06dc0ab82d905ce0b7c5d7873917564ec404a930307461804357874282af06ec0da809f0126048c526832b263e181c0d581b70c161e649bf83930fc220b4670932d28324e9c5e28157274205740c28807264616540ac8591116a04445e58641002a0f0c53184030c2a1c6a0c2c09f0126048c0da8b85178a06ec526860b075a17640c2867d14c6189c34681870fae1b343328667102a2f220c3c1bb036a027c0498123149a0cac98f81b70c8619044478bc7008e08841308b25085906160da809f0126048c2fc81b70736194c2298bc9079e2f342dd8753012905760d5809306564dfc0ab879919c21dd40dd81b5013e048c52685f9036e0e6c05480470092223c45a86470c8a1f5c5318a570d9a056e329875282af06ec0da809f0126048c526832b036e122c24888b514c6) (ReplayFast.packedGroup 6 0x342e06280c322e934260f292e69a0f134489f4d05805a1da40194d0189a63402681c291051e432a680c4d121952dc61498b7099fb1f1c67bc28f038933d614992fe99e30c4c7754cb5861e084a659c311042532b61958890993f47540f491b0992300bc01683d903ba39f263fc0ff25d531f62a1811898f70a6c26c80d51b9e0f0263bc26d064531c600080af254a026c636c373034931a62a98b10822f045c08d854d0061319e22483b298c7171c9c84c6190224ac469f83bc9883204497d8c1da5320efa5ecc16901d92f5622d841a97a709d413d806c97a3107c20d85c50b3615ea5e7c3f900652f36155834501d92f2e2a19336865b4ef41964bc98c7618f48254069836e06ec0344bc78c7a21725e1c15302552f0619d82aa94c3158c5304bbf85e603b240dc1ad10352ef60b980ec976b03141574bafa5d212ba06fc0df00dd2eb6224817300dd2eae31c886697530c3c3f8810505092e4e09f8b92974b0d941914ba387e600ba5cfc6f10d911db65cf876d15de049c5d5476d82521db25cfcb29196a04945d24b9787ee0f525c9c33f02f52dfe71884c496ef0c3c9694b71861e0a0a5b7c41f1dd231e2561ccad174603e45614b6d99662e9407c8ac496bf172c0d14ac996be2ea407b8ac896cb4034805830f20092d7e08180fd152d2d66035834900d92d4e0b980f0969f06e45a74b51a0b60a4483a4b4f836e03aa5a6c26d017d2cfe59f9003051e41725a5c49307a52d2628b83f507a91d9e0e287670f852d0e1ba8752912f1de444b4b41845a08941914b3f85220a6c7fd4b3b906e4b5c9538853038a0efc30e86a0966b158c2064b2585fe4b3a591c3f307a52bfe57f9040963f0c549454b158a2e0f52583c23b209929e653c83d495ff004c80a4af98b32168420e4af38c7e103a573c01320312b6e23483d695b303147fa443380761174219841a95af359c20f47bf8c761efa55fc54b07a92a361ec82ca94f7004c8054a798a1634e253ac013201929b696b87e9259d2996532902a94d70fe41ea4a658026401a531d0430026405a283d03b00264042282c5070bf61412530ce230819295e2b0863b25ed295628582b50dde1ba251dc3130aca4baa51cc57b002d28d614888b58626159497f48a98026404a447c46907a60f5c20d8ca3083d2196234939e90a313442699002909b4bdc9e788458aa6108420e482f842e01ba40dc75914f120560d89308814b18d405248098eb2348a0acc53502b11c6e0d9871a900f06c45ea480583664e622fbc63d0bed1fde31f8d2e8f3b06c43ce415d86a20572049c2d701251b2e01d86ca8fc30c9c63347d787d2327a3d7c1b111510b8e24982e28567099c159415b84b6056a3c2c2eb1d211dc621b8ec08a231d6c288421f8d5e087a0c4c2f9031100d629d803481bb152406e420789fa0f2a102c207074e081239cc53b1ce11cde176811a8e43171463446df8b2e2192366c2f910991aae1b78f028bc300fc75b45d986ee3b2a2c4c3771cd116062a588088aff0bec60e455f8a8231b2229c4a518c50e4617d8c60871b0dac40043838a9a4e121bdc1bd1b7d0cb61ef83be861b126405e4309886e0c7a182c6830c590b8e24a83c8858b0e641d382c68567124405487d514ad0a5e2c085f10afd093e29b86170df5087e1a382f504171d0c2fd8718839316743a1418b84d2091a0c4c547109906160d882df26fd057619382d50f31056e32e867e82af09ac04fc36d048d02561d383a10551024e1b0852f01fa1b1c0e9810f058a1fdc3ca4075892a106a01ac2e70df5005e0da81b7013e024c00b8035012a06d40db8127025224241d1860115fe1b7c3a1403581261cac00bc093036a06dc04f807502ae049449986df012a16d40dd8a450b1600d49aa853b0eba06ac00b85671009005e049809f02ae04940da81b700ea24cc36f80950b6a06ec522858b006a4d54173853b0eba2ecc00b815b0c8a223c19a8047280603345d288910c261aac5db415b836a06ec52281ab177a4e2c248815c82b3033c08884dd26c61e5a00bc1b50376005c5224157813e024c9aa81bb036e28d400b81b5036e027c03a89150dbe02540498af10b6e06ec51a8697006a4d54173853b0eba06ac0ab81591696056c1c2825f162a19143218b41166a2e4a0adc1b703564d540dd8a35036a2bc42db81591696087c2458adb168105661338491043d055e0da81b715e2027c03a89150dbe02541b18093037628d49aa80350eba06ac2c485870b0a0a5c5c98b41168a2d2c32386b304ce2c54594832f01ea061203ac093013e056c09293550316027c049815902b604940db8587168216145a281bb146a055c5a5803526aa01d40c4418b836e06ec00b8a34831306ec0db8a350922099c173853b0c0e18040558785085250ac43c81111a16032c30b850907862cfa0acc1bb036e024c04f815b024a28d40ab8b4b0922099c2db803526aa0b9c29d875d035617bc9f28017031602aa0abc1bb036e024c04f815b024a28d42db803526aa0b9c29d875d0bf206d40d5839b052e055c58381590bde214442b93e50a1a20b445781c9162a097c0c48b410c822e4c58f871d100e02541af87530cce2c8a0e4c297037606dc51a935505ce14ec1d483a3075a190c5c988691652072415980cb0222005400f820b0c4e2cfa0c4c1bb036e28d4303860b04be)) (q (ReplayFast.packedGroup 6 0x14309868f097e00044288ffd1cae50340078635204d3ff686484d125de003c31a863b1ff9468e17b933690a312fc8d180050c261a3c72b8851289d468e00991a309a24bbc2268d131c0d468e00286130d1e4aa2864c63b234536a625f92990c7a18d431d93631cae43240008da8a843116c23383b3087615b420e5299897e4a6472b94209b53223c0078da8a843004ca1653638026381a94cc0131c52381a809c42504363aaa51ac4d1146938be14792910f8e1fc467b81d7050138a62b08824897f12fc7148e2f0022452c72b90129c5f44b431d929710ce4a6c94c4e29897e00149b181210192032c309868f1c52395c09085651c5e18f431a94209c5f004498c90169c530c4ca40856510ce4a5c98c87a710424b8c8a78e2f28fa2cd26c5ce2907b2362aa41c4251d554d8e25f80050c261a3ca41936325221fc4a43863b2909521e8a7829305060c4489554858ede158494c8b112265520ea088a79283a18f431a84692261504672b9410a90318f4a3fc63b22554d8e697936328f718ec2b09318a5331fc4188828503b20852714c4d11c52195a51cc39b0c020e8c18e8a38897f51ec002911d0aca1ef489184d1097e39949778839089a208462f911b222a3b2494c547d8e621094453812aa8f70014309868f223a3534891929105261fc4141947986224452a3bd475226218dc89554758c7218fc8a65473a7361be29e9d3d300264552a38c013225951be903801120b543f687e9130a8db11dc0089056a8d7445415f91fca8d30c4c14153b7857e4edaa33c2bb057e4892a31c00115ae518a683d13d1a0e1a3c8a0856528cb0c546435463801e411aa30c565062a3a64080812ca8bb003ca2e545f89a2513aa2ecffb0186407a872c01324413ffe0078ffea137439406280c72135516e23583d6a8b30004a045457801e4112a2ac00f224521460078850a8a7003c82950df802644aa7fed0df08ee3ff2a28d0af018645b26f2cde50dc9381e85a80c322e521462688e0710a13fd680280c31fe9513e000884c8a1b143445f544da202030c8455195a1aa030c8ca53b1a2fa030c85f48898aca4ec2367d2dd11121b3aa25c23d0ffd51260048f72a88f002c0078f18a88b368488b544380124022a20c00f206950fe6d09114a87b001400086dca877368479f543580123cf2a19d0412863003c890542f9a9a50b40619028a85b003c7fb5023a162030c8b74ffd9ffa030c8114baf8a1e2ebc9a55429a16a47cc06191731b424802a12d1bf0d1e46f2a11c6291a295086000940d2261507e0cc87798ef222faa0ec4d325dd5056008900aa82350440618011200950460088ff48dbb11a444783d70c260e6c1d685f90c0e178412385250dba19d2a06c469281143f6007904e9e4f3c9c0618f38a10f421c06190fca817004480853bb9cca20e49dd883ea347469406190e0a1bf437c06191a2a8132f441eb53f58dfe1b926ffc0c31bfd3ffe7ff80c32049036e0fd83f901b64fd45e754018ace103206dc1fb039e036c5e753ff802241927bfc00d1efd4ff644785e127ef003c6e653f5872218c29f9c4771d254fc60068f40a7df11ac74953ed80163d3a9f1c371058d373e37486e51b9e0f5a9f0c0131a154f7e0089012a7bb004c6bb53db80263dba9ecd20327af004482c53d58d761ad417a8c6aa7a34f449e9d03d001e44729e8c01111514f3600991b6a797004c8a553c5802647e29dec01324594eee94d87f11aa94ee618992e496f30c4c5bc53b7a2020aec8be53b38e6a4eca9dac01323f902461ec8090a7670a1c35d53b18626321a9d3c4211bf54e96235800f20994e86755821706f54e660089116a71718fc8935387802240329c2c01122354df694b823d25361ffa9b1d0ff018642229aac3750cd6331a991c63f1b254c7e29083d4a613004488a5303861e198e961886703b2198a974c01120294b860089006a533000470c888f22414a462698c1c9ff300447fc528b94a64932943c2c121b1319e2208c66a3ab136486351a780163c6a872d1a7018643928d0cde70725425e23a846307654176291847507ad3186630860ea053003c80d4e918ac63a42801cc1d051e1e4c3f88e709dfb00040578173089201aa748c6371d213bae149909e9d9718dc22892b89afb0ef46be92ca9d233a4497d92e125713b062918eb788e60f5a748c6370c1d39f631c8a789ce3035407d82809cd3004c8b64e5f802647ba72bc00115ad394e007905a9ca302bc0354e4b8026480271bc311050934c601483d287730ee428583d507ae0f642268d309bf3004c6fc4b978a362e5a709c01320811b26378850f0d912b5e2f08ad69c0f030c8144d478026003c8214c1d907e204c60e4a7989a629e46a34845878221142584a7987b229e26fcc00f207537b62eb81a49bcb1ba46e7c371198d2b5e6fd846b15ad36fe83f80c321e536c617787189aef44ec06390f29ae744ec062907e9a1b343406380c52125359e8c780c3219d354e89680c520f933f667e88669aa341f406190f09a9b41ec06190ee96ef18fc5bb4d0b9a1642dc063908e9a930c3c65a87ed8fda4b3a6a3c4d30595351601a8d3fa836043a69ecd3d018a030c8d04d3da1ba031c84b4d2fa106030c87b4d29a6d600d2693c0132435348e42184da8caf134432b4d118baa0692687c3d90065343686880c32321) (q (ReplayFast.packedGroup 6 0xa3c7384cf18006184a5d4c013024212a4007928b147728ec5d4863d10cd28ee6788a3aa5174a2c81a52e1830624c2963c2e9058d4aa60fd81ce94ab134414886a1095e295414052998b9a1bb2948c63d04294a2e01f846b17a2516a56bc03f15ad469e341862a81bf000406f5195838e453639a9086a1cb085c988509b8c7e3682422c4d11089421e10b8650a09b04541d950238a7a1ba27fec2bb0dd5341e15f8d069d930afc3674eb990821cea72bd2c1113e0a0c9d987309b534b046d44e53857e3ae26b3c63b25b91b7625486dc9a0f143c3674a7980163daa537c63b14f11b7668384bf0dba408ca3192328dbb12fc68386dd2046359c5378ffd1d9129be92e8e571ca5037e537843d0456037c74d4d67a0461b7468384bf1acd381e2e7874e9acf00046b38639232a49747038e529acf29e46b38e5728b91b7625f90231a0e000436e8121281a392a36ed023097e001400086dd240241346b350239a0e12fc72f8d07097e18fc6c9863f14f2004c8114ff58c7a18d48984e918022411a73ec00d1e39341e25f8ff51d22341c8938e7d2279341e8938d07227136fe3a385f69a0f0014309913d0c7236fc683944e9d233fd425f8e91080a51dc53c4e919d2244f2837c4a308053a467488dbe9feb12fc7fa941d08d244e49c58a78a09b5074234946c9feb12fc8938dbf1fea4c8c89c4e2f8d0618ba3fbc63b10cd12fe71780130fee12fc8964fff8022413225fce2f0fee12fc78091569e4f13646d34e2f9c5e1fdc25f91f528ce1baa717c7f72239362e18786391d0d34be31b863f24952226008902c8fef34bc44487f7002638bc8828d8b1cfa443a6c5d41d08ee4b82698c63b1c5134be4448013111234bc15e8d311b163c9c7ff90032256395ca0a50038c724c0a7ffd14d1cae4ba2793cff50dd644aa6c5c2bd1a62354631d8d929a631bac6a84d2f911212fc89a944d0c7a4c0a665d3150ca12b96019802f04ee080a444c7f7097e22246658d2f235e51ac5724d2f89a6400c8df850f1b15332e44484bf1a5e332c8fe946b1e4d332e4448d2f1a62332a793c50f1475332e6978889024212fc158863d199650f47fe8e57245a1f6ca2590449997159418782cd02420a5c665810519e303fc6784d2f911212fc69746cf8c6a1b3a6a6d2c10c724b72444cd4d1112448453c863922293536444909b1112446c40c8a7891133c9c7fa84bf1a9a448444491249feb0004234841f0836154c21092f29e4f446c6a693232229381e269846b1bf6107c21085531c0d37fe1fb83d09b1f18e46d04d6d8c7235b23fbcdff00261fdc6c78e571bfe18f4a204efd802240726ffcdff0fee363c72b863d28293b1e79f8009201537fe88a8d8f0fee18e4a1e91209b1f363c0098a791b1e1fdc6ff8ec71d0a395ca204ec78fee395ca174dff9b1e1fdc25f93b11cae3684a294d8f94f2363c3fb94111cae3684a0a4d8f94f244546d08d4c8fef1fdc6ff8d8e9c9f003c8d34e07a6163b1a6c7c7f71b1e18f48954d8f8c761fda40cc63f22291fde3fb801310311fde40c84bf0fee487428791f31a62381c2698d8b895e20fc3f88311269534c628782bf14751fde53c8819097e34bc09080c91a620afc28787f71a5a4bec41c87ef10420a0459a8287084a3a6c7e84d318ac647f41878d311b1648ba698c2a706f63a6c10b94831fbd34bea2893b110c70afc375481994f220623fbc563061e1fdc6c792ea903312fc30792fb1a5e218c40c8e4f10ce1fc43b78001289a35346a8932700220a1c7fa81d1039e085c0a58211210e08c423b8d310139393ea1d8f269a5f34bc6d0912a90c7218c006943e90c700346a648199a5a158c40c48518622158441e44bf90a218d425f8e4f10c641bc8724851800a393c25f88510f7a218c72b8efd1ffd41be00093fc9dfb0c4443387f1001e0a0c149906e90c7393c4288863283a395c2348efca1fb18d48fc509b88d250727ffd1f505764a2a727ce4f1a7a393c25f90fd000a1ef425f88510622004c96392229c9f12fc4318dff802618ec31e91f295cb0a3c14087f12521218e53c885190c618d44318851000212fc57281211bfe50348724dff90a2218c69ec63d0c76490a572c0011a4e18d431d909b111e34f2431c851097e218c5728fff02424e94a2c4d279bfe393a572c00510c61ef442884bf0002349c7ff8121061e0324a2c82b108b6119c00593db172e4324572857b0b3a194410b8cb519be1f6415d92c1236e4b3c9114fff90c6395c4288fff097d49160c1812c90c7214443184bf21fb004c8fa4c718f4a1fc46d4486390c621446938121052e0ac400b830f097e03249e68013242e159c0079013207a3f5c82e800b18e23dba693cda110c721449f084be90a3214443180010242349ca068e571dfb18f431a90fc9a4f001443186130d1e12fc31e8d2709a24bbc007863b2532351e31a92449a4f18ec693486390c612fca2f8e57000a184c3478d46946b002c7ba486390c6214425f92a91b1628d477e52a9800a184c347801323f54a6623b904aa193107400b843b0765218e42880050c261a3c25f90c91cae351c2688c1d1752218a864c851000a184c347830f097e4a6471490c91a4d4a667148efca193134496787f118393ff63d292fb28c13bf60099429236936a614280ff025931c677e8b97212e31c2428cda90186) (ReplayFast.packedGroup 6 0x1a9e3538e8107b607fc07491f107ba0f34651853f23de06f48d791fb052229544d18c89142e1a6450a871f05ea286436b871497d70d1c3a14a559d020f6c0ff80e923e20f741e68ca310a647d40018a550b4e19cc20f8ba18ac247ca52ace8107b607fc07491f107ba0f34392885323ea14fc993872b0ac228948f985cf086a0eca353ce8107b607fc07491f107ba0f3465191ef10a647d428591fb037a46bc25786a713fe20fc3f88725259d0f7642991f501d247c41ed850b03fe132c1e184af07ba20da429c0e923e20f6c0ff91ef037a46bc8fd82911d02184400280030ee20f0c25a84e509da107433982af23e626744d1840713351dc61e68ca3098d03a60ff83db0a7e142c1ec932723f63a040de8611000a38b48fa80e90996136426390af0b8a328c1d9859f0b3a03b407882f305560d0c32840e9837a46bc8f791fb03fe0f641ed850b1c5a47d414883bf1026203c3e387f110b6071c3518771259e0f6c25a91ef037a46bc8fd82910e4a268c07482ae8ee31cd410b83db03fe3a043088005098e328c32840e985fe47bc002800301d212d4350c14f18390f6e0ff83d9037a46bc8fd91ef05220f6c8f8877123ea134471583bf1026203c3f8883b10b6214c3504771837a1dc415791af07b647c40ff83d9264e47ec8f782911d02184400284c5099213a427184cb07660efc2b8881322da1fc4a344771837a46bc1ed91f103fe0f6499391fb23de0a447408611000a26843b884cb0a8a0efc409880f0fe220ec42d86a10dde214c8fa84c90b320ecc2e489ab0dca1b048fe4853837a46bc8f782910c22295414086c523f91dc68f781bd235e0a443088005098a267c26891f487b747bc0de91af23f60a44308800507b613148fa8771055e42bc26a899e8ee30f6c429800503fe4c9c3b880f101de15345dc83d68ee30f6c4298609000a184426291f5037a1dc415582e905ea2c9437491150a1e47f23b8c1ff264e3a040028003068a0cec076854d0766172c0a38771052d214e0028611098a47d48f781bd235e47ec148800317422fac4d1885305560d1419d814f139a3076189916c90a747bc30882e905ea214c4dc4beb89562faa5d0d1ef037a46bc8fd82910c22267c5d082ab05d20bd442989b49743001400183450676053c5d0916c97d747bc0de91af23f60a44002800313422c9415583450676247c0a789cb024e45b2592d1ef0c220ba417a89b710a71ba4a35460988860f321edc1ff23de06f48d791fb0522001400183c307b64e0c27c85a509ca2be415791f523e6268c2b183dd22da1fa4592814e87b707fc74093270a8a0ecc0ff83c323de06f48d791fb05221844002800307ba1fa41ed82b528d61bb496785d70b920bfc0a8946922d90f7626581bd235e47ec8f7829125ae214c0e3914d0d450f6e8f781bd1b8646ba0ffc3d503fe4c9c8f781bd235e47ec1488e810c2200141e985cd008647c41ed899f09a213648fa90af098e145c5dc80f087b718247b491ef037a46bc8fd829103fe2664740932707a6173402191f107ba0f6c74180030a7a0ecc2d285a30b422be42cc89111352266c8f989a3067210947e8889b17d601ac046892e8c134c9c740860923e20f540218b3b8b9a0f4a417c6830cd918261ea91ef037a46bc8fd829103fe18244cf83b50a1614f441791f509fe12bc2d185a1106e4394328482fa3de06f48d791fb052207fc304899f167647dc9938003096a268c417802f006607740e293e90f86108442d841d0d4247cc3778425080e18ac7e8899d015e1a0c2e6847a905f47bc0de91af23f60a444cf853d076a18440028003020e3074857850901aa16945f68af918f61e3c8f987c3084a071c4178fd0983b14f499391ef037a46bc8fd82911d0213a41d9851f059a51ac4ca4609a3de06f48d791fb052207fc4cc93271d02184400284cb09a213641db91f5215e266c26284c701de2fb42e2904c83ff2cec8fb9327037a46bc8fd91ef05223a041578ccb05560e541a1834707aa0f4c2e6804323e230740ff811501ce0b1c30484d123ea1484720946b0d0643f402e4609a3de142c4da946b0a42194430491f4983b06f4740932707aa0f4c2e6804323e2142c59d91f719960aac1d091fb26ee18c42a087150a4230748fa4ccb85e20bd431841ff837a46bc1578b3b23ee47ec8f78291000a00cc0ee8cef03fe071415587c5068a0d1c40880ed0996332a59dc3d3264e47ec74091ef037a46bc1ea850b0b9a4d8c8fa8b3b23e20f2c98083c8a6c718548fd91ef0a420b34a3591fd0de2145c38889bc96770a442688b3b095d4c9e99391fb07a64d8c8f981bd235e47bc1488493092e193410b93c90c6e11848fc5363800610c45ea5327893612842fe864d0c920d2c3a15195828e172c0a74c1da3de06f48d7829109a2307469b86a70f8e10848ca523fa47e08fc8f85315847208f491051d589a24752988c239047e48e2985c2a7039d20561ad8814901316ec40452f3808250820acc59102b11c6e3af871a9ceb18f473a48a78eb6229a52dc63d14b51ffe31e87fe82b7120c0ad52ef847240ca975c169028d40a60099028a5d315cc20f4c7f815e00dc44e847701364a942e88c6c975306f43de4a3b975228ec1898c7e9477004c51d91f2a517166c3284c7f8ac631fc09687a10fd620e414281051a5931fe0808c7e9ce3)))) (q (q (ReplayFast.packedGroup 6 0x4aba06ac0e900060ad420e91f301aa070c06b83da8d43421c0e340d7837a46bc8f7828f01aa132c359878f2582035c35082828d67000c15a841d1ace47ca0e1c0e901aa06f48d791ef038642bc14789a30d660ad42658651042e0d0c77881c7072e1f1418d8791139a035c350c1530d4108962508648838703a406a84ef23ea132c00182b5083a295c8f940d581aa000c15a841d23e603a43088005079a131c35a86b923e247d41a381c3084a3f442b089ff09a642bc1128d3503fe12be1b4831a844b000c15a841d23e6184400284c723ea158439691ee83870ad43088005098e12bc8fa40d5856a03a48f780d507b2070c1e691f10dfe0a1c357822513d627c41de87252519089637f82f501d21abc15a81c3079a47c406a854b000610748f98e81037a10947e886510c92089477886230942332438b8ec107661cbe0b985ac8dff184400281c3098e47d415a83cd23e2000c20e91f323de06f48d786ff084a3f442b089a3051e42bc3b0872da2da0ac420446ff8c2200140e184c723ea0ad4257c003083a47cc2b089ea8387000c15a841d23e603a48f781bd235e1ac40e189eb13360a3c1edd0af09de12ba0e1c0e90d621ab426580d50a960f6400182b5083a47cc74081c3215e13ec27e84ef23e247d42128fd11c561944324850b044a188c2508cc91d6e0eca0e1c003056a10748f980e91d0247bc0de91af0c22001414789a3080e267425784c909ce19ca06ac003056a10748f980e91d0247bc0de91af0c2200141ea8541038647d4263818f01aa139c35686b1215e0a3c4d18649080e26742e684970765070e15a8003083a47cc2b091ef07aa142c0de91af056a0f248f88003083a47cc0748697096627ac4ee8837076e109496b89ff1fa21ab43588651142e268c10b828f0386229c0ee892100c200c446d80211ed10ad6308800507b613248fa82b5107d102618989cc860718c4315827926ed0b261b782c8856b1cb430883db01d23a0400182b50dca1c0418191f31dd2107c23383b2860703a430883db056a1b9438186ff0dda1e4c00284c923ea06f48d78561142e1abc32389a312ea07044ad82c504050ad63c9872d0c2200141ed84c923ea108474080030e8a0ad442991f30606158431d88a12562350420443038ac218ec39742b58c220f6c07487010dd20dc459a82b513422c9416342b58be60f6c30880e90e021ba41b891ef056a2cd414087530e8a0c0a59ac0e923de06f48d78611050e0a3c35c84f5215d0c0e3c980030fde1fac40892e3166a1cbc31d830323e52cd6308800507b613248fa8421000612ac2b091f307823be48f848539dd24e8c20f47938e5a0f6c0748e8123de18440028003037a1cd43c982ff0e4a1a84189871f22da28640a885d90bae214c35b86b50dd20d141748cec8f271cb4308800507b613248fa8e8100061e4c4e589cd0956158438e89c923e62754774841f1c624e8a3c9c7350f25295696386e890a71c0477983b2907f44548f791fd059a51ac41f47938c2200141ed84c923ea47bc00182b10f26052419f831b06d60d9437691fd28d6445441fc50f136d1e4e39691ef0c2200141ed84c923ea03a4740836906360e7c19d833d0d761adc26585470c9612741d985d7222a0b1c3768baf23f91e36158877f86360da40a446a1a3de001400186a08e5b16842d480050c220f6c26491f50c1247c439689ff09a6169c50b892101d247bc34b851114764452396c43b23e60f6c3088005099212be2b091f487b710843088005095e16a42d08bed0b4e0f6c21d91f287b7184407486bb050e47bc8fa850b07b60bfc14187ef25f61812292c6d70a490f6e0028003029e45b431d83da895f142c21080e91d0247bc0de91af0c220014001885301aa47d42578287051e42bc10391f11a6e132c35c80f10a822dbc5a5844b0efe34d460e872c8eff112c0b482b08e5b001400189cd0aca15848b691f302a23ba42e890c8895f47bc210885301aa47d428580e9000a000c39691f1040e0f2c85784cb095e20dc41f878d0fe2035c14181530d430bfc350472da3de108442980d523ea142c0de91af0efe20fc43384b30f2607143e192c10e5a0a0a3c9c42110a603548fa850b1aea42bc74081dd0f263da40198031022a127c59d83b28f2707740748e81037a46bc0f691f70c6218bc1e98709093a31e23bfc853084203548fa91ef0a1606f48d78d371aea42bc2678e7f1d061dfc3e387f1038e0714141828104ba077417f832906a20b5c1c987b10f26445451d916d02c634d47e8801b1ed200c4051804e8f2727741de88110e5a183a06ac0e923de06f48d78611000a131c0c784cb09d642bc8f8828f07824fa440981dd0f26035408380331ed207b401191f713321ac431848538a16108407491ef037a46bc42984cb078647c41e08813101e1e4c3f8883b095e47d40c790af1ce24452429c0031d0219cc20f91f3093614fc1d985cf0a1603a48f78611000a131c8fa88530d760a1c2b084b31432285c41f871f1679214e0018e810ce6107c8f9849b0a7e0ecc2e8850b0842001439a85610c7612cc1ed883922da4b8c0a882ff0e611a9e81a83dd801e44521edcd2d266a2cd20ffc005000605a40a440e99d0247bc0de91af000647ec0ff83db0a1603a48f8885323ea0f741e686a7259e1fbc97d84b31742328c21a8673083d) (q (ReplayFast.packedGroup 6 0x9c69b80e301ca072c71a8055178a2e2c5c88d85078e2e341db8dc5001e38926c2c49f0f220e8405e4bc5978a086c6c24e35835a016c7508dfd1a6e036476e802501c6072c1768bd5000e24bc49482c50382183471a8e6b061e3b5269bcea105da35741ca8d369dbb24ac0034ed59266001a75bc2ed1a6f34dc0bd4dfd836606b46fe8c7914893a261db8dc504723a226fec05b036606b451f8ea117aa08345208157147a00c42a6873701c637f4521405b9d420bb41a48eb7149a016c76a85fb02e6046a76ac1b3035a230c0bd80d9000d29360d981ad255a05f452685ab14a21c9499e8a449d4306c40d981ad14523a8475bc34900c23a042fe817c9d4306cc0d681b114522f545498c791532083454a836d1d0709b41234e8180c21e2a73fc20d152939c60bb939701dd1e4603187909c5700b41758c1c87a30c341e84e1f86de0682704c36f02660682441c8830df937f60e581c1178936166bc800f1b0937ce24f864c9b6b0edc59a4bc59c2e2e9e0078db497032e9c5c58b8119da2f126bac36f1ab9359e1b782c684f7129413d4d4185da05e469bc5fb023534b66968ed51bfa136477a4d2d9a5a37cc26a8edc9a5b13442698e088de71bcc176811b1a2315341ea4ced83822c92644c395058d30761a4832304e2307263dc13318f30cfc99e4c1d84e600b25eace1f002639fa5e5c34900b605da551c1b1035a2a8c54b4baf89ce15b25d2c2ed17952e861748ba496970c3c7508cb4959303ac07785a502f92b0e5648ac2967b16642e483b2967740942b39064966b2cd42b2856724e92cd68ce856123352c9641f91690ac2459a41fc5670aca47823f4d1790ace48623f3c7e722ea159c90b47e78aca15848b941c795f2071a3e2c59b082215f20c1d179030644823e1c7bf241e484c26a90b28f7f1efc98e90b68f7f136426992228f270264688809c8f2316a40be478f85ba1ff23c3c0e302f51ace3f388be84f709ec05e456d8d22131a27ac36d04de0c8a259c54b0e210f6e326864905c70d2c15ac5a30e850a0634884eb0989071e29e8b6e81d3124c24b864881ab000c218841a80eb03a477981c723e203a42fa80d500ea166426580030a1612d48fa8d3708422f542bb41c781d2070e1718e0481d33a0406a807501ae0ad406a80750b323a0497e40d78b3214f42e283b280eb03542a98e8103860f6c28585c500ea47d4259883725ae035c1d9859d09e9035e06a855307b6142c03a91f5096620dc96b828101ae06f48d780e9038a07743c340e981aa154c1ed850b00ea47d4259883725ae0a0406b8e81037a46bc250856c80eb03541ed85c503863a0400180e90ad20ecc0e38ca300e9071e0de91af1d020f6c06b91ef01aa03a42ba916d06260a0c3f492d7038a077496081c30b8a15a41d982810c5e4b7434490fc81d33a040e180d507b61714074916d0ad60ecc0de91af01ae1acc0e381c5042e07743c78ca3094219323c7c2810f0f1a2c31746b38f7e47ca2b6c1c7038a085c0ee864d194618ba074d1f30c220f6c06a85c50aa603a48f781210afa18ec189859d1cae1f0c27a428181aa154c07491ef0c2215b48fa82810b3a15a42b584f523e645b43e1863b0626395a140c56d23ea1e1c3e192c101ae47bc14086b328d51e1e74081c301aa0f6c2e283b3037a46bc8fb80d7038a07740f68f6907e600c43b8c49907a51cb635a834705511ace29083da8d431dc41e5456d81ae03542a983db0a1612cc41b92d7095206f48d791f70b8a070c74086a10b3a15b2350c1bd235e47dc06a83db0b8a070c06b8e8109ea15b61d98577038a06f48d781ed1ed20fcc22d83d289eb035c06a81bd235e166c35043db8386035c06a85531d0247bc0de91af0c22001426291f507b63bcc1ea83b30f0e16748438d59038e1f1497d84b3020a44521edc2b501a9070e0748611037a070c35a83db0d720d1c15482e909ea47d42b686e9107d15b627a91f50c2203a40e186b907b606f435a834705520bc417990af0be617ec740853f1d1a0f2c6658f6923e247dc1ef84d313b513d6308800509e90f6e308800507b613d628b84c487b7070c2f985fb01ae03542a98e81037a46bc8fa83db0a16150c29f84b3106e4b5c0e281dd0c623a348fb81ed1ed10f6e8fa80e9000a18441ed82a3038620fc37293e30dd1070e0748611000a150438084c503850f6e6cb86b881af03a48f781bd235e0014143828f215e035c59a84f51b2d035e1ed86b3037a46bc8f7828f215e0a1c06a8e81000a000c06b8787083612541d98bb915f203c206bc6b301aa035c74083db0ada0ecc001843125e6106a06bc3db0d66035c8f881bd235e47bc14790af050e03540748e810c2245b4158831313861cb435d89c90b3a0edc1d9843113891cb62cc84ef0af51ace35981bd235e47bc14790af01aa03a4396859909de15da396d1f30c7606f48d780d723e247bc14790af050e03542a980e90c221aec2ce872d0af91ace8f9863b037a46bc06b91f123de0a3c857828701aa154c30880050b8a1acc26282970e5b4a5c3b088211fa21bfe212840c8d6703540de91af23de0a3c857855301d2132c27792f723e90f6e06a85c5056b171c1eb41c3907e47d206bd1ef037a46bc14790af050e03542a980e91d02184410384fd0d721aec1e6854b08421e1c32084370b8e172433691f321fa) (ReplayFast.packedGroup 6 0x4cf40a0800680b706bc0d881b300aa289c057805b073e04da02dc1af036201540d68d6714f9015602d836f00aa021c09781a50be21af40be4087810e015402d836f17aa06c40d5813905d20d141918c7b02ae09cc05981a102620e1a0d0c1a70be205f20abc08700b60d140d881b317aa31ec1b781ab05d20c8c0d08c1d02ad04e609c8d6700b50e1e06c811704da0686135802c827304e4043805500b62f541d3839f05d634140d081331ce10686016808b010a06c40bbc0d9022f045c0034157945a28ac1068a2e8273016c1b7805506920b1c09bc3a70f0a08ba043cd7500b5015602d836f1aba016c1b781b1036601540578037005a2304003812f034a175444c92a480ab016c1b781ab010e02e402a832302de068202acbd500b6021c704805500c206c470f812f01b2001c9c7811791d6083447640d991e6001a043c05b06de2f540d881ab036638ac0168a2b02ae28b41068c7b145d016e0d880d9035a06cc514808700c22a4c05c80af00b6239c5ea81371532083404f8a94810f06c40d680d9022e1e140d98a2902722a4c13981ab06920c8c1b88aa70c1a2a64473805b010e1cac5504139835a06c406c88e700b62f5409c81371532226473f4139842e045c5ea8785036606b40d880d91452239c02d81ab03960d145ba8a95041a04dc54c4117835a06c406c805b17aa04e409d8a9302ee0cfc1a6834515322a9454b820d152a226408b417780b603640d681b111ce04dc5ea805b01b206b40d8813902762a4c0d98a2911ce06ac54c820d152a2dd417482eb152e2a440e08d0f15361da404393ab275a39cc06186dd02fe339c5d985a5079904ee1a4822e827306cc0d681b101b228a45ea827304da2a4c54a820d1532016c0d681b101b2239c09b40d985da1fec5ea805b0de604ec0b4816b1b8a04f420c81ab05da2dd401380e501c604540b680d9035a18345cc8139126e054424f8bb9014202f209dc3870bce1bcc07181ad0366290c09d8a5101ca292c34f838b019605dc0df857282ef1bcc07181ad0366290c09d8a5101ca292c34f88c300b605ac0b480cb091a04dc0bb8a3f147b09c4117448d8bce0e2c1c381b3035a28f42468a3f038215ce6c2873a891b0bb4520413b8de6038c02d816b02d20bb40d981ad027615cc51f848d0056073c520c22f0ff70e64163448d836606b409d8573147e1bcc0728a4b01c6016c0b5816901b22f542f685eb002a291c24683cb039e2a8c01e88990c8e29047448a48891b08bc13a82710c8e293c51e848d1492186c43c83b70ff60f9a2b9c1b3035a04ec461805b026e05de10b81b30de606b40718a4300b603645ea8a45041a290444c8a3d0396070470b8aa3007a2e9a09dc6f301ca038c02d816b02da05a406c82ed17aa06ac0d68025004e05dc0e5841916ea15cc09d8139173115ce0d582ed004e04545ea8937093e0ecc2b98151153f0d941634573839215cc1038a9e827306b409d804107962ecc54f813896eb0db463b4419804e0094072816d02d217b42f5838f071606b400a8419008200f413d8b7b17162e445ca861b16ea0f9c40e87fb10e221e40fa814b19d12dd61da83b7171a2a7e24f844a82ef09cc6e2822e827b09cc117413997360edc5ce4117842e072c0d683110e4a39ac0e08929170a021e09e8139000d016e0d981ad00b6021c08b817708322a7c0578a3f06923ada54fc087022e05dc6a08419835a03640718edd15460d241398061004a073c1174177822e016c0d881b3035a28a4549806101660d24956817d045e2a842d58785154a18346fe4117810e016c0d881b3035a085c08b83450832239c51480af25aa05da20cc34501c61e1c0bb85a916e9045e043805b036206cc0d68419015e28a404c8aa305da036444c8116883310641768a9f191205f2551c1b3035a230c0034a9f8832021c5ea85a50b522a7c06c8175126e2f2a54fc5fb0e6e106249bc217035a009401381cb078e2ecc5268a9d076e24dc0034a9d9276001a526c935000d1066043805b036606b40d88a2901662f5463c8a99041a2a541b68da308321af61cf82c6883306b40d88a9f036628a40d58791255a05f41918a9d08322a842d285ab05de101c35e8aa31dd9021e02d8bd5036206ac0d981ad000200dc5268b81145202cc0438a95041a2a6419f8ba11ce12e06526821700b600fc01b8bd5035a0bb471280b3016a021c01280270c1a2f145cd8b8102ee05e41a285a503960f1c5ce8bb3076e2e665d8820d17312e060d68bd5149a016c712808705da02cc3068037007e02d40138bc51736009410b80e301ca072c1e382c7072a33ec0be82cd173a2ecc1db8b810d2639525d9cd9b043639b25cecbb7041a2e725cdcb9b041a2eca712c1ad0366016c526803717960cfc1a68a51068a35040d681b317aa29141068a4114860e2c1c380cb01ca22645258a3d0d3e06440e08d8591561fd41504bcb8bd6179c1c58387036606b40bb817d0196038c07285a90b56290c5258a4914a21a7c0c888ab0fea210c15084dd03820edc51e802b148d293602d8037036606b45e58a3f069229325e5c05b006e06c40d680b31b0a0d245e5822f19f605f43c285ab0c1a37145508aa51bfb1c9454c4dc5804a038c0e74d8580b602240d881ad152634de01383d2978b16a40bc844b01ca0f2a02dcbd5035a3a8402d8dfd004a))) (q (ReplayFast.packedGroup 6 0xc445b68293051e396c6d28e7b260a18f43d292b68bbf0e8c1d48419018a0ab41cd831b002e12f41ce81b503723aec76f8ea31bea0c441498b6c88330e8c1cd831b0c0e0ea430085eb09fe106409080c3055a1e1476f8ea31dae37d418884d50bbd1e1636e8ef71d52349c3abc3110de713642efc293196101c603885ed0bbe00040dd81b5075a0e6c3798099013611c412446f3873a1bcc0078dc68de70e7436e93f688331bcc75d407187460e6c18d8017073a17e40da81b70c02203c03881470d7a179c09b87350f0a0f9e1f3839d0832003c6de4419837606dc18884191b8e372c2128c3f0eae299a39ac39d001e35ea038c3a307360c6c1ce83e50e6a22ec40e831100e236244518e4880e30e7400b81bb036e18f4409821700e21f6410a8231126e1fbc71b82bb1b2124de2a9839d037606d43d292451af600fc04c47d9873a005c2a987d890270e7400b8553102522ee1f28ebb1b32228e01d805e8e6b0f941d1839b06360e7439a88a1801e17846e0473587ca0e7439a881d801e17846de4735873a1cd40098e388e6b01141d183ad0e6a3b6c117481394b61f663ed87d90f4a36a239ac311002e154c1ce86510e6a18f439888a118e2228a407c00518e51f460dd81b714d201245a2476b873a0ea40da81b707460eb41cd81b91bd638fc1898155150e2bc407c8b46873b203c3e883a307360e7418d8016873b10141f285f90c0215dc063839d0ed6203a35ec1b5036e010435e8148901f10646d647fb836e06e465b8b55019a2b723e8c5e11c4d1dae0da81b70fa1102e205821b0ed51f4601e81468deb1bd40c94785801e37023bbc0131d150e3e1c78777001638623bbc00d071d1bce36e8ec48d7b15d42f640698072017e0dd81b700d2017c03546a396262a040688b188bcf00f42f3460d886e0f222f6c5eb036a06dc1d1839b0bbe0c6c02081468bd717e451c448d88a208f412842118c7e08421f3c3e5083212341f345df8bf20e8c300839b063615dc00b448d842e179c01e8dbd1b7237046d682bb1ce90f9e1f385df0bd6085c2f68dbd1b9617b46e68dc10c7e36e4306844d1d7a123466f460d87ae142c75e93f88bdb06ec0da8477013517ae0dd81b5075a0e6c1248dd3007a02622efc3e50832177c1f3c03d07cd179e0da81b707460e6c0638c8e8bbf0eb41cd8653049206ec0da809907cd15ce31c8df089e706ec0db800100d5136e01c83e58bf218042be83e4883300440078e1887cf36b40098db880bf08ac02f43e5802e0e761d1839b06350e3e6b080131ab5017e02f8421087a19141c7405f8c02182c1da84050896017c322822b042e10841cd83e70832062c338844d07ca3984733839d1b6d0f9610b83a907460eb41cd83e50402136c99f8d651d660f7c1ec862f1d59136e31f8a5f091b0bfc64980168833180430583b5080a112c02f81bb036a026c210860b0c020ed4202844b0456017c23b83e7837606d41d6839b0492026410b83a9075a10641f2820107cd10667338e77273a36da1f3c5f90c16101423d83ad073609241d483a307ce3ac46b2933f1b7a114411f81e317d10f9e31f83e7273a35bc74b8df7261a36ca1f3cdd31aae36e411d8dc91bed0f9610b83e4871f085c737838f07cb06ec0dc8c90871f35a473783a9075a08047478eb307b20f7c3178ee6871713cc27c83b2870f204c40788110fe2216c30782830e461a8a1c0c5ab02fd0df6138820880b30bdc02c424d8a8e365a0d5c18d023506862a384c4831b150c2a484c4830f09dc0604157835a03dc16c837d0215050618a831122c504e629e85a3076504de01c803b0af904c61cb8395055104be2df875904ce19649af40dd8dd21d4205cc2f301c6046a059c2d504fe0a7a043c0e500b1016e29b80210c3a1ddc055405580b60bb46b3805b00aa0db46ae4055835e01540d6805b036628cc0128ae9257a04bc0988087117206b40d78055002a2f5402d92bd036628cc0128ae915da17b42f5838f07160e042ef83e505da207443881f504764cc49f18b00810f06b40d78055002a016c04392bd036628cc0128ae90bd60e2c9b580b915ea02cc1668b010d7e1b6457e861d0df502e60d781ad121206cc51982ed0112001c06e8af7025e02e4098c6bf059904be484812e8173210c40b87cd26d606bc0d689090bda17ac2f3838f071607dc1f386fb0dba2bf41c880cb15c6031426d8aef05223b0a059c055035e06b4576808700e617b41c085df0cc20b3435f9331117620d422c408780b601545ea85ed071e06bc0d981ad002a02cc0438a33257a009413d8ae915f6186c05c8af5061a368c1398aed15d604c43e688730d0104c61c7838b03ea07dc11c821b1af102e630d81b3035a06bc51985ed0bd602e45808371031a056c6748aed0ca609b412640b98c3617b42f5838f0cb2063433f40b38166326c02d8055035e06cc0d68a33257a24240128ae9017204be30a861d15fa153c63740b9835e01540d6805b036628cc0128ae901724af400a812f035e06b457485ed0bd60e3c1c581f5030e1f42097c09f03aa2bb2059c05b00aa06bc0d981ad252a34dc5198c9d146d021e6ba805b80aa06c40d781ad14fa0dbc02d8c9d035202162ea83d680b706bc0d88055035a29f41b782c7035e06c402a81b3144e06b453e808b15062f5402d8a81041a2a1c04288e5073e) (q (ReplayFast.packedGroup 6 0x18440de86b505ea0aa41298553012a1cbc36f4095868617ec2f881bd012a12ec11740958d6202540de83430c221ad417a82a90196094c32284dd101e17c42fd84ba901f09c41348273035e1a5c2c188a7140a287447089610ebe124445d8a0f101e0f3c4f180310c5e008430d8f10901f26444708a1d000619c44fc809d00f619747d744dd8b52094c2a983430bf617c40de84bb045e0e64429425384a613742d4859b124113760de83430c221ac435a82f50552032c34b80950b06001400183cd0dbe05cc03580ed123a2464324880f09ba245a129c1bd0686184435886b505ea0aa40658697012a160c002800302a603b41298a17140a166c9c189f10dbe01ac324880f13c6137629883b70af21374421882a901f17f42fd80270c46100a36fc1bd0dbd094e4538095868617c42c181bd008a04f4117839904a60e9c134827505561a5c39e86490b52166c42980951426285c46d898b0672124439d88ad19c219f4329865b0ea6286204ac343008a4d440de822f073209a413a83a705561a5c39e86490b52166c21d8853012a00140658003101e14444b08991058a26fc0e988a10636053a45dc5b1095614a4691884e914318440028bed0fcd203e00285f100060484093812506321fee0d28ed48d6306f42d085a30d6201143fd83430dbf192413a822e8d63166440785a50b4616840018af9037a1b7c32884fb0d623bc41a1839705a60bc417982e91142214a451c015021d228634b8583111e228c510875d063626fc4b08a17035e160c0028003037a053c4e988a1164a1f9c195835102ca077c6f448a38d2e17c42c183390e7622ac457936b0f6205940908319114226e450a87390d7e1b0c3a88a189143048409387e7135a075c4a7488f800a000c47f890506721cec45787b102ca0484093831901b11b7e0de82af01ce032c2cc880f0b4a168c2d0800315f200143288343269233bc1cb82d305ea0ba4429886b0dbe23fc482872510db0c6c06c486b942a2884392831b13a11b7e2c1853b0dbe258450b8005000606f418d814f13a62c943f3832b03c6500a36fc5f10b06001400183390dbe500c3d6942b021a0c6c0a781a510d626e407b893e90d706f43928b250fce078c4a748539242249c40ec72506362452409c6690491203e3088005037a39545d782ae8ff7168c3ecc5a10ca102560de80948faf422485e82bb21ad1f465ec82a88f0b184416682c706e21b923bbcf711f460af47c54771817e1dc4046808f170d1dc65c7808b18491dae13380aa8eaf031427680168e6b0f5c77985c705591bce0a4833f063517de3a38315047617da365c5ab069a05ea35ec6a11eb63d941498f288d431a847c7829b1e5d1a86148828f1e6919ce7d08f6105223e2a1fdc49307f60f22305c5cd0792124c0214607898a318c26446018e7a1aea02bc1bd278e07ec06d80570bf30fe401845ed873e0bc456445eb8ac24ae22f3c3112321045e08b80d910da274208bc5e7022e083443689768bcf23b4436898e8bc326cc00345df87e61dc45d14017898a005c350438b802e0e2a09cc017027113d600b84f4838f005c0e34509802e214a27bc01716dd13ce00b8b3c81af005c06b44db802e4bf225dc01718cd106600b9096881b005c44743e7802e2d021f2c01709ed0ece00b86ca8453005c11443ad802e3a321d4c01719450e8e00b8c94873b005c3eb4043802e010a1cdc0170ce50e3e00b8bd68647005c9d142ad802e0eca0ddc017064506e621b83cc836f11ac63241b58c76158443540f58eb20d749f3406980ca3bea00bc1b9002e06ec03440e18ac21032034c0e1071d017e46681d31191005e03486010c16005c22580f509b6017a09bc03f1ba903d63bb839c80e318ec6664069873a003c1ce80130bc236e200bc607075206dc1d18601075a0e6c18d807100d212ec1568509002e04dc0da80f51c7e37ac75a831307c903d60db81b9062203d472d8e0b02aa2d1454380d1165103d618880f50de637721f2c15509b22d120dac1b71dbe3a8c7248df505260c440aa8b28826f005c1f2813709e6367209bc01707ca17841f288a30e69005e03886070c0212ec28483a307520ab403484190bda0e6c18d80170bf206d40db81470d7a179c09b83e71afe36946ce87571b2912ee03484190bda0e8c1cd831b002e17e40da81b70c0212ec0a386bd0bce04dc5a7828707ce367c6bd8d950c760c4414187eb25364c946c844bb80d201c41d1839b06360f9425d84f31b4a36546c4863d0622005c3ec8215046224dc3f792cf256e3632279c1bb036e34aa25dc4bb00d112f610d8d4889770f941ce83a307360c6c40e839d0622004c71c80f5873a005c2a981b9102612ec3d2812b025a03d40268ad4897718f4307406988320e8c1cd831b073a3aec74f863d097601a445083e480d3005c2a981b703721af40348ebf1b3203b421284cb255512ee75d80711d9e10641d186070752180415685091bde13643fd84bb0d7a01a475f84251b3112ee03886070c0214241d183a9055a37bc75d8ecf09b21fec74f839b0636390c45d83150fa1106603883a307360c6c00b83a909e6106406280c7097a12ec15685df0bd63b3c74f8d991c8637bc26c83150fa233ca2f5c39d036a06e43b583110bd62db47058ddd0522204c6a58dde8ed71dac6ca45eb802e154c1ce81b50372) (ReplayFast.packedGroup 6 0x2584485811312ae034c34f882a8227025400d894b12c20ccc48585fd0be2160c0018af90b4216644a9895b02261cec45787b106d20a3c904920107ca139c8ff9203084a158c0b243698b06025400d894b12c20ccc089873b115e1ec42cc895b12161a1c3fd84b90fb242c2089c5990b420014001829b0f7e0a44089916f0e5e0da200dc095003612bc14d89a91222290406580950723267c34c80cf134e0e444774a41812a26a42d085991346194451f8a398b3225b60028003067a1e32257c01b000a000c4b68a390b421664520828f22de053c0a48651067a12ba520c0950b0626a448889a306721cec45787b102ca011410d89670dbe0cf451fc725132d28e606580950c22001435d917b24120a3c4cf8a3917da110c3e14a39812a184435d83cd0b5a15ac3e1496d80360254090896d051e0c3c158899692db032c04a86110006482435d86b709ce2be42cc92032402158c49089a3019a0e4447f4881813e262a00dc09500361efc41587fb241213ec858482b8c22001435d80f121791fee18787bf0006132c57c85a10ca2085c3ec90bd216a139c31f90b7196a158c98747d98b32000c57c87bf0bfa17c427d838b09d2484c911921b0ac6248450b9013114d1efe04a80050fb2194410b83bf216203c485885fd0be2000c57c9201071613a48ff92030cae20e494d8a5a877f085c1df401b812a0014001801b02260da43ec86df067a1efc2cc814f22de0c4414889968f7f1a5c04a800501e20f342d6908f216242cc2b582910f7e267a3ecc697012a184400285a117da110c07887c321620a444cf4369812a0da410d896712f21a7c3ec897086d302540028fb30ca216840784113812a17ec2f88005000612ec0378649042e08b413a83bf22de42c43b080eb0b3205240a783690376044c3f6ca79222d0efe188863d0fda084a00dc5fb0be2000c3fd84bb00de085c116801b17a6192200dc0950c220014001801b217a423c35d8af90b3242d40a7863f253d006e04a85fd0be2001400180eb01e213ec1c584cb15f21664909917b243605240a7863f06d20bfc10981bb0fb6044c4088f7500360efa3fdc0950c220014001882b217a423c35d85a10b321fea415c095000a000c07884fb0b4216648bd87fb8ca21cbe0a7833d0dbd1ac66a682828d0f2584288890a8a4b18fc96842d78026441204ac09512da166c3fd861110561ac439786b505ea17c40028003145e053c44080450a4a1d6c19b8a39147e29043928921008e236c5218313062a055409190c1127e03b46dd8377011a022c3a982d70d0e19c2521c96d0b361ac42928a410e4a27fc3fd89211102000c0028a2f029e02543088bed0e5e1a5c0de88bb08861444269918104364592520c7fb12da166c04a8a2f1102149451c8a3f000600140a7861117da17c44e68915148210ec0de8b25043628da520c9cd000a000c0928ed506ee069251fca190e4a275251cc5250ff625b42cd8a2f0e3e1c744e645258ff625b42cd8a2f1056274c50b85250e562892292c82b0d6228144b6859b142e000c00287fb145e053c3088bed13a6249c09388bb0956283c39786b50bf617c42924881800600143fd896d0b3628bc0a7861117da20ac358872f0d6a17ec2f88881124e28144e98a17024e22ec255872b141e149451248818ff625b42cd8a2f0d6228e444089c90e4a27fa51cc7fb12da166c5178a33922a28ae39289209103025419b896d0b36184441586b10e5e1ad417a85f10b0606f45158a3305520e5444087250e3e24fc50c835502461d440b286d70db21ea450489b9280a16f40818194910306f4308882b0d621cbc35a82f5145628cc1548395012a0cdc3fd896d0b3628bc2f88583139a24cc38e85b7024a27540b287510f521afc36b86d91102272c4d684ab020614a42894a338e5e1a5c5194a37a30615848c24a2b8e5e1a5c5158a338196229a515c003000a1fec4b6859b145e053c308882b0d621cbc35a82f50be206f41548395034902564b6859b0ff620ac04a8a2b12f128be0028003145d28ae0028003145625ac517c33b0f1928ae3928974943b0c541888fc48ff720ac04a87fa8e5f20ac04a872f0ff716a4328472f8d6218243fd872f037a1ac4157800501da0bcc155833b064a0e841ca882b012a17ec2f88611000625b45f6859b142e053c4ba89ff139a12ec3ad85f105ae236c0238a1d1456048c0d2893e94573f1c2688fc885af06bc06585fd0be2160c0608025058e06944ad89b9127e09741a882d70246289e1c987b102c528767f283111fdd25b604a882b0ca11fee397882b012a4a2c490472f837a1ac4157800501da0bcc155833b072a20ac04a85fd0bf617c430880030aa6131c2d6814f175a43242218b25166a1fec486891d122a1cbc4b647fb8c221ac40028553098e06f417982ab067620ac2fe85fb000617c48648b25012a0abc5d68395121224dc4b587fb12db210c268918504363f2249bc12710a6134445d4909940a1c944e448bb8bce4612450c9d313a21a644e44853824e462418891968ff700140018125024e1fea421d1a50ac246a2415c6b1000a06f41a385ab0e7a0abc5df82aa901f24741db89188e5f04a40d2890889bb00ac9bb434392e201344f44253808e01244b6409584a61cf404a425386861ac400281bd055e4d241d382f3177a08ba04ac3430d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a745028af90b4216644f8806b142e01247db8fe918b613a42ad8fea85bf00a40898191003609e419880950b0600140de80eb120a0b7c066836926ee080c00a86150c4a288429d87ab0222500c3419419043622544bc86fd077e1cbc3df4369805206440898905019a0b7c002809501d6006c308839f05d60be44df8a210d6e14ec1b490d7217a0aec15e943928361be21b4c53b019a0b7c1988583037a0a4434e90b1140a168432882170dbe052c02290d528061a0c00a82048323006c13c8029022602543088005037a064430a8203072e0e7c17c82f70d6e03ac1b484890d361a7c501859910d512260de88a70a22435c022821b02420c3c117831912d50da62c1829b019a034c47d85a10b32194444780450dbd064600d82790052044c04a8611000a06f40c8820305f20bdc35b80eb06170c2c147829b24d90c2e874829121a506463ad801b04f200a41988113012a160c30886250c4e1adc18589e10912064445588ad115e50ac41687b106d227bc2d08a030c8a034c4bb821b02cd0da63d88331035e17f42c1848710ae0da421581650af21574501859914290da6022804911be061c00a802512060b7c72341918322280c2d0859906d1122601481130bfa14ac2988a0d1406035c2d08369942a1c940f089d086170cc42c1800310d21a6c18588af0a6e14ec29987b111ea276c17b85a126ee275c012806b11a2012414c828f1fdd00a600d80950b0624440148489124e0da430a86250c4e249448b853706150da600d802909121a042cc8921124e0da413c81bd04060e5c40e4681924e09e404a89110bf6160c30881bd0d7624743668191124a22ac170853328560c2c30a8203040a0bdc00a88e501a20442244c01b00520da400280030b3a169c321806f121a086c0af814f143a24521b4c279012a24442c181bd073e080c30a86250c4e249448b853706161d04493430b85c221a434d88828053006c2fd85f1037a00a449386490c96166c25d8271124208bc19e8725122900a600d85a30b4e0f3448e8095000a03c42ce89210006107430884c7122206f43a0873d0c9a057c3e18271029e08bc59a806b101e245c014800d0d79006e04a8611000a000c00d859d0b46169c263841d01e20f340898911123a242c48c892103820b74486834b02be053c48a87e7064e077c0f2830b0c86248c3af836919c21e6439e8d2c86d31224340411386d216740898095000a168c078859d0006053c2d185a7079a000c2ce841d0c220014263873d09720c842af89c9139a210c84a84d12131157e19089cd0ace159486e44b9851e0a6c069925f232e159c4ff43698b46169c1e68095000a000c2ce841d0c22131c4cf89a306d2053c4cb8b350e7a24da1b4c59d02270d040af401b8036044c11bc5990b4207864b6865082bf0014001878c8037044c2cc801b02be069e4b0894f0e4a256a0afc5a10ca207840ef8599012a160c1b4815f135224444cb83390abe0c1c25c415f86d216842cc81df03c2057c0f28003000a053c57c85f10e6e274c48a89cd138a0ccc11b8291034e424c8c784e90ac246420d3c915000a000c0928ed5034e1e2c0ea897e8f17271448a80030d0e022c03588cf009219243418fec846f06bc3ad85fd0b060014001873b114e144445880450092049466a88cf1daa08dc3c5808b12fd1cde2cc8583064e0c4425cc003000a053c18584b91456157e3ad81af26fe4cb418a81628973249c50b81af024e12e47228de886d316842cc81df03c2057c0018005029e2be404a83691352249c4e98a17051e0a6c093918f10a61584273919086d316642d080950b060da40d783390abe19ee4cb87251345157e3ad81e503c2077c14d873b114a22b4458883119c2335411b830b139a27144bf8687031609a432980730cf6273c40989c70b660e4623f840708ad0da62cc8a3282bf0d3c1ca86df008a057c1b48a330eb602542c181af06724dfc420932d0e76059414d8315132d0da60018005029e02542c189a9124e274c50b8331051e06bc0938e451bd205920afc003000a053c04a83691352249c4e98a170662049c0af83111c890da643e8a328227006c04a8583000a03c408983690722281448e8957133e077c0f081e503820a4486989710abe24244ff859b0c921a0c397c14b21a91a861a7887c8abf06bc19c875b067a12bc09081630f620e4c1a7831a895f4cf418c89b506ce074c4c3439186d2044c04a800501e218441c88609219a134486884c70ad60ac419089d30d3e265a1c8c3690226025430886bb003617ec2c18291135224444a583390d32269c0eb89950abe3b9436c89a10d7e26ac29485bb0522004c6ac821b0a2a059c3d9884a86d3044c04a800501e20a6c4d483911221044e00d809502260da44a5890b01a6255a1b4c095000a03c40ef81e103ca0da425789a901a62812257c1af012a17ec2c1875b06721cec45688b119c233541a782370d4212bc14782b9133e2654067873711dd12be30886bb24da12bc12486871b051a864bd80d3130d1a1e1348248895f194c341867b134a034c500436983ca078c0f081df012a001407886110d762444493891d03820ccc14786a10eb606444868ecd24da22c49478cd524ae0d3c11b84d3121e499c134824917da1a0c3244113812a0014078801b012a184435d80132111006e04a801b1296) (ReplayFast.packedGroup 6 0x8b60018175009204ec2cd806f012a0014078822d037a006c30886bb088a0efc08f8a050d36280c48e81af06661d6c02281910bf6160c19e86490d9a255c16e84af0242059418d87b1069e0d9c1c98233130d08b608f801b037a3bac8d841758322047c00d8611000a131c2b582b10282274c34f89c8828306f40a04049812a001409d80f10532184435d811f003617ec0de81750b364e0c1df8a05123a27a41a1875b06661a6c0d780490dbe192450188d7072a0e7c19e86cd08a61c644e48957002a185434182dd0d0e261c1a98257101505d60c88095000a04ec07886110d76047c00d81bd0b5a10840ba822d0876110c1dc90a90ac2429a1dcc11f003606f414991d323a2473c31f83b8845b006c0de842a82eb285c34f89fe8277184404a86bb023e006c0de85a9079a04ec8e791df052605d4852413b8c2200142cf84c70b520f3404a86bb003606f409d822d077e27a44ff842507ca122614c8fce87cb000c2cf85a9083a006c0de817116490a6608f801b037a3ec41498fcc845b16a40bac22d02ea0a6209dc0030b3e16a420e8611012a1aec08f801b037a47448f282930c9219448538275045a04ea0c8c611012a1aec08f801b000a06f48e091cd0526428411680f102ea16a414c411f87ca047c0c843e5803602543088005000606f42d3859d0b4616ac1e6841d1346131c4cf80f1077e1cfc11bcb2502be053a08fc01b012a18440028003037a08dc35d899f023e16a42cf83cd083a268c26383bf02da2c9208fc237023e025400280f1133e184435d801b037a0ac41f284c70b5a10ae22183be87cb006c0de93830ad60efa08fc095000a08dc078899f0c221aec00d81bd132e047c9c183bf0ad605021dfd0ad23ba47a426c90a8823f025408f4237812a166408f85a5046d0a560028003037a053c592422d812a00145a941e18cca331a0efc01120a906262b383151399006e04a85fd0be20014001801b0322078457c85a10b4616942cc83bf019613ec1c584e901d60f941489233246248d42b086510c9209d414a829100ea248450b89eb0d36109450a8fe103120bec116895b2682077c35043e58196491c920924d0ac227ac2128488877f07842cc85a50b4616840018af90996006c0c885fd0be219441df828f0522340c86283e509ce430c863842b0dbe01142b084899242229c50b442b800a000c19e822d029e3ed484884250c7629821dfc1e1003606440018af909964304919829b2476139c52b923483c3006c0c881e10672340c1c1d23b0536430219cc0950c2218020f0c095000a0ce20c8c095000a07840c8833981e205cc0ba85a90b560a6636f8650832302540f08611053218040c84299812a07844cf8611000a0a6426380170ad60ac44cb82df09b2424418990c085bf48c41899180853302540f0899f0c1209868ea923d09aa430a0f0c0950b42168c2d2859903c2047a0c8c611000a06449268bed0532131c2d28260853348ec04a856b05624624189899684c3025448880050006168c2cc8651134625b44cb814f10a5064604a800303222be42cc92470ac2268a0c8c095133e1824089cd012481006e04a85830c22001400181bd0036054c2d285a90b3e16ac35d83cd098e1074324865104ea085c09d804502e601840b88113133e268c0c882610532134c870856321390a6693b8563233d0986933927d235218fc5a54191803616a404a858302a616942cf85ab0c221aec3288217037a192413a813b008a05cc03081710226266c465848b079a0014263899f0f8626a42fd8699134e1b344a581df03c607940568783105215e4216899909a2136431190e28227000c20e8611000a131c1e6811305360a4486890cd219e424c2b184d113fd044e001841d0c22001426381910432044c933828f21cd044e2b1811284334274147919683234384147925e8227285c4ff89eb11b60ccc39d848b115a20b4215842d0c7e134c86b909d196a0c3c3ed80298f4a04aa00dc0290226006c2d085990ca225b404a81910052044c00d8599023f268c51f89a8803700a40898095032226a400d85fb0c2206f435d8609133e047c1388299045e08641ca839f04060984324899b0d9a189c34189a71332092434c83b712f6484c11d927a84c30254308800517da166c21d8260853302544cf86110d7626a42fd85f1008a12ec32482990d9a0b7a08fc0950322267c308802902261aec4d4801b0bf6192c4b3811f0d9a086c16fc8ef134e033c34c88a6843306f413882de823f02540c8801b000a03c41c189990bf60bdc08f80251196123c00a899f0c2200a408986bb13520ce42c1864b12ce1b3410d8219134e02b434c8eb90f050da60de82df867a08ba130c9a3000a000c4cb814f126e2cd20c8c0290226006c04a85fb0be218440028003037a0644324864b0b42166c25d843b04e208bc35d833d04c2053c25c429985ee000c037806b04e200949bb4261812a17ec2f88611000a000c0de86490c9616845f6859b097610ec138822f01e20cf40a783210abe274c4e489cd0d3e210a0c8c0290226006c04a8611000606f413c819105be0bdc26e93770406278c01286150c4a238451086b7091e14dc130828f0536034c50285a113e201ac0248fee84c30b8447083310b060da437e888d265a0a6413089f10c8a25e21b4c75d11c20cc42c180030522)) (q (ReplayFast.packedGroup 6 0xc6c12481510ca605ec0ab867b02ea23fc39280d882eb0ccc0ba8833041e1cec45688af105a1ec4a1b8919123611fc216420f8bc6164c22c89e682eb0ccc420932d0e7650dc2c9891882af26fc4d48905142e250c4e989270b160d6c07b832b0246033475340518e1a0be417a82ef05f60144356815702e9061600d81bd008a08bc0bf88eb009a23920acc08f271d055e00d8033005a128c1568015000a0e7c1d38397077218cc0ac8501019603ac0a9820f129225f447689910eb60ccc2ce83d70baa11d4186892d030a0d6c12e81568b3b000c2e685d1014202f4150ce8100c61942107c15307720014001820f0b9a17142e8841f01420c6c05e8e8102a20a7c15081d3034d0a8603a87e712ea08344e6429f837a0a7a107c153077206f41eb85c70ba611d418684671d02018c3b1831b041e0a7e4a681f319da26e2107c1a703a61f9c50c88ff012628220bac01b006600b425182ad002a2654477894b02b225ec0ba83d71342174c04989aa82eb26a42e285cf13461c744d54159837a0e7c1d3938f015e2b5c1178cf90ca102ce00d82ad07721402028c70d00360bec17c8033005a128c15680150e061a5c00282f505de0b4c1cf839707ca03bc2d283cd00a202bc9c7815901660a7c0ba899512f6252c48881d300c201d48ff8967041e08349624175805a005415088f102ea2532150c2a10af2034486d82bd219915e647481d311d90a860de91b321660a3c8ff40b3808a1a5c00280030b220c6c15080d30662059c44887ad11e203643fa80b2854323bc6568996853f00b434b829f132a25ec4a5891103a6018403a8967041a0c6c4cb429f805a0054150894d11d2252448581b10a6a03441ac80610222251c3cb9419065e09549ae8393053e379c15e8e0e854306f40ba88f111ca23b40e9806111d6070484f84d3236d05d60de81b10a6a0344088879728324d740ba832f030a07cc0e990b10512427a0bac2a10382061412b817503e725a40308912830b2594030890e82eb074c1ac91a082b3011400280ef005a00540de89b5133e255c47d89e9130e06c412b81d306b2056448e806112e207041978e6303e5056619880cd0b2a059c6f3932d0309014638582fb05f200cc01684a30e1a0bbc17a85a5000a03bc00d82ad07ca184435d80150d2e06f4169839f074e0e5c3b4822f02fe37ec23a857907ae025404585c5063205642ce8051133e25c44ab817513fd16764868911121624840bac1c102e9014600a85910c020144477876d0a6a033c3d540518c0200cc1ec802d014600540028003053217942ce85ad00a225a476e88eb01ee420a2f2c59111d2253c494895b0a6a04a43d545ad853206f40e090792152428c51d908c82b30f340ac8b35137225d44d189eb139a27fc490825d0382013414c85e48b4b00cc01684a3074e16943b483ef00362b5c22545a58c221aec01680150d2e0b4c1cf8397008a019403180af271e190418d85a512ae23a44a5894712160cbc44845a58b5a16744878913121a244449188e5122a096c0e082990b4916762c8860111221672300c32b066a0cc461445ad930e26d44cf8971140223ec48e89c904b603340e085a58ebe06c414e459d91de23ac14c81c1158105664ab88e902b2242a2bcc3d70ba215e467880a08af31a9436984b28abf1a7417086f88abb06f407182a88ab7156c2e6801306860f522adc01306860f4a27dc00500060ac41b386f289cf1124002800307ae17142e885cf09ce092c336826f013e091c1b3815109f6062488044fb800a000c0a884fb089206248cc44fb857626e44e0872b1359139e1eb85cf089219d427d905f20ee0f4c11d84e689f70f5c2e78675089208e44c2845124e20f4c273c343059a138e15d897c8977101c97b44b98ef24cc2245c611000a122a257c611000a138c262448b8a8a14fc262448980360f541e985cd08a71184156444980ea004c89a444589360f4a215c44707990f963088005098a171426343b98c22001428e83d70b8e13221a1d1350c7e0d0c89281bd2226006c0018011001a40647a6841907e60fe41eb82ad22b2174404d885d015e4b5c6848fbe868744941fb800d1e990cf60de8015003e00744cc894b0c52081219cc1bd0c4e081216ec1bd002a078c102894a8533034c06888e4852b2884502869d135108de30881bd055e0bcc3964233800a000c4e681251da9064624d849d0c5504ee4ae895f0c2e254208fc27126ed02560028003033a02840a3836700930d0418d401b809216842d1801b0276194200dc0490b32006c0de80950322047c0c485670812470208fc005009216645d784e900062be408f801b037a4744853829323c908b64ea866112fd064600280490b3202545d784e9000616940a7811f003606f48b1916b0526423209dc0490b4a28e204ac00300922be42d28599003600140de814f052a27340a091c106264582024c01b012a18440028003037a01242d3859d0b560f3420e84c701e20ce41df89ff027625c41a58175800a000c0de8236827701242d381bd00360f3404a80050b5603c4308859d098e0ce41df89e9123a000c10b804d00de1222024c1bd012a184435d801b009239748de404982ea04ec0c88049089216b20c8c1bd003605d404a8005027603c430886bb009211141df8a05045a27242a981910e460c448e98b112145) (q (ReplayFast.packedGroup 6 0x126424a844f918a055e00f895080a30be417d806d11d202cc02380510e061c3400d82ef089e0ab423e849902ae125429c8950889f23a44a685d50b9a083c4ac86c71e99055e03682f9118a0bd44a582fb11d2011c0de82d3073e0e9c24b849312ba099c326822f0c920114356942701a2255a036c0b3008e0144381870b0e1a0bd417782fb05a60e9c0ab844f08fa126424a849700da19142ce84408bb7191430481bd119a26bc4dd82630a72186c7b081c1051e25a4a138045045d167630481bd0b0a26bc4dd861b0f3a0a3c7b04585857e0aec7bb444f80360ab42ea85cd089e23c447388fd020610b2227c01b055a17342ea820f085a110400e88cd08ea02fa220c1bd08823d1a216c1bd085a1ddc220cf3b03ca3cf2216c1bd04be0b74881838d83da447a16ec1e30881055e00d81bd132a23bc0ab82ad0baa173456189a10d8e449488982dd1e99055e24c8495092e19144cc8157134902ce02380510e061c3417c82ef05f60e5c059838d00360ab41918907138217544a283a7072e11cc23a8249017e264c47181d300ee007478c438d872e0bbc17c870d0e161c0c0288047016617d424c8495092e01b432284890eaa279450f89c102af186c3bb406d808e124c24c847d05f601b447b40b38036258c19185d308c21d52023c70305f20e5c02385af016625542df875112c502ce02385af0e060bd41cb80b3133a16fc3a889aa81670e5c17d82ef05ea0be4385870300a2011c0ab870d003616bc156839f071a10b42df80b2885b182400289b304fe10b44e380eb063204fc09989f30b6e24e2059c70b00a20bbc17c8703008e1c3400d85af055a0e5c16982fb02ae0e3430485dd0bb6000c0de839f074e16cc1e984a309361674059841b04c6032ca138111008a1e6c1178775015601cc227807b271e17947ae438d837a008c00e825f0b0a16fc2d9859d094616944f289dd04fe0e344e1459d919a238c46d827f071a233a2c2c9d909462352220c1e9057a47b212fcc9f03c607b490241578b5e23e42df8751120d011e02887030e161c3400281bd05f20bd417782fb073e0e9c0ab825f11e223bc47488c111f2121403688f7008e23ac1178067088e11040758403085a0f0e01088f4808f0bec12f815711f22304242806d11ee0bd4028870b0e1a184402386bb268a0f4a023c2f905f6097c47482f511de07040ab88f91182121403688f705de23c402887030e161c34002839f0d5a03bc47d8047078610b634086088787008447a849b0b39061684f81e92155011e00d81bd02fe239414c80471f6101b617d88c105f223a417a88ef05de23c4028870b0d2e006c0028003037a0b4c1cf83a7072e10841e186ad01de23ec0c2842d11d601b40e0817f05323ec2216c005000606f432189010636036413f8351064e182438d81ed193d0f0e4608263036606f4169839f074e24143ad83330b260f0c475822f008a1cec45688b10eea3354054835900e64e3c47643c38842421a12fc15700a21c2c3868697037a0be417a82fb05a60e7c1d383d30c96252c4aa88c5090a1a841178947065e097c1e1895300961614356842c8b0b252c00d800501de255c0bf853501a216344858d8118b50f0e00d849b055a100c1e183d712ae0ea42e885cf0a6a256c49489630b0a206a350c2f90c9625540ab88c5090a0f4c028870b0e1a1a8437989528d43011417c88c505ea252c177894d03620144385870d0d2e000c169839f072e1084036842d0d5a190c4ab831b12ba14d42c6894f0ebe099c391442d8842192421689608c97192c1e9815700a21c2c386869700060bd417782d3073e0e9c1cb801d119a232c46a86a1008a1bcc469806d08fe1cb435688e10c9210b6199859309421cec20188ad076a20b4216472d919606c430886bb11ae190c29a858d06362374467875f04ca1c8e1a88e148de7126c66e46a1919606f411788c70382327c13f831b119d192e1e9815700a21c0c385870d000a0bd417d80b301de13bc27e84030bea4cbc77944bb9372268c13f89cc844b07947ae40b380a21c0c385870d05f20bd417782d3073e0e5c05986ad044a25344a589570d0203447974225837a182411286810de626d40688f3303ca3ca2112c60900362654465899d0d42267c24282631eee3cac29a82bf019e043c488879b02fe1dd49c940b38c221aec25d84eb0166126c11244bb8996006c00185010786106c325894d129625544a986811ef23e247c3863f09751a060de86f3057a1a047b346f3837a3d5c1478f2a8c97000c00d85010786106c304801b000a000c1eb8e0501ae0ab42e8831b02a2192c31989ad01ee24ca304c1bd0c111b7e00f88c48d4306f44ca894b0eee0af40f28f668d030a3c15e8f368cf7079479546098c123d6a325c627062618040f28f548c8b007401188d08c673d0c79f81891e71055e028870b0e1a001417a82fb02ae03bc27e906f07a5189e18880748c133dac0f28f8a8c0306f47ac83111eb517964a481c112c9055e028870b0e1a0e9c0ab849f0b3a03022d6c2bb057a422a2d2c94d004626ba2ceccdd07a5055e0ab83d2861b253407e8958841f083c4db80f71279083e07c80fd126105d606880cd1239055e028870b0e1a1a5c00d800500060bd417782fb073e0e9c1cb84a3055a030405f8403008a01cc1eb83b5079a17142e886ad0142) (ReplayFast.packedGroup 6 0x1400181bd05f20bbc17d839f072e1c2c388825f03ce1afc36f872f004616944ef827f0d1a1c6c4e186750ca6279418c808b06ba4ccc090872d14991cbe039800500060e7c1d3839711e2240413f868d0e36036432989070e460c641ae933311ce0484396c8bd0f763a72391c611000a000c2e8819d0b96022c20f84c911fe15e43f3470b874e069c00a80bf0e16188c1e9471b80060e9c1cb85d70142199c124470b8e060f5a19ec015034e02cc023801b05ea0bbc17d83a711de0cf401188cb133202fc2a582ad03ce1854385862313491c2e2d7899d11de26541d383970cee09942418703134203f4385897b0ce2074c32e91208e1701cc124808b0ca624bc33f835b280e0662381c003074e0e5c2e785d10cda092405041e78a96417438841a781660bd417d81a703ce23bc19e80231196128c4cc41a787a60bec17a82f9084e069c47782ef132a180c23e80b3008e0e9c1cb84a30942232c4d282630d120924339866d0c2a1c4436b89a101fa1102344c8cb133a000c4bd809d03a601ec78c4673874e0e5c9c7824900e6194c3ee4427805a128c01941e783ce19cc76c84a305f60bbc17c80b3084e001400181bd073e0e5c12f827f0636233c00e80d88ce7079c17d82ef05f202cc21381bd073e0e5c344825f04fe19ca344c6890c5d19ce33980230636270a339c005000621b20f3c2fb05de0be40598427008e06f41d383970492079c757825f04fe180433986df0e0623b447a865d0042240425288c08e07008c3228981094a19744ef46df91f2008c4ec467380ea06f4300863904be000c251809d0ce61a2e476801d119119ce11e902b25a6410a300d22703da46ea213c8f10b4a007425188cc83cf15e40e98023003a260425188c8834f17d40598047037a0bbc1d38397061a069c124859d084e1c143aa868b03a6079a213c1bd061a19cc304844103ca0aec7ac823b12f9069e17781bd008e0c34059839f072e069c33986090882079415d831b0c0226b20d3c5f5072e1c143a881a683cf02cc02382ef074e0e5c0f384271326069c124468b85de079c4e0430d861a3daa213c9c1058706f4304830d057611020f3c047037a1af406580b305de0bec16983a7072e0b0c3398609061a07940f38d5f1eca3d6414684270b3a1a1433644278ca6092411d88ed12fa0aec07a942b02150c367ba82911ead0b0e3ac8047037a02cc17782fb05a60e9c1cb8615034e09242ce82c3130a26cc47c835904ae074c0d88f6b1eea0a3467142c38cc21964345898c834f1a2433640b3808e006c0de82f905ea0bbc17d83a7072e252c16181a70e161c440598955061a17d42138ed9075a09243aa894912c619842cecf630e063e32186c2f9016625540d380470e161c4416182fb11d206c417a894b05de253400d8003037a0b4c1d382ad0b5e1674311895d0ebe120c36f8959061a14bc028810f0d8e1e54a158963280a213c2e485d7083e256c494871b0ab20d6c0ca46df92ba2554474894d037a173c2e889630cda24a432c80f7227a448415e80508b3b16bc474894d037a00cc4a886bd0b3a14e406585cf0ba204444b189290d421e541ae80f71dfe5014039819881671c2c0d382f505f2252c02382ef05f61b7c059470b85860bd417c894b008e0bbc17d85410a9600cc2ce46df8c06125424b862f0e21069e16182f505f2252c17d88e9008e06f417782d3073e0e9c38381a70166126424a8497092611f401688c512a2257432686bd0a72099c11780cb008a509a0d3c70705f2011c00d82fb073e0e5c36f870b0066128c15687230b921d0c18d81a68e471c1c00d86df05f60be4385803309460ab417786110a461bb238dd14f22120a4489c470b8dbe1c1c16182f505f2252c023801b05de0bec2ce870b0e1b148c156470b89460f4a381c2911f491b7e17c870705860bd44a5804700360bbc17d83a7072e00b42ce86d70dbe1a842e882ad0de712841e946a1918a00b44aa88e9129a000c494809b01ee1a0603c8f128b3b23a40de830d0aaf3cec7a082911e950b0e17c82fb11d206c417a894b05de253402382d3073e0e9c1cb85570b3a1a0435f86a109461284462895d04ce1d7c36f86d7061a0c6c4a7827f06a20c9c16146df92ba23144aa8003037a258c33686590492252404e807b16a240ca350c8e90b3a0f4a340c2f905f623a42ab85dd008e1c441f8862f12a2129436f44278c2a25542fa847d11d206c44a681bd072e256418685b90a5e014436389630eaa194c344867112ba39049c7875f0946126c03988c512a6099c73c886f10f220c4214885708ae109c05445578bba0bd417c894b05f60bbc02380b307ae177402386810e220be417d82ef05ea252c059895500360ab42d788e9129a0e9c1cb85d10b9e1714494896312b603dc1ad855712a2188c4ae866d0cb2456c89e82bd2241155e3ac892912aa00540d8800307b214e400f84810c5e23143c480730142066412487b9280a194c41a88030aae115a340c2fb05de0be402382f512961774059801b055a192e29183d68167006c156861106464a6405945dd8a822afa059c8e9129a006c0de82ad064617542e68963041e2564036c6c700a34504889829122b9011e00d82f905de0bec1cf83970e1a1c0c02380b300da253447480510b3a0ab42ea85cd041e2564363913522820c4418d894e8b3b)))) (q (q (ReplayFast.packedGroup 6 0x744668159883202fa049c0eb0be6011c17780210ba618442e686ed0e2200142e384c905f61754059801b05f20bd40d3802d00660ffc0ac862309fe19bc04988f1137227044db897d137626d4107865b0956454a049c6110dda06f404981d303ce25ec4c98989041e01b20d3c1bd034e0b741868ac31e79069e0de88f1132a083c2ab40eb8042006c17c82ef05f603ac47881f30b4a069a0f9c54b092a0ab20d3c2f505de03ac4ca82fb11e200840598047003600140de82f905a60e7c1d380330d7a0934156847d0932125c31785da81d70084059804700360be417a82fb01d60ab423e8499092a125c213862f02160b0c46589a5034e186c4cc41a784c63dc433981d312f5042e32283c3118103ae05980470c2200140de82f905ea0bbc17d87070a82152c2a3870f049a00cc1e584c5085a017c12f829f0212019615f937280bf161430440218166006c0d3802100be03ac032860902160ab438385850881042e02f80470be60c62032c0eb00be00840d380b3008e006c30881bd05f20bd417782fb073e0e9c01680330a9612cc15686bf0b5e019433b868d0ca61d2c33a86ed271e022c28f8073015e08bc0fa810b11f227ec4b789390eb20cbc12e881482170b4c08581f7036203dc0f941f7920e23ac473875906ba4ccc197825d035a4d62085c07300360ab42d781bd05a6042c475872f0382441a085c1b1021607ce4a2892b0eb20d740f9410b80360d6c0cc87b70f7650ac45e810b2666032c0688503140d07d6477899d135624bc1ae933301ee507a032c39f074e0e5c0fb867f049202f403288ef133a26944bd865d03a6448407b80fd125e17444d0406583ee09240de81f5067a01940e98075047a40dc148904280cb006c2f280650e86192219ec1bd067a01d48d8902b0c7209fc394433d8c22001400181bd03a60cf44c686591326173c2e485d70636107c4c584c902a22c920fac1f52376475c15d910e83eb056c0f29283052249aa0adc15b245503ae02f8021034e02cc023801b037a0be417a82ef05f60e9c1cb88f1132a26cc0d880eb061a00b4019854b09660ab40fa89bb03ee09244be865d245646ec0adc291240d03ae17d82ef11e206c44d982f5132a017c01081a70166011c00d81bd05f20b4c1cf83a7072e03ac01680330a9612cc15681f5137607dc124897d02b6079433f865d25de472a33fc3a7072e07dc124861100061c0c05085d70dd907de3a5866c83eb1afc4d981bd05a60e7c1d3868d0ca61d2c33a89c1271e022c3ac80af126208bc1b1896903e74ccc197825d26b103ae02f80210166004c220405f8042069c0598047000a06f417c82f505de0bec16983a70c2a1c1402f81f50cfe188c01980c105ba23c44ca89af0d7a14e406580eb0222054c3cd81f30f9e070412e81f68cff07d438787050042011c33f868905bb0b747268f4c8d130e9c0d3805f05f60bbc17a80470166008438787050cfe02fc060801b055a1854169839f11e226544d989bb02b6022c385467f87f239020adc1bd132a26ec4be826502b621e443d87b110e207dc0e08969045e019402281f313620cc4066859502cd07d630a80210166011c0de82f905ea0bbc17d82d3074e0e5c344899513660c3401986231376099424181f50f9a21cc33f815b0ca609244be46898e0a008417c82fb179e1672340c98513ea196c4fd4177800a000c0bb40938036001427f80ef0f8623ec5038987012627f22cec5791ed5017e3828021008e06f417c82f505de0bec016805f1ed60c344ca85798b0a3cf202fc1a700361c3c156800300be026c242c5d107ad0b762c282c11f21017e05982ef271e017c17780b3271e0cf417d82f903ce00b40d3801b0e1e0ab430a8021008e06f417a82d3073e0e9c24282dd0c4615e44ca897d00f63c9478b82911e3915e613181bd0d12074c35e8981019614e408894270f3601143e7822f0bca07da16ec33d0ce20b744c681d313750cf64d981d313090b760de82dd132a25f432e859c85bb06f434481d30b3a19644c985cf0bae083c340892c83cf15e44784021834e02cc023801b05f20bbc17d82dd055a079c19e88f111f2230401088f50632188c480871b271e15e4345471b80060e9c1cb809d013609242eb866c8d174e3c338868b0cba01ec820433d834e006c16e82ad03ce02cc02382ef05f6007432288cd11aa0c6431188dd07ae173c2e887030cda238c461938f0cb203dc34581d322410c66325871085bb15041eb429f837a097c47888fb05ba1f0a0f3c3a7034e005405f833d0166001400181bd05f20bbc17d82d3073e0e5c0f3829f11e223e424187230142239c12481ad0ca621b4132827f06a20c9c12f861526550a7e1d381a7002a02fc0f386770e0602cc13280c1067a011c00d8611000a000c0de82f905de0b4c1cf839703621c2c2eb819d0b96022c18c841f09921d0c36f829f0e3627cc504898b14321974404471b8fce078c592429f808a27044be89bf053e0d84066887c8e1719dc38180b304ca1d7c2f985af00e60114023801b0c22001400182f905de0b4c1cf83a7072e028412486530cda17243a587430636107c264871102a2185436f870b136626dc49889b9053e120c297889a8e1706c43af80050006205449c8ed509060d4499546df864e0ccc4e941e78be60e9c0d38015017e01cc19e80b3008e) (q (ReplayFast.packedGroup 6 0xc66147829b227d09761a386ae809b013412e801d0036177438b83230dae0f5a12ec04d06322afc308825d06321bb4162801b055a3b04346431984ba006c2a0870c85f70334067899e84c7041c22786a084c309e4101425d803a31ac25883d4844316b483f421f9e6619ec794420b890e163425941eb8a9e0bec38b41cb83c607947c041c982ce18047b9416783c607947cf4165801a3d7a089c26102264932026c6a50c261a3c34986d30da21b54026839f157e1c6207ad0d121ae1344866404d84161a3432986430c8215fc10f86bf0e8607242c185fb0b4616ac366871901e6072c1cb82d301ea0134110816515022adc55d8ab9157a0cf40f541658362059462b8b1b185e313462a8c3b0eb20d74198833d0a6a16d49989395100a22dc45c88bf08fe2964996942b19aa04943cf825708b105962978167186a2c4c613825d067a05920b3c0f302ce2c6458e86a303d712ac0f541678a5e0cc419e81eb04c630e40b38c5284c7098c2558c3c84c714bc07e878309021e5409088b3063a097462c8127188508865ed8be517ba2f8c5818aa917c20c64294816784ba05962868782809b190432181c90e86160c2d185ab01ea0b4c1cb81cb01e617c435f816502ce2fe45828bf717e22fd46058aab0eb20cd402685bb0a5203f41c2416782ce2c3c5868b0b14fe12ac06881eba152439c14890d082cf0cbc329804d03d6034c0b387a90f5a22cca158221155a2acc55a825d86ba1d22110c535021a098c44e81a883d706bc60b8bff182a306455885b506ba03f42978759019a178c9ca41658c82190c0e487430b06168c2d580f505a6072c079865304ba07ac3ac8165065e07041c981af009a08843f187df0f624dfc0b3835d01a60334567439383820cbc12e8653079a0efc59c8a8b103a2d8a0b2c6bf02ca2cc45978b2d150a2c9c2da852909560d7407e93310e5a144a0b2c75905a60e5c35f81af066a01341c9816502ce048418e88290b62335406788bf197a16d499845b19596049c56243938eb20b4c1cb87b10726012441441eb81e607ac6628cc119862ccc5668caf0a5212ac2d88335009a033c07e8e01070b178c62d41eb84ba07040f58b7316d22dac54784ab01a242a20f5c32f009a08843f187b102ce034c0668ade81eb072c07980f51a3e304c5ae8cbb1896348468d81c10e2503d616981cb0ca607ac07a8469082d07ae0798c2b162e31146248bdf0632311c61b81af066212ac40490a903d6438a07ac0f3070a1c4407a8b2b16ae2a2459b832f103903d60d78335105632e46558cb7158e03d429480cf28561e0a415c335035e1d640e0882b19b2345c68e835d01a620fc513482b835e202466d8cd70e27034c25590a88e23303c5f98bfd16120cbc0d78808870b03cc1c2825d181e2fcc5fe8c11181a2c2455780fd01a614a425584810ace4372105c3a1074e082a352c7110e261a943094711873e184c35287110bf61d0a414c35706ba32a240ec1b110111abe17a86af0555206e29f8541234d10be21782ac902b004478d48138b8e172c050480f89d615b2405c45b1c09200e233845b09b51fee28e84e589ca0ab232ac6551b4d1fd61898567081f103c3eec8230f4636a23ecc4950946026a3eac45f08350fee1ea83d307f61dda2f5c63b0bd51f3e0ee81ce88a711cc229473b89321cea3e6c51705591efe2e2857c8f6718f45b0479b9e3e3c4c78e8a3b1e291e662b2856724851e3631b8ca0877700fc1dd4413878e104c1e9478b8a421e26264864f898a0f5c77985c70b32136a216c0a90c9e10b23c1c2d901fa0432092c12502c51de62e3849305591dde2e680428ee329ac947831f1d2614f42d085cd07f60ab23b5c3ed263d1d562a390228e830e541d082468e47376c70183ed0b9a1c8a39fc693098e13142b4851905591cf671883ca8e77023c5a6473784d64e3410046218de21882397c2f704111cb642488b88e470f241e5849307151c6e5e680ee8e2b052464c814e8e1f19c4314866c8e170e841d382aa8e0f10946be47058a424542381c1c7098d1af62a180ec8d6702d404d45e987ae3bcc19145e38bd2178c752468b86ee37b21aac2cf06aa16f407c8795280a0652240c0cf0b2230840b1424d89020932170c69d05c11a2604685888cff4cc435982408ce70d6c2e081988c8b0fbc1e940658b5a019483d462986ea1d422f2ca1d1f85176e27283cc8b0b1924777864c8b0314fc156455f868206ea2abc5c90aed14ce73c87d503ed13fe34884ef282512ce29883b726c912c63118d1485c30b8437e4459802a1dc2216c355032d109e013933887871ab438a433d86322adc0678c2c8633034c0668ab8821f03dc16c810e861b14cc2af42ef85f6153c99b42c389360ab2034c49f00d10a7e2a782fb0e29098e131829f1566040c556429f81ee03e4600426397062a4407e8b7c849b16e422c41f789221daa0fac6290b021c5c34786ba82b31a4c28f84c881d70e841a3834b03a20802059d03d262a47d2049d2c11076227c14184b10d3e1cc2036cc651df20e3c30640478e660854010c745046219d200ec2f505de0bec02380b3004203ac2fa85f30baa174c2e6809303ea1844376801d041e239c08188fc803b06f40ac81f7003a23bc483806d11f907de0de88e311b201b44654159802a006c1d3815883eb005400d83a711e2) (ReplayFast.packedGroup 6 0xaec3f149118d3e0a52486c5cd0b9e19b2485c0b50fbd122647c848892132674330897a920b086c0a548f98a360b32472c5c303310cbe4b88987127626d447d8a03140e0cbc12a835b0d861d7440348e3925e26544cf88ef01ee0cd2470c08f049523760de826b04020e5c12448d7a39608e48dd48d5802644c2468c5cd1121186e30d9062918f06f4815902f111a138c80346a18d020a44350488d837a223481946a18d4241d23c3c3450f0d230e29f84a3055922c64bd899d010624ba457c2bd057e4482456c9311366020c4be411f837a081408f801d0c55186e11d90488277186c09d48ab80260e32452c1bd10360812446d02d047640aa350d0510476410a340c6810d411e5e1f982ac824f026c23c81268a53000c04d824b037a059c3cb86a30a523c5c0f28f18839322340e4489b8926224628d82ac911b00c4316800301321e5c446894912ba19744aa488f8086112a446c61b0a511d263a4893911aa01dc4c2452fa0ea418c716906c8967000c04c81bd0e6a12cc297903289671d24259893901ee26ca43dc933119e01dc4bf47978e9221244c2452f8a5e3c8a0b3c1bd02cd14a63518f20839318bc01881bd0a52186c0e491ea8a5318bc0018099125223144a4813b0a510b8643d864882c31e5ca0c932d112a0584488892505c2247243fc2ad0a8621fa441c0f509aa1364928487f817a02ec13b83ac90fb06f485081131a06267a43dc1bd069604f2438c4a51be50c0e665830290df184400281bd01da1ad4157486d84363d82435c1bd00ea3d5c10d8f088c3b0aec15e8d448b6726f430e89ae83d306f40f443918a7616cc1c842fb84b6099c464426984d219320bac17505f62442434c0e5023121961b9824882170e3408580131e11214e23183d2909f06f49bb820504f218aa37bc6f705ce34fa425c9b312fa19844e04273836606c44604269800609cc134809c8487000c12192d8909308fc11e807485f705d417d88ee85331ae414c44e7a45a139c9404157821623140ab88e8877f01d43e189c912e208344c3430b8c5a06f41df89571406261c5008619061646e48e4823920610efe0de83bf02261f0c1858b3f03ca08e44a440d391de23ec47280d312090a6630886e90532212448188ef11f623c434e81750fad212642489bd132a26d434e80d121d521260de80fd224a088402882fb12210a6650689b713fa268434e82990fad211e5068619141505d614c817511f5210e37282cc83d33c2471e8f0682cf07240b391bb03d247aa420c49b0c9920fe04b824a8b63080c138864c8b5716c42d58a0c8b6316c450886c3136d186e41f8a1b0c36278241fc6190c3a277a112c1bd1f2e08947b64167837a3d8c0b38f72906718644134117800a000c08b482d921a259c06688ea84a7094c423482b837a09dc0128200905302742c4481d808a0aca404c04b056520160de85848fc7187491447df89323a0c33843918722161c6f047b188ca000c04e84a50ce102de2328003048602dc04e47a9837a0aec8ec81e524dd1e7e4be810312591ace00181bd04d6080435982468f07402c804823b20291d263a4892d00f6230a3a4c08300f2232239ac1bd2242443c0f18f4884c7098c4744625803a06f431282608e5b129425080308e3346fc0f692288e27253408189288e2344d4892823920311c3624f83c88dc3000c04c849901411b562c5858712311b4e0588584822b1ae408a82368da3156c835434386864542136c0030492092c136809a8d8306f4572444180360fdc2f4438d88820e3436041818302083c473438d83c60e32366c92d01f223b2360c1bd0882440c0f4910c8d5f072c7ac81e923911a9631884a10c591a8e0de86a303d207b481546a3837a40c40f1903e8d031a8c34090368d4708e411e92068d4301d498890468d0308ec82d467b80ea0af489a46438c2206f41a282a927d60aaa300d0ef057a44022f1c9d50d8227422eec9d1041a263a2d8c6c10d8a27022d5ca230d8e26f22d1d34d206d08ce17882328b2f129433645958ab645422c9c1030576272c18780748b070f542a685828b2345f400991008b1f0b344d6458d86760aa22c1c01b0e6907ae0f58a6b05dd15fe22e845f049514d62c8858d123114be0f1904087571a041d586610cba287a119c1bd1781049e23282ac824708cc0938123127d14363af875d14350cf6286903c843f3c6479081e51e2d061610f833d030914a603b907283030604285820f020623c228ac8490a2909d613a868c8a271d64105c5c3041514462cd85c50559143680d903714764022259c87f146228a40418a2c8903116c15644598ad613a4261444f83e60f521fdc03f0819061e0c383fb2231061e0c3911487f70fbc6034187837a0fec88d863f030e4474590944521dd061e36e8d93030d0fee1fd88652241037e01d81bd01be001a1fdd1170c720fec36e911d1b42031c87743fb8c7206f46d08187a71243ba034c069030e128c1e443ed82d24dc21c9c3ed07f50e1604d8c6d0139014e96692a700a60f040a98ed0867b078c0f690b8866b0cd4844914709a6455219ac335210a13648a24337a222441c1499078866b1354268908086670ccc628832f197d0cce19b833318590cc62f985fb0dc1034e34f80d30a210c7618e83310b1e16445ad4331863a2d542cb8d18863b16342c9859516cd))) (q (ReplayFast.packedGroup 6 0x14fc24d82ad0b9e286438f8a170d9609744908237019e23fa1c1c01b09e2388450b871f1432173c0e182ac843319143088005037a1d5c00b84df09d60abc19088370992203410c8a3f1346267439584071356266c2e7843f085d0c860de82af0562006c2be85cb0b8a04645228141125e268447780f921e60c54893414182820e0c18a8a33064105060de8141238129160de82af000a000c4cb8ed51396036407c907f0632441a521c5610ace4642520c80d037a0abc10c8a3f134615842b388ba84332034158829b2476062410c4a3f856227344cb856714670a6c8cb480f8562184400281bd231e48cc18a89cd12de1d5c40790cf055e497c14d899694570a5c4f3c3b90af920de15881bd22c647040c491d0901b0ac4849818921811ffe04992dc8fab4cd467f47699bb6380c285844d00e10f463b483d08e7f1b946d886ec8d931a4c39f856f098d17f61b587528bf7154c72b45db894218322d3c45f13cd0fee1fd823f047a47ca1fdd03b0476412a1e2c3c507f502ce32980b3047e2c1a2d0c4a501390e3e279838f0ce915a620d841d08ba1c3a1f5d31520d90f1626f83eb07890fee405856908ce0fea2cdc59b0b42130a2ccc2ad0a82151c9bd44c189d61a4426044e5811a00ba217c53d09c9105e20b851d0a2e10bc22d83cf0ff60f1220bce050a3a145c21784168ad3202c20bc70f082d144634893d50b4e38ca1f4c1bd04090bd617a8dd0878f0fa41e384931c0912b6291889088d32f0c0784435870a03049ba8399268510be21a842e887710ec218851109ed10560dc84371016035c20b83cf0c19104e01f87d487f7176c15643f587ea18fc7e843f587f60fd47eb8fd31fba1b247dd43fb87f63f4a201c421091d0fee7ee87f70fe23f2c70e8fba87eb3f747e9863b0fee1dbc1fa81dd0c420f641e584cb09da19541498fb287eb073410b8cb31fa108a65f38bef0d0630141148584877b3bcc1fa83d4814f28cc053856907f60ef4007901d1476411a1dec4690ad212a42018adb17a20f4c1ec80030a16029c87885651d3212b441b9133254e0ef421084170b8a1ef49974403814e15a4254846907f628cc201880b082a2b6c5e880d708260fbc7278ec68807029c89483fb1455029e2b4846907f62034053841f00822b6c28584151236100a20ac469086e105a053c553101a15a423483fb14662b6c2858415014e2b6a20ac6450ffe100e87a800f2041029e5198569095217142bd85fd0bf611a41e98415014e100a20ac569095217142bd859908d22f4420a83cc901b2034519c0410819203640683fb146628e681490049467003c518c01121dd246e2b287fe901b15a4234880d082e154c56d850b0fff18f418a8e99183620e43a2929b0cea08c43ff480d887611a440683d30a7e2b6a406c42108d20f4c56d83d909360ab448d8231077a203494d87fe945b3a4c4d349378c3e217a2b4c56907f64f42387c56f126d15a623483d315b614fc290851d110a105c2b4870f0559221621d885588620ab2387c4a10e1d0b7e16f83150622463230fc88510aa187a515c00f209128a67bf91f49443483c0089060814f11a45f7882f0d062884053862887eb0fd415640a788d220bc2068adb0006029a510c90d15b51eb670d9312806b14ec9b5942b006a07bc08841638a76058c3d587ad03de34a250fc00d1f0928762b0920e90d315244344a158a8614422afc3670abd28362a08a05893e1442500c949000d009617b8025266d27c62e08196887b00f40504137887a04da49aca6d126927ae01c92ea93d34d9c01e80391f51167e228823d26410476378811c8aaf17640a381510b3e155a4f3c46f055927961f58b148d3f00347ac40a381461e4a34cc69913ca313c34f8c5c93cb1a7434d8c508d3330cc61886991859278e007939893bf269490048258c7620924edc923206d276681b80091ed5275e0068f8e9367004c7a049a7934e004ca2349a7934e40240068f12934f00440079434934b004ca054991a8aa410a4bcd203002644ea4b8ca75206d22a6454903c810b320404281a292df15942b3925892db002c7b44967802644a24b2c01321e925860099142928b004c89b493988422982079c0ef01e6030c672461b9272186c81c4939a47e08e411e9210926f15a41564935852224d2279c54509e5179650e85e506263f82026c4a10c46013249ac1ed038919fe1b0867e825f06cc097487d8a0a21f2350c6a11119220e34b88828f530b043d44601a76e180239ec3eb0e79123e31d93c081d70e7c075405b891e016a499c63b1a25244664681d08b17132c48841258b160492472c36311c91166061845886630cc43bc468f8d1e4fd21e1c547078506de01f81b68f8b171c3e247798b361de2495c6e90b9e1b9a47bcbab0ede15ca386c0010142026c47b870d26e924662a082ac91ef00043ec937891eb0a3c81948e7805e1b0447086690c55082e48c88e711ea23ec9b78907041623da493c2d905ce26f202fc2cd11ce017c478492580be24d2491c00f222d247633884a50e91246e2e685cf0ce9235e42481bd11ad23ae4b388eb01a225c248cc1ad0362239a48bc0630c99244648882950d32269a2cbc01d1ba111962328597024d1af629e86bc90fb06f4157887d21811f8e263932e8eb71d6c3ae8a2080bf06f41c6805f01ee097c48188f5057e) (q (ReplayFast.packedGroup 6 0x27140c8849d093e126c10181c889770fec83341418036150c15681258de619c203cc5cf000a000c76a89c704964e3c333862906ea194c4e786d71d061acc4e886a500f2233a073c1310a66150c15889cd138e001400180851daa170400d861113aa05041b1824b0e824e3c25d8653135a0f0c45b932d0752046c26380cb031e039c0728743132e245436f812487870ac44e680170c220014998871d0d7e0af436189d30fce27441e184c68a670014042861109920ea203cc94f00f21a8c30c85328d930ac411c90270312419a2b4c01b0b9615f227ac01706221d5a25dc24b0e824e3c27a866c82830ac44e3897f0cea08b4041902720ce0624827413182820ac400d8005000615a409880d90976279c4e644bb800a000c15886451daa271c25d897f01061b2480e856720951b2615889c7000a000c3228ed5097625fc04185530d9226b407b87030f23062480846c9800a1b2225dc553000a000c15886451daa027c4d680f704de12ec381c017000a329c30044bb856206244d2911a84df44ac2b390f0826315a400b80050262154c123826f013e0e0c03a82bb0e5627041dc8ca70c5109be00b8311048e001430885530992191400b807505760c4c395901d115a1b8c33a89931092461a123c0170626005c18890f0826315a432281410e062d941eb876513e624fc03c88db0262020c4c54131849604c46018e8282634e3c3a08017056206f413784f5048e12ec098818f05551d9600d87be8e0715a40a0801b13ce1c0a3abc0170626461a366c6cd1311027e162809e8e0715a4322800511fe24fc07b89b90d93329c16646458c2200145af8c81099115a60a0808507530cf414b82b10752273427885670aca4f2a278c2b1052e273419e84f1002643e2278c561095f004c87b44118f3228da1d4c01706260e0c19e8297002e22ec8789183203a158415d89f3127e26e404182c511010e0e1888016867b0a5c00b82b10fce01d418889cc8283000c0a094088643083c15d818115a10696573833c8283000c20f841b0ade2214066c48b07a5005e1908017046206941d48681019a19d42e48382819b005c1d48681034a0c8406682b1003618440028003037a171c3e2857b0ad213140c684af09c2068c1578a4502822684477892f01f2445c893823920190ea656b80cc85bf000c40941a5802e08c419080cd0036001400181bd0b8a15ec25a83a908220b7c050809d0d16127c5028675142a06941ca83970f221af415484f085bf033419083a90822005c00d85c50af60b7c25a82310c2200140de86810ce219d424e8a150d921d441ca83970c8a0aac32086b48c8b005c19080050c890ea6190801b0b8a15ec00b80cd07521f32322c0ef25f205d432246cb91d608c410681770c9f272406889968c8b430485882391ff513c60ba90c1216208ec86a43a98006106c209845d0d010b7e2e2801b0006150415682df0ad2104c34042df803617142a082ad0462000c2088a0d093a02743388680802f005c19083a905bd005e158801706420b7c00d85c50af625fc32280cc8343068415642df8562005c4bf8321019a006c308800507ae171c2bf857b16fe0ab200bc01707ae005c19085c7000a184400d864f0af5005e19080cd0036184400285c50af612d400b82df09e21f141cd83cb0c8b15fc3e645e58c5618c433488dd11c200ba278c3a9064110fe320862a885f1b0c8a043a98006033420d83a907a50f2e4c18987076e26021c1c321003615ec19080050c22193a190c0cd05620c84001841f0036184456b8adb08ce0f54340824b03e6262c4bf8de50e561d3c4c94321819a000c77482b100362b5c20684ad06410d2e2b289cc81d7184400280030e061322066c2b10c220014066828101d6181c3088005098e14f400d8ca70832114c190ce070d02092c10cc99313161cac4bf40eb819a0a04075801b148608641cd834b10a61184190434b81d6290c0668281003608641cd89dd056227341a5844d0586010c15682df0a7a27fc1db876484330ac40668281139a0d2c07583cb106e006c0de8ef3077a0f54156821907ee0794102895a8697033414080eb0c2200142e684c9148611d423983218d02092c4c542818036171c2be40eb80360a041dc857d0695033616180cd052e03ac140c2970562463c190896f139903ae00d83cb14860f4c1eb853f0a1603ac15684ad0ab60b3496e89b910760b04302913a81d706f41f983f1040a03ac304895a819b0334161828107050f2e158916f031201d21c1c0050c22131c2658a8d07a50d2e158800524020c846539139059a498416089ac8643463c18a9232858718f431d92328503006c4f34219a46e0c548c940cd819a0ac400d918d249e48c45158188819b006c3088005037a191406691d1101e0a5c2be85c50eae17cc1408320819b191410c8297106e03341eb40eb837a081412f895a819b290c4f982b1139a03341c183cb13460b0c00d8743069603ac21743cb8562273400d8beb0587285c38f8a190b9e0b0c702838a8587006c1e583cd0a7e0b0a1c1c2b1139a006c27e8207079a14fc24d82ad0b9e286438f8a170c8e25d422386410bca2434509821b0cb248e2066ca4300362904406838313460334490817b07420e7c1a49377085f25d40e0895a819b033463e88fe87070ac44e6801b037a0e0c1e583cd13fe) (ReplayFast.packedGroup 6 0x354001889b083a0f244e2857b096a186c1db89c882f30e0c0bc40eb80f2035423380ea82fb08e4898417ba23200448074179848e004c03a4141800a000c0c480d881f3083c0c088fc81d7001405981a301aa01e4158801b0c22000c56d845b07aa092c26d81f3098a373c3a782cd0b56069407580d912fe083c38840eb849602cc12384f510921b3206ac07901aa092c23080d5049601e43349355271e0a04059801b02820cf407c8d3b07361734156817d013e1504473862b109e1cec0ab813b01d60b743cd92e11ea903e60a0833d00f203549aa80b3002e0ac430880f90baa027c19086ed048e1aa42ca40f982820cf403c80d526aa02cc00b801b02fa068c1ea82cd03e60c842d5834281ab03540a080f90679050603c801b0c22001409887cd0c0d03e60a080d500f20a0405980170562006c0bd82bb043203e41cd85cd055a11ec28b848902f103e61588079016603540a0817b002e0aec10c82810c2200143038383082223fc4dc8a09059a03e40be85d5127d0866002800301b226b4166817d0b9a17540c4c9cb01f23b520bec01b0c2212b422786e482f701e414082b1048e25fc4e6826f047240442b390048283035403c82810562006c3088005064638c4263833d0282091c4bf89cd09e2104411c87908283184403c8281000a006c06a83231c62131c19e85d308f6199439e801705620aec0a086e3135a05e64dc8383082105063088005098e02cc03c85d31b76005c158801b037a0f5419083bd03e611041028785073e0b4c17480ef0d7205ec185876d02ea23bc4cb89a106aa24ba06ac0790036180c22980d481d700bc15880050006091c31980d91386007c46740d581aa17d403c8281000a05e4653874e81ab03ac03c849709320a0400b82b1000a19bc0bc8ca7059a03540a08601062226b206ac079092e19bc002828102f2329c16680eb0932005c15880750312091c0be82bb01aa26e20c4c66f12fe21ec4ea89cf0cb6413a0bec313002d05e6075807909320a0400b82b102f2104420483a882f30cf4075807909320a041588141077225fc11d86c8828301e4140801705620c3c0c489cc81d717d40d140b380f202cc2ea81a2816702cc03c817902fa03ac80e845b00ea0ac400d8003028210ec28482ad08da461c11f821882fb05e40598079002e006c308824b26aa15fc334846d055a150c2a6854f0c561b9404f8601137a16ac4dd89af0c2e46aa075c179016601e41f580eb002205f2075c2b1003625fc43d8239109212648bc814108da03ac4e682ad22ea150c2a4834887d702cc03c80170562006c80d831112fe08ec813846d08ba050415680eb139a150c2a490250693272c25589c882f302cc03c82b106920fac4bf843908e6406c11d8179204d11ce21c834905620fac4bf807910f608e424c833d0262160a21cc2b100f20a041f589cd069202cc80e841110f604c424c858287d702cc0be83831df90ee600b8311075301e4140901d082224fc4c5807711b50d2603c8179049505f6313801682f311cc230858281ab005c3088005037a0c44395872522c2104451284c71c4203544d54129808a1612059c079002e0ac400d8611000a0ea418780b302520a042c189cd0932125424989c3079227140bc8123122a05f443d874102f603942638db5139105f615883a9002e0c3c09480790502273405985830932125c4e7849509260f244e281790312194c00280031daa16dc09189150b0e233c133875f036611f400d8611101225ac1a4817b02fa039402284c71392503c59a84cd16750626125897f10f6159c25d412980f2006c0598611000a04a40c68480825302cc00b83a9061e0ac400d86110af60ee44e682ad0a8615242a789cb139227442558179024624543c381290d721a749e94179834602ce00b83a9061e01e4158801b000617cc2e685c70baa04c44e589cd024624540c4846d083a092c4bf80b3095627240728501087205e2059c0b307d506261588017061e01e42e389cd02620cf40c4856527fd0ea600b807905620ea424e82810f3210222c1c01b0a6710ec156449d80ea12740098246893b01e41d483b902820ac400d89cd08760ab4236824b12fe1594059924a8877150c68841418b8e05021dcc01b000617d42bd8ee8875301e400d8611000a063409882ad0752116c2be43a980f2006c3088005031a04c415682b100063ba4263864502460ee41d481291c4203a2094c997125e04a44d143b9802e0ac40de8313238a159c4e643a98c220014263801705620a3c18989cd122a159c07290c4826318440028ca481ab0a3c148909109de462203cc07901aa0ee41eb85d1075101e603c8017062610ec00d80790262005c3088005093a063432282ad0622035403c8131203a460c22884f507a60fcc48e938f2671127606a833d1dfa005c18880788877006c06a857d00f2005c4f9843b0622104221dc01b01aa15f44f98079002e184400284c709920014001872b0e4a27ec4fc86e31c42178413f899c81ab000c20f841b0262035450a83d681cf0014001897312d2040c76e4079826201e4001841b01ce0f5a0a0c01b0c2200142bd818d0559039e0018543087501e609880790eca160a03cc00500060ac40428ed5138e04c400d81bd139a14cc2a180e70b9e0ab403c897f010605043a787530dae0e5c1cc84bb080e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc372874d01f601e4158800302460b1c05082eb0cce253c13289ce81f70ac407d89d50d160ac404580fb13aa00943a682c7000a000c1588ed5011603ec4ea86d913a21d7437189cb0d7e0094329807900e6005c16982ed05d20bac06c8141132e253c07f835f12fe19ac33389c7139e120c41940ff8b7a06b40cc87b7280a50ac3fe828b059d03ee04586bf004a194c03c80170562184400280030e8a1d64059897f048a03544e886e50d563b540d685c306c64cc445c88b326d60b1c16982ed05d21ff406c8997051a1ce206ac02500f20ac4059897f048a0352059c745004a08c433a802508ee01e2045c02500f2005c158801b0c2200140de80b30bb22754045897f192e1ec433a8361055a11c404685270502233c4e681b304b203ec4d686ab0592272c30382d3003a0ba459289d10bc605644cb40fb856202cc2ec89d5004a022c33a807908e20a044e685b512fe023446782590366006c64b87b1055a149c1b0866f0eb2194c00b81bd01f60af415b81d32662253c45c88bf0c4a09e49b58cd513a21bec37c8615051a080c178899681f70ac405985d913aa0094045867500f211c414089cd0b6a25fc04688cf04b21ec464b865300e6006c002867f067a1b0c2cc89d0811702cc03c80970116000c1c280b3004a01e42e8889c81670ac400d80b313aa03ec31485f30b9e17a207dc2b10166275400280031daa009403c8017003625fc05080990dc211c423c866506460a046b88751139e149c4e689ad072e0e6412d85b7019a4edc07b85930a8623ca066c2b1135a25fc1af80250ca601e40398017000a000c0de81990f6e1ee4a1587e504820adc0e9894f1056080445180d881670ac4059858f000a000c1588ed506c6170c3a280250ca601e4039801700360afc36386c311ca272c4e887bb0a82007445e817d024e119404782ad0b8a107c1e140b3800a000c1588ed506c6170c012865300f201cc99888bd0f76239416680ff1359009601283d7004a006c30880cd0166379437685d3089d02ce15880cd135a02cc01289cb00f2060c4ea86c701f611bc0988595067903ee1588025139603344d6818313aa1b1c2dd8759025201e4039801b03e6270c29581890b4e0ab414080fb08fa126424b8493139a25fc46789cf138a041c0d982670b0e503a0c4c2b1135a02cc0128017003618440028547098a18048ab857b0695060e2e9874e82530ac409489d081f700941588611000a0a04303833d01f627320acc75d05220a24a394129856200944e580cd135a1b1405980170cf64494944915a819b009409180250c22033416680d51bc903361588025139600140018ed50b7a02cc03c8073069e0e541cb839906e20db40cc897f280a1eec45e82cd13aa1d644e585bd035a006c30881bd0d7e3794998865b139e3b8c312868f129e0aac3a18257132e1b7c3c740b38562009403c80170036184405982bb135a0b340918141019a37942a7841882470b34308868b06de1b9406ac01d058d033600180a106da09b2059c0b315ae01e2059c2b1004a272c03c801b0c220014001833d0c0e13242be856905be3b54136810306da26b2012c079002e0ac400d8611000a000c059897f019a17d42f985cd0b8a17442e789c709ee3b54136809b13aa0e5c1cc836d135a035432c89cf0d1a048c07b82bb11e60cf4012842703560564318818f0b2d048e15880cd0b9e275403c8073000a000c2e88ed511ca1ee441a85cd138e035432c89cf0b8a27342d7871d13a619044e2847f080e115206ac2b1016625fc06685cd0ba209b41b689ad072e173c4ea800500063b541b185c5139a17cc00d84f70b5e01e4039801707861fa445e82bb0f762392066c2b1016625fc03c801b1686275406682ad01aa271c09184a5094602d44e788dd0cb2253c31781668247035403c80030709035600d80cd055a11f415880b312fe2d0c4ea875900f201cc00280030b4e0e6c24c8497092620fc2be89c3119e273c4e28ed5139a06cc133858706c6170c06a88f3020e503c1f085370f022744a02801d032e048c48a8531010e2722083c1bd025103560d98539003e17bc9f281f6819b0ac4059897f002e001400181bd0a4e150c2a0853f01b227444e182e711f226b406688e1107e1794467802f1daa320c00f820501ee04ec30e8f3c819b0ac4059897f168623e430885410dce033499740b3816601e411886ab11f205f2059c23100f20ac400d80b311e6150c083817d0ba23c0c156837701a905f600d800301421b842e682ac820f0ac40ec89ac81f703ac224823b0ace46b2075d24904764a02059c2b1135a03ec05940d5856227541188079003603542be89cd0fd208b432d89c7092e273a06ac0030826117c24f809c81670d6400b81d900ea448411a86b1037a440c16c81b1020e005c0028003050e0a441478289224641ec3d680b301de1afc19e8721038d02ce0de9103000a0a1c147907b09de03ba03cc2b1000a000c05980eb190205e406c8ed500f226b407b80d5049625fc3c1884902fa060a06ac0d50006103203cc0b30562000c002817901b201e400d80eb0736270c29c8c811daa173406a86e3013e0b3436d89d512fe1afc4e883610b860b9c0c4865308ba4cc415688b90a7a4dac4e486f9061a1a5c4508beb132d06260bc82b1013e25fc1668079003603ac1cd89c30b9a) (q (ReplayFast.packedGroup 6 0x17c4744023909e06643188017024206f4493802312ae24a407b81930f6e50ac08680cb01a216344a54023804624920ccc5a511e106263188179129a16cc30486eb1f01016e038801b0b9a118c1568541011e213c2a1805900e602340ab8179129a095c02d417985ba167202dc9af137a253402d88cc8247006c2e6812282df05bc0dd410f80c2245a047c01b0b9a118c15685430a8201c402c82310d8213943158179011e0de407dc6650e9d023e1ca801b055a15042a186c10c5600cc30a8875002a14f42938073002e048430881bd06d6023c11982a90d2e1ad406586410416249c08887952832501444a86fd14463a744a0408f80360ab429e85430a82149c039801702421844002800301de1ae40bf8743029205d407d84a90aea223c0cb89270222043c3ca808f280a3a744e041798036173423182ad0a8600cc03886c103fa185443a84e5002a14f42a0852700e6005c00280030ea206ec192817906760d0419f814902ea03ec2548575111e0c740c4819791f6162c1054189802e0484493810f0f56023c48941798036173423182ad0a861394091c017000a4eb405980fa821f00140018941125e2a744a180d1110d03ee00d8ad70aed01c62e6801700360014001839f020e01c423182ad0a8614f4272803310ea051c17880ef02fd01c600e83970c2203ec373807103c218ac1f440fb803a033407d890311e2041c479839700b208c42e6801b0c221d442318907055a1b0c29e88fb021e0bc447786b904fe1a74939410f837a18c40f388e90e323dda07dc0cd020e00741cf83a70b9a005c00d8005037a043c17e863100e203ec23182ad0a7a03fc5ec82a3045e11dc6eb8c8a81ff06f40c2894f129a056407f40fb821e01c42e680fa80e3007431880cd020e0e5c02c82310b9a142c22680170036184400286e7198e07843d8847102760ab428c8577275a02340ab8f9700e23e6207dc0fb019600743188107024605e44d6894d115603fa0bcc2dd0af1048e00e8631020e1694084838d0cf60c444a740fb8196007431883970c2206f407d81790dce062412f85a50246257a0c4c2dd0c1225320bcc39708ee331a091c0cb01f61d4416e8963021210ba087c0cd020e00741cf839700b208c42e6801b0c2200141f482f10c5600940f082ad0dce14f407786b90e86043c09482dd02b2048c08491270476229489e41598b5a4a1c110412980360e7c00e86110d721d0c0838127935a270438f89be8247193c09189ab0e3e26a2091c27f01a226d2087c0fb01fe26b44cb89c901a2019207fc62701f7445c7b58109216103660838a9e811f0d6c07b86f5021d016602c808f15ae173400d85770167145c20c408f812e005c00280ff2759016602c85cd002e006c00280b301b225f406688ed0832118c23b84ad0e7a38c42a08183011e263c4c98bd90d8642fc89281091eed033600d80cc8167006c05980cd8a861062059c0590b9a139443a86e102fa1ddc047c53d00362b5c28b888f0aee0f2c4c58a1d241901660598015019a01cc2e68017024201644bf8981011e23b4272853902fa24b42a0853d131e261c17381070d82185440d85fd13263a743db936b2856205c37e811109b20f8a047c0730b9a005c090801b0a860ab40be8497092612640cd81450266263401888c90636262c48786d505ee0e8c192825280b3173400b801b000a000c0de8097011e00bc018854300b209ac15681270492125c249836713d61612059c46301b2173400d82ad0a8603ec56b8517016615dc07f898111da25f416e8023003e2524464827726ee041e1cb839f063503fe04b84fa81f7006c25640d980360b3423184ac81ab173400d81bd0a862e9417682ad016a125c9fd8030819b0bfc059c5cd002e006c0028ad70832118c28b84ad0aee150c16693ad012e0234272898111da25f4464801f05b9028e17b84dc811725744b1865912a901e61a3834510dd00d648489aa802f05e400b40258006125c2d0401780f20ac400180250166035400b89cf0cca1a2c05040178562022c308803500360094059874b00f203543d882ad0eaa272429389ad12fe0d6435f8073002e0014001867704b619c42388281139a131c19e82bb03a6253c05188cf011a09dc76a85b7033203343db801d05e24dac4e8830d132d028e012807901aa022c059874d0006028a06ac0d505620094059866b138e03644e585b901161d2c30880350e9a03744d6865300f201cc00d800500063b541ad810303321ee441a824d1386152c3ec82ac81b30ac401280b30cd6271c33389cf09061d7c045874b006a26b435f865300f201cc00d800500061b5c4e882db01aa3b5404d81ad0b820d6c46189c3049e14dc44588951062501442b8457032e10142ac857d1399035634580b3856200d4045802500f218444ea86ed016625fc1228f0305622754059897f006a184404586e70dda15044d6835d0d7e0094329807900e6005c00d800500063b5409384650b86023c1569331138e147c45e8bd10f760cf415d8672806b022c35f80250ca601e400b82b1000a000c07d837f071203544e880ff0dc61aac4ea8ed50166170c4bf9331048a22e49b582c711320bb4174894f01b2265c01a82930e71035604582b10db203544ea40ff81f6022c01282b10c221bbc37280ff26aa19944bf825b139d03fe04580250c22) (ReplayFast.packedGroup 6 0x8c24a82ad00aa000c2ea8017000a171c0a4833f06360e6408384fb00ee034c30881bd023602e40ff80e50d720da4046879f00a225ea046c02b01a6006c011839b037a03ac0e9810301ce46fc0e0892e80ef034c0118495002e006c0028003011a033c15685c70baa04c402a80971372052427d8931020e009c0a9897d013223340478077095641c2067c3f70045023601589bd05ca1d740698023092a006c1cd80170242023447881b1012e0ab42a2848b136a03a40c085d9138203f44d683570e5626e419881350a6a244c067832b02c6289a07ec0170c2200140a28133145e03b414c40e9837a449488981e31e99025e00d80230736171c2ea805501f213ec075897c811b008c24a801b0a9a4ce4156810700a900ae011849500360e6c07e894d021a047c2d58123011a0ab42ea805501f2041c0159338811b006c011839b01fa2534086811f0b56048c4e080d3137a17cc2a680e911e206040d4808d012e23344be83f704b20fa419c86151376196c2488826823f125400d85d3064603a43a840fd81a6008c24a801b0736047c2ea85d9055a057c07e812381d6058207ec54d003606f407e88e9077a0fdc102411f81a6006c011839b024604a49aa815f02c203e408f871282c344d45c491408253005c0908005000628043cf892d021a16f41ad8195131e1edc29686c50a29048e069801b00460e6c00b80050006048c2e385d300aa052419f831b073204a4075815f8b561b1c0868962825303e405187128247034c011849500360e6c0f982ad0a9a060407585ab0d8a1d44074895e81d7008c89a91250e220d0c11d847122b503a60de8397073203aa069c023092a006c1cd8611037a26dc0698a110ba64d5419181f31312153437480dd11fa03ec2ec83970732083c074895901d70804200820281d307740e988470c5a447a069c01b00460e6c4db86110e8a1bb406980e912b203ac2d5801d03e612c42ea8055141613ec4c4866f03a6196c89082bf240d03ae00d8023073603a44ac80d30c221d1437689b7092a000c09180eb0a9a0ab402a85d5020e13ec49e84271312236404c81d300ee4112091ca09002e0014001814f02be0d0438e8a0e81d3034c308801b00460e6c3a286ed01d204342d580eb023f153401591a2821b0074a1140eb941203ac39589ca81d728242da86110e8a1bb44db835d002e048409980f909f624f489a9125032a262411d84b881d3125400b801b000a000c0de814f02be052408383a10baa080410184010559034e308801b00460e6c3a286ed136e125400285c703e60ab42d5854d0a8a23f44fe80d301da247c06790d90b5a42fa069c6110e8a1bb400b813f026a272c07c913506224502066d20b00264502047c9b51226039498340718ab6498407584e280df16ac031c5952249007e0178995133223bc465801f02f1008e01183d480b3006c30880050262068202ac017000a000c2e385d502a1008e01180550036173402c82ad0a8600cc4d3405980aa008c24c8031134d015601185cd003606f402a854305ee0ab424b849300b2018c31585b080c70bdc24984970236005c0de806302d605a451e864c80c700140de80f104ba03a202cc01b0b9a150c1568017000a000c0438715096a116c2bb40558b9a006c02a82ad092e124c24c802f023e193202ac0230b9a005c00d80050c06150429e805517b203bc43f82f1005e213a02ac51b0a7a1504293860300aa008c30585cd002e048400d8611000a000c0de8059109e0054360802f11ce1854315887f008a03ec0378c9903520d3c1ca82a90d721d0c031871502ea023c18e8161019a034a031c75b0c221ae400b8005026a3a0403184c7077e01c447580d50226261c5038a0311f626d419982550d86201a06ac6cb02ee261c068897a80e321f40ac8177135e26c449384870f3901be2e6851b0a82016442786c10c5603ec00d80230c0600bc43f804503fa185447380150a7a01543058611000a06f4038806f072a0aa435c874301aa2e4c74084c711c60cbc19a80130f85035629e85410a4e005c0908005000605240ba808f063a065c0b080cd924e0442037c017000a000c0dd83a3067e0524037808f8a2e0cc2038c017000a000c0a3837902dd016628d853d0a82180c02a80230c1617341cb83a7271e041c17881a90ea2016405f83e90c5604a40bc808f0d0614f42a086110d7201c428b88e2811f2604476801f119101c6350868104fe21ea02cc01b073e14f42a0861105e21ae43a18003000a005c083814702a23a5430182a1005d015600d81bd059a0b1436d82eb040618ac24b84ac8047005c0028003037a01641188023059a0b1437186db01b21afc06a807105d60804163801500aa139443a839502fa4eb40a385270a7a14641988e9501961c6c34b820b0f5e288c4a089e11406144c4f7407180460b3436d82c501aa173400d88910c6200cc24b849900b704ec0ab808e8047008c02c82310036016c01288d080bf05dc3d785dd12ed016e02d80710b9a006c23182ad0a82150c31586c080b7006c02d85410831016e011807100b208c430886e7109e18c402d805f0276023e7b880131e8d017e01286650d1a0e640f0405b80e2213c06680230036055c24c84ac804701c402c80730b9a006c23182ad0a4e15042a1853d011e213c318805b024606240cc83590046))) (q (ReplayFast.packedGroup 6 0x1d0c30886b9095a184452a408d858e146c06e40778c2200142458519031a13842a840658bae172403240278036009c04a85d100ee0ab203cc1bd00f20bc41544067803618441cf82e90d721d0a013c035009a006c01382ad0036000c00280170092051c1a6874300ce01de29f805e80cf1a5c01180170242184400280030dca0b342d58d1101f244d48a091250622274447989cb135a3b544e387390b720ae444b8194804f006c0018005002e00d40248147069a1d0c032804d0c2217cc2e285710dca01bc16685ab01721ae443480e525664c1c2808c07004e02349c7838f00c5019600b8005000605240a8834d063500d60268023002e006c3088005000606f41ca83970732019c03b8099055a023c0328035045e01bc2e281510abe0d940508675125602f43a488c7015e033c3689044819f01c42d182bf0f0502be011884b12d23ebc10d904e80df184437282cd00dd019600b8005000617241b58150806b0e641cb8395002e18440028003006a0d940a885c5108500d601180170c22001400181bd125601bc2e2815103fe157c15480a10cea018c0388681012e019415e82bf220644841478034812f008c00180a1037a265442588ad012d01c64c9898f0d8625f2031c08f004606f42738063006a01c490591bf051e42fa037c6111256023c07c806e813338c4293807700ce006c1ca874307320e5c0268023002e184400281bd0d720aa45ec80990aa202bc05e802f04020c0c0ab80cf06ea1b8c3a4821f04c5033e0de8397073200bc10081570046033c1b686750d1a0722067c6110dce0622057c067002e00141ca8397037a013400d87430c221ae41548bd9019601dc34b8399069e008c090800300e6026c21e80c106da0dd400a86c10c2a10fc105892702221e54a0c9405112a1bf44fb89f11281026629f809480ef025403b801b002e067c156819b00ce0e543a18399072e01343088005037a14fc09c802f0d721f4405e407780360ddc00b819f055a0dbc308804d0dce066c0338399072e06f410080bf012a14fc03b409580460f5a03bc1570311019e00d801700ce067c299406780360e543a18397009a019c03b82ad01324c1c04c8023002e001400180e50129026600d83950e86008c00b8611000a000c35c823701c602560a485c507ad01de30885490229019e00d8533072e17cc99b404d800a06f412e80670d5a034402682ef01dd013600d805f0a960ab40118485019e019c35680770036017c057854b055a023c1f2804d003a008c00b80050006025418d81bb0aae051c336838104da0f9c087827c812b034402f801d019e345400d854b055a023c03386ad07ca01340118399180a026404a808d04961d241d580d3a5be410204ac0d10036017c2a582ad009a008c00b80bf0182043c04a40d180be007406783f91a29033e00d805f0a960ab4011864a815f006c2a582ad0046192c0864099802e0014001836b0aad025e47a9000811f008c00b800325d1023601180170006067404d407780ce1ab40de825d003a005c00d800500060d341a080f1028e053c2e582ad0a96153c380870902ea0b2436083e9030a03fc4744067802e006c00280030e860d341a08147029e172c15680618a96017e01183d28057162c015899e80ab0bac427405187320e8418d402d86760c6a015c58b052a1a6c501402380361844011839b092a00ac16680d90d7e01540f982ad0dca37942a6854526aa0dc433282c70a1a0b4c17582e9005a253c4af895712ba23a44a4894b04b606c41a9832727360c32016c01b00560b3430880230736036402a81f30dca0dc4163839f092a0ab42a282e90d721d0c002854d01de379433282eb0c5a4d54028817502fe00b402c80d500ce192202cc1bd0d5e01d2016c5450a9a05d430886b9000a03bc24583fd005a018405780d50616044c4cf405180a2006c01582cd0c22008c1cd80d900aa07cc3728371058e0e7c24a82ad0a8a0ba435c8743000a15340778de50cca0bac31693550916149c35f8017000606f40c2801507fa00b443e8689028e1b340a0817f041a018434c805e80a3006c01582cd0c22008c1cd80d900aa07cc3728371058e0e7c24a82ad0a8a0ba435c8743000a15340778de50cca0bac31682d30916005c09081bd00a20e341fe802d066a1a244e4893b133e23ec19b831906aa27f2028c6110d720014077895711d2252c2c580d1211100ae00d80230736184401586ed0dd2174c0f9402b8046125400d839b002e0014001802b03ba014402c85f30a9a122c2a585ab0ea203ec3a785d906d618b407c814702a2155c1c6833108e200b4740864c80b301440698023092a006c1cd8323055a16ac2ea80770036008c24a8323073601442d5801d09620ab402a85d50b8e13ec3378d150056034c02c89bb138225f432d8a6b0e69016602a85d50b8e13ec09886c7132628640e9911d2242119c23a856107f5014601580d30046125400d839b07b2014400e81f31a2a01642e385d500aa13ec03b80eb226a455c074863d13160ffc25582cb229101de0f5818080a300ac00d8023073606f403b80510be602341de83f70f521c640bc408d837a449488980e903ca10048ac40518056008c24a801b073606f415685c70baa015427d82ff00a203e40759135224a450488988ed131e18f40f2853b25a6078c37b40518036) (q (ReplayFast.packedGroup 6 0x10a443c867c80c323144ae801f037a055c24d881d0b0900b6343864c800b019400f80230de606f41028025003e180c2fa8023002e0014001802700c2059c50088c512aa2574125802d168601cc04d819b129e258c432868706ae0e9c1628947266e2534404832911d2254c16c849b025e055c4578f8c80c306f41028025003e17d40118005000601845008b4301150186013801f004614a42228023006a092c1348864806b008c00188290755009e030801e804b007c01180030462009c012809d016200d2013c02700cb007c0118eae80b7007c301933705de0bdc35240278462008c01380630ce2016a031c01f037a1284252872d005e0bdc130405b8d02009c118801f0c0617d40118017037a016c24d849f005e00c417b820302360e64162827103521d4c1f68749075622343c19041057602ba02dc01f00b60186251805e80b7008c0138055803e01361f984a6804f08c400f8023037a0814026804900be128c01387490a521e0c4ae89550cba384a013c01f00be128c1188049009a180c2fa8023035216241cb83ab266e009a024c049003d013600f802302490126250805e806b21c4019c01f093e0b82013c24b0046001400181bd004e08140b388c512aa280403d80d2804f177c00fc02307ae008c1e9801f000a005c00d8543055a174400185c502a2014405183d9020e052419f855d0046173c27d86750a1600cc0138611010e4cdc21384c70d761d2470685f91bae0eac2974033803e008c00b801b000a000c04a8543055a17442e2843d09f60542016c05100460d9c432826c803f06f400f801d006a00b402882010066080a01ac02307a6007c02480350c46006c2a582ad005a008c00b800500060f5c32585d10b8a173c48682cd09f605241d580a1067e0c6c1cc80bf0e9212cc80a8929129a03dc47440358036152c156801d004600d2024c01b003e152c156801d004600cc01ac64b0e2d00ce0118e92805b001400b8003005a0544011801b00661214156403380c2007a016c01b003e02542e28918803f005c00d8035003e0b34016819d055a146c04a402d859a184464e85890dc900ae435862712d5007e01a801f004e005c00d8611005a154c09a85cb055a012435b80330dd21d5428c850b005605d486587d721ae4ebc8734033809200d40168017026a31d400f80270bb2025406b81750065012600d8035005a172c1568017026a009c718886e805b00d400f8027003618440de8049055e1ad426d8017033e00b40264049806a007c013801b0c22001435b80490be6175c2e884c90b56013428180fc8093184400d82ad00aa12b43744035803e009c0118017003618440028003006a05240a884fb020e0cfc050864306361adc1b583650dce19d40248063055a015603280948093008c33a8003014201c43408097019e0af445888d71092056a01ac0950036015402f40338c221b9c0198159024d00ce30886b500ea42f485883111141007e01380170036184400281bd006a05ac0b4804900ce04d400f80330d6a03bc38d870b05d20e5c117805501f21ba402d88010b5501562e285808067007c00b803500ce04d400d854501ae13cc03782ac803f005c01a8067026a05a401380230c220014001801f006618c402a809b02ae01dc3a4938f0c8603bc35b80d7013e1ba40d34077837a3c6c7828f1d1e2e3c64790821b03ca18f4188814280ab008c00b80bb26ea10f200fc017006a019c09a804902d205ac01380230c2200140de801f04ee04f405e843d00aa035c35a80ef05e21c6a02ac611113203e4374805b0b561724314401f802e00d40338135009205a40b580cb004618440028003037a026c01780550e6e213c1028749074e0bc430a822f01de035c07c86e9201a401c80581170522007a033c049002e0014001815100ce175c1bb81a900ce001400b8049000605442eb83770ea6006c15685d90046107c01a816902d6009c30881bd048608bc03b86e90a7e223c3284077802e00d40b481bd02d6008c03380050092000c0a885d706ee1d4c121822f0376006c20f802705d203bc1c5844b0ca1019e00280170092000c0a8801b0c22019c37285d11121019e02480230036013415683d700cb008c30880050a7a1f8a02dc1bd226a45048898fbf0622086c4b5404d800a005c00181510ba20252024c017006a05a40b580230c22000c0de8133027e0c6c27d839906d60d940508675045e1b9c05e8749118e02bc067905f208a0aec80c4035802e006c9c08035055a01240168a2f06d6067c2e2806e8093005c0028003232900d600286bd0129009e00b801b000a013401a802700ca0ab43a8808f017201249c08e2101d9012602680350036009c03282ad0ea2000c0028049002e023c0a380b9029e1d4c32986bf0a4e008c30881bd00b638843aa81390a8a06a416282c700e60e7c16982eb0e860c14019869700ee02642bb818500b2106c09b86470c820304085882d0276055c436405b809a00d400d802700ca0ab43a88003000a012400b808f028e02e40a78753004618440d48243011a0e7c033874301ba206c03b86b90a7e15dc03c841b026e0eb432080c100b5023603287510c22023205cc6110a863574374408f803600d40138065055a38c40474099804625544af895112b21be412688351125023e026801b006a009c0328751069a) (ReplayFast.packedGroup 6 0x11e31e8046822b0be40fa4113835e289a086c1ad09ad041e1898567020e44846439124820f0c4c2b3863b081e1134749800b1ee6321c7bb40678d22042c3c4851700cd01ae086802f822604540179039020e40dc815806120860a448049045057e38746b587670fde085c0ee881100d500be01783dc822b00bc2028115009a0f7481b90410626159c6439045020f14840834115818e007c1ee9037201240ac82290410c760afc367805d0a160a3c1488ff709fe410a089c771134d04462b3946480fb0c3c2b38c5f0f6a208c3d192c1025a4b3c03e9042805f1014017804d021a18fc4d38e93089a3212017c02f2056043e00791028217031c085402f93b600bc08681070a161484087800f1d924112087d009091a4492017c9db005e0436699911e805f00bc083ca6b134d00bea198a2d018e147428b8ed9055a15ac5d781070a420f3c08684e9005e469a086c63f0622043400791231f76086c96d410d9fee410c2058fa8821715ac5d74109a05e003c88341078072031c2f881710ad61c52081c013221103fe00680fd80263cea07dc1e525ca217c43387c901ae083499440f981e2498a07bd06f070903d603d8ff280eb158c03a40f3801a3c32078c1e50cbd03b607a888309a6499a033c51d00cd03ae0068f2c81d300f40b48e5081cf00f400340e580f63f82071c07b1fc503760098fbc81b3004c8a240d78f8e1dbc43040d5913a1c148a540d3801a3e52068c00d1f05033e51d912a8183004c89c40bf801a3de205ec00d1ef902de43380b700b902ee1478cfd03ae017205cc21b0c7e219c32f876f03aa084205bc7c703ae071205ac63f042902ce0098f3e815f0c7c0578e0c816300347bd40af899624e2056c0131f4d02ae00991068153030c00340a3802229d2050c0111cf9027e26584ab08d102760088fac8137003440a4099802229ea04bc4eb1c1901e6287860480cf0ab41f88026809b008c04a807900ce013404a915f22ea1dac04c90ef22f645dc290809705a2342c0628bb51e9e08144f2829b03da042408c8aaa8133013404a876b0055025601180670c7601348b880990ac2005c04a4099812245d204ad31922f5019e033806f0129025e01585210d26329c26284df2722172439f409592ca025401185610c761b7430792b10dfe018e009801100c5025602680230c7602448c291910bce198a048c69300e1000e00193a8811f000c25b408d8006505a045c003275502260019388810f000c42c407b80064a82003c003000d01e631d80778ac201d697b84cb08060f32033c00d00cd01ce2768e0c80af18ec02b40718006184a037c2d107de182c1e9402d83c6197a015c02b005901360268d3100450136026859080d738bc0488be680cf004c79c4065884a4f3a02cc00300b1018e001900525423ee202fc00d1ea10136026916d22de1804375404d8046018c31d804d10ce1fc402f801321fe370c879406380be01848c286eb232101860018c7280bf0af416090f280b710949579361279d009e01383d480b3407c9508fc480af0a449e14055841a076a028c01321e1013600990ec809300347a94043854e0dec27e83b0806b0fbc1ea81c30a46010a019c4fd01e60f32018c1fb1d26015c95185f9011209ea017c29f05ea03ba016c4c11c6627943bc83d68057148428e851709d614441e382ac804f02cc1e9402586224a42011c4af22e5007e349878a803b0ab42298b228037000c3b9401780061ef200ac23d262d00167ec8fd507ea3f7a001c023003e111400a80230092000c338866d06ea0014485801e802b008c02480550009000e0248005003e008c0018015049602d404d837300590056024801b000a0054012801f08fa263401388c905f602b421488790cfa00944c682fb1192008c4c2801b003e17d423e801702420eac01a85fd125a1d244bf85c10859006e0328005004a007c2fa8023000606f4031801b0936127c017803105ee080c1cc805104d625fc04e867103521d4c3a483ab20b60c44827401b8036011401281bd0b0a260a00dc045000a007c0118421003600cc026401b88421932002c01f000a1a140028653003e17d423e8023002e000c0de86710cda18a435f801b07d21cdc135861500b601cc9bb801d032218ac25187d904e600ac022806b026a016402f8679056621cc4608d2911bd017e286801f08fa008c48089f514360e44509405993da0acc469402b803e0644402401b80460014336867106ea007c0de801b093e1b4c3ef401b80b2016c00282ef003e180c99b810705e60bb408c80cb004619c49c7807300be0e3403085f50cda18a430886e9074e0e7c015801b001607a200dc01f0bea005c00d84330ec20ebc69a402b837a0114117800b002600aa030c1bd04be182202fc50d003e11f400b812112ba23144a6894f129606cc1338351064e09fc3f0815d053a1fe43ba831701524b9c96b8bc680b3008c002866d0ce20dd402c818b003e210402f4059803e008c00180590836126c02f405980c2008c001801f000a02dc338866d06ea01640ab849b00ce002c1c6405980c2007c02f849b00de089402c863f0c120e3402c802500e20aec313929c80e30094009862719a501be00f8005016e008c338866d06ea000c033c62d003a06ec5ac822880c3007c0028073004619c4329847d12ba231413380610156)))) (q (q (ReplayFast.packedGroup 6 0x333a013ce0703060f5a010c01f004e008401591270116007c05391390c7e11dc02d90f280570084013802b0026007c44e850b1b0e0f64053847724164814900863f00c224dc904405ba5ba219c18a8567113e1dbc023402b9cbe008601380a7003e11dc254802b00b601cc0108f0101aa18fc188929d046210f42ec86748043007c053847709523c0406a91010c7e0c4c2b38b890042308a039c01300b7007c04580610056007c013889d0a16361c1ec8477012a0c44053801f113a147428b809722fa48bc914921d00b618f42b391bf014a4a14035811f256201cc1e640a5814e48748be8d8708ee48540a38fdf006e31fc07b40978622029c15f934b0a4a050204ac0a7224a447c88d91230c7e24da02dc0a7243a18fc8be830f097a24d47ef8c7f1eed00ae00f8027113a142c05380610056016c8959133226a44bc31d82bd1a85016e01380a7003e22742858061002600aa017c63b238900ae8f991fb222a47dc8fe863b173d009e00f808b005e00ac013813f00b64d5c0a8801321e6048c89c405ba40e03ec905402f8056397c893402b803e022c017802b11aa042c7fe915a8057009c017805b047600ac04a8013027a440204ac639057a35b400990ff029a43ea02dc027027e00bc009814f21e100be00f808b005e48b48fc9179115e0c3c00f8ad7018a4862017c027005e43bc88a863900b600ac89140738842045a02dc30f25a63684881402f804e00bc02d8639003e2b5c039917d245e48745bb8da1237d01ce02d815b00e60afc31c8e8500ba45ec149908e80b7025c0ad815c805f47f415f802f012e25b2013c01f012a009c88b9127011644f40a190f2804f02549a98013027602548f7920b240a18e401392090de21d1c05281050239009e8ff8639018e1a4401392010112016c7e941518286466209dc013012a47bc905814901f74804088916e812b025407d913122423c048ad40fb803e022c04a80fb22024494801913481f704c415e813b0c7235b411d90fb17561f2c07d9329263643b209dd0f10276053a098d11521de0524088911a812b02549e293bd021722bc37540c58c7e4b0a04ac161021605440098131003e48bc8be809517561fc45b890bf018a02320a8c15123fa462c31a8b7882a3042c15f8013005d04ee00f846b007e106c1dd939f086215bc38784350a2e37fa085c01f0276022c0af40278216031c348801f0aea1c9c0a88027268e15b20b0c08b003d057e09881490026025631c917d243a0c4c5c48567012a4ae2098c013057e362c09887f11c6d05760058f7682b7362c9f6415783f2073209dc01f02b6055c09d846b10ed055e3488157276a031c15f801323ee3da48f883df05964d3c36741578d22031c0ab415b829204ec0ad91fd16f2462a0adce6906263a1a033c0c700ce007a0acc50b07ae116420c4157821605463c4851d0a2e007c3cb8026829f04ec8959127226a0c4c3a385671845052656b801e828f1f7437f413b8ca618dc0934131975645b2017c63523ee47f40a691fa803f04ec0988a39005e04ec0538aff027625c409d8131003e40248058b652511007e0098635003e368481a414580123d3a0a1c315251104ee09d800f026228c209dc00f005e029c9848011027504c601785750e4e031c09888770b36200c2614131805e010406387270aea145c28e87150b522152017c131005e141a0a0c6eb23e504fe20b83c507aa0f5c233839c827b0c3c98b413ba24218f49be4139801e446a00fc01f0272029c017903b005e029c4d24139803e003c01780a7270904d631a8134826f1134128401f803e25c44f1801f803e043e5328011021d007e00f8aff002250c200fc01f018e04dc31a813910ce1fc40098ad9200a0a3ca3441398c6a402480d83131d0e02448224137803e004431a80c7018a003c83d90ef051e04ce18992c4803f04cc09b8635011e006c00f813900ae40749dc9052827340d480d8fa904362eac3b78a5a826f18d40079309026b0c44394413182620044017911a826700bc4ef802f026240440178127005e004490c91f307f61f02098c02f1bf1049e31e8d468247159c2fb405786224a22017c057005e049c091900d20323c04805412f839e0df40e840578d260e9402b4129850e1f3a02bc061012200bc0919387024600bc0939019202e015c8034127802200ba091c013005d036e3679130812b1984611407d884a3182018c44d008d00be04a9037005e1484804801f07ae031c2268123203500be04a802f025240e2017c0950c7600bc822803100f90256017800f025e003c40c807d8c1e20444d381870e0e3eea035c7ef0fb60c446a7402f805e01ac06d852100fa025481b903920560b440158f19208624d41889034812b01f406d8521001e269c168911880fb036c1da807d206e007c8048521080a031c1eb8095089a048a03ec0db002e043c06d8923076a1484202801f018e0f5c04a844d001e01f488a40db824e036c097d119025301bc4d3412780d6036c8819117224a18ec96e885b024e41ec1478f2700c2448a093d2c128f24b3c8918691031e13bc2fd40dba8ae00c63fb89db0fe20afc0078e37206900be01789a701b600c4003402f8c2a00ba076c3b501d9049621b83da824718ec3fa412185ee17b2019c03306f5047e26f87fa823733243064119886e194208bc63b2801) (q (ReplayFast.packedGroup 6 0x183c94b929b009236bc58f925c805f043c056802f021e000c668804d016a0134087812508ee2274285891a824b049469891c4824b0c54698928923c5048e0e78121025d047e6d58cfe823b004c03b912a81ff009407f40ad88d6023403783b3015a1c342e8945a815b000c056403386f64c2c01982710e5d038e00f80e2815b202c056403d803e00f2031c40500c500ce15380328237007c25f41158a96045208cc5610ffd045e22184f90799044605381b9082a04946ed811b01f60e8415a410d803e442a07dd2ed0bb603ea017c63d005d042e020806c8213014c40f410794763cfa06dd29301b502a602080a8820b416436e90548207154c95d403f807e48ca03ac075009903ee08c827525d903de92a8639246103d604191e681cb111c69240e3a46a007492140db8622307a06ccd932465035631d8126818b086c52d40b98aca0c546df40b59b264712056c46b007e01bc1d98434814b457c51d9102805701bc015403d807a4782041c083005600862028020812b427c26991b28107020c0848095111246ba04ac311026a4a24815408395ae020a044c46b2839020e08191b48057020c006802a810b0e1c1e0408381fa3d5a033c00100d9018611d8ae080b334c400e404589a2019200ec01d008a016200ec00d003e101400e8f4480b3101400e801f1edd00f600f8059007a0184033800d0089019e31f8405003a007c7b780b91e1e021c05d8f3080c3007c8fa801f080a00747bf403d803e00f402cd1b7003e101400e8164808b007c022403d880a013400f801d145218fc981801f080a013400e8a29007a0116005911c807b0c3c31f8405003a007c7b78b7725ca3e6c00b8f9c804b0114030802180de018c0228021004a251436e93dc804b018c0228021000e019c0418059011200f4012809c80b3018c02280210022009402c4083800e463401e81de80cf0114031800700ce00f47484067808a00848bf406380de01140318081008a008403391ff22de02240128fd281031b748ff4067808a47ba031c045003e480a022c06f003a007c0228063004200740118045000e00f44d24063897e2582028c4d50149011600e802100460114003803d00cd011600f84bf241900c67fe93de803b01bc0188045004a00c400e801100a2007c25f8007007a02240564051803e00c425f802100c60072022c01f006212fc00e8045011201440038011007a022c7d54051803e00c425f804501123f8c69e807c808b0084028801c80630074018863f1c520252018c967003b00c4040801d01060094022801f097e0224a3d80171fb9020e022801f097e0224012863f10a23f7a022c01f097e02247eb8025884a18fc3078ad3102211349788d62803b020431f80310042007c8ba801d018a3f0200ec01f006212fc010808101aa001c8be8b9722ea01144f482970fce0ac41888ecb22f23b0400e8083211e134c012408380f605cc0428ed317764a6c41080b501062bca06ac01f0c7e45d43f38311107902060188081003e12fc044807301163f42040c02122d900c60109171010200c485991f1003e483c50e8311002e484c3e18cf4806347c4001903901862e5c00f920f143a0c442cf92111d8200740b68ed32536208401840cd843623da040d215003e483c06691f0804b24cc67f808110724a6c01240cd943a0c447299118818f0c4495f40c58ac2109495a8e11036900c6971803115e502961498654812f159497b4067827240ea010c06700420182033c0670042025c31e80ce812f008403380972606033a04bc02100ce28ec88d40678042007c90b801f279500860378067004202940628d930c7e025a062d3232461029600f802112f1025e36e80e50117109424740219aa2019c00f808b012e029469e801f1b0e0f6425f8da1003e008407140a5803e426c91e409780ce029400f84bf1a5e01f404b40a5803e483c04ac01f01b1022e033801f0116361c1ec80a51a7a007c25f80950ace4ad204ac07b003e025407140a5a47a483c048cb8903b21baa045c0670122022a04bc07b003e038c07a90031fad024600f84bf00f634bc0488095861e4a5c94e92c32536076465a91b704363f5a048c01f01c610943f9408b803e49e49078313003e4a2491e407f80222f22039c01f23e9019e0338d51003e4f62033c06700fe0c4c31d8a3b0ac601cc2f58a57091e4b7461192c3099e133421187a30eb216fc1ae810d025901ce189863b0ac601ca03fc313003e22a42b3863b00e74b7495c87a300fe04b2033cd51003e2882014c1550ace00a2030c0c12401007e048801e80b749fc6848ff080af3db4005911a8057002c8814027802651fa010c425277d007e01380cd0042007c02b8477113a14740154057804e015c8938021222e44f411d93f1026e3a4a02bc0130042009c00f805727e629e202bc027240e052401391ef2402007c088808b22dd009e00f8027113a1474010847700572fbc314882e804f016c0138061226a015c8ad402780b63c04030805b057a00840a4801f16920b34898912b0c6e009c3a3802b00ce44cc52980db02b241f2015c02b21e10186009805b8042007c02d808b22fa0524083921c80b700840a4801f00b6448488a947502620c4401e806722462eac3f892d30506440c1498a7720f5016e43182bf059a47e43a3802702c245b4015c2b10626) (ReplayFast.packedGroup 6 0x248048ad722361584809807b1f75018688c801f223a1b74012805f014e3eec7fa80db2229016e0539121003e447403791190dba023c87791151b1e445a00ec01f003a485a02bc02500ad012e0a2901a807300247b7402d80720184016805b0dba006c04e8061005a012402d40398072012a030c025014200b402d800d004a1b747c3848f084a01ec786405b8096007c02d9259014e49944828feb002217fc82c402d80c2077c0168085011317fc012408580c2287a016c06103be01840258fe701e2494c0168f8527de0092016c04b005a01860428061076600940068d311f0d021602580850112009405380111f5a241482d40898142021603781b7009601840068f0d1f0e03c46ec8f8a80c3007c006806f1f11012e00180aa8073219c10d80d68067004c086402d805a3f9a001c033009601845d4800300720c2404490c121b2433400880130109022600f804b00c22ea401c83090022004c4a28097010a48d40449046810b0184053801f010a08ec04d9059020a02e4047901e813701841dd808d0aa61b742fb8d76812f007c934808920bd0216932804920b501fe31d80e080b7007c02d407780ea269a034c11f0169016e00680211f11012e019804b003e48d4030803900de48c436e80688097012c030801f000600e4019806f21a2433436e8011011a3fea025c061014e007c06f8003007200cc037850500b603b403b807f0112092ca3786390476052c9e78d39042e012c285815707a2297203fc01f000603b405392650c724f3c9d393d680ef007c7f580890139016e0308033007201bc05380f70022007c928925700b6415203ac11b00f501c6188806b8c7e034a030c0250071016e63483ba80a710dc07d83cd05c62442022c63f00ed00ce01c806f012200e4012803300060264012801f008900ce009801f011e00cc89440458192023201cc00d1366003404880b2806f18f4035403189a61f5405a4003803e00bc01b8003247a00bc0489250800700dc00180cb00ea000c01b80390236023401840398006046c0468fff006f00e40178037128900e600180370dba02340514037812202c400180130dba0234a0a4003806e0dec1158045007200dc1bd8217005e014c008805b1fd6494482c84250182000c8c8405b806e011469e837b042e031c029c0451a7a00e401b837b042e0a9c01780cb1fc648f421280131aa6014a022c03900fe011401b837b042e158403086dd00e2009431f930b06f609c410b82a7025e016c17b938101de054c26580851fda0cb478640858c7e10943bd86fe80c300dc01c807f06f6085c038806080ff00e401b863b0ac20dec10b82a700fe1b7406e86ff084a0422022c039008a00dc15392a906f6085c0388085011603ca042c037054e4aa4017837b042e00e40228a1f00e318fc0634045806e0a9c95480bf006e0a9c95480450006026a022c00d020e3d4201cd0df006e0dec10b863d002229cc82b88670ede296c04b403781aa021406880710c7a011406180cb0022416401b822b175a1d0c0718d0d00724642071c7f30842194206ac085062218f4069d2dd10ce4b043b78d4e807300e4081876281a301c4042863d24b24ffc6d080978006008a038c097010a0344a3d809100e1034604b86dd010a18f40228e9b050e034492f831105061fac94d932500f641a2068ce9b050e1b7426880d10dba004403d905681a3030c18880d301a24bfa069c63d27750216a388097010a158431d8013263244ca042c097008a491c91984d11d360a1c45a8023008a08ac3b184211d360a1c04b8085248d03460118553007305a401c877f1a69030e152822703a1024e188809281830c542b38eaa816300bc4b3404581620114038c02513ad0116058809700e20304022802501e5011616180448163025c04880b0817b00340128f42816302c401280d0816302c40128f7e8163134452b90de812f01840178097004a034a04bc07f005e025c0128f92812f18f41888119005e258203fc02f004a02c203ac013002235cc046905880e3009497a405380a62172034c08d1d2101860178025143d017e00d802480b7048410440498dba0232019c6dd225900be00f80330092016c01780e31a4a1084012805e805f1c8c02d802f00d2018406a885d25ae00940e581c500e20a4403b924680e301dc919406980b6038a030c11700e2036202dc049005e016c69e872300c2039403a406180d201fc03a92dd088e4b040308311050a4b3c15d915480c3018407492f480ff01a403f8075812203e47f5406981224f5a02dc02f0e4601a402d80d500ea01dc05e40758856132c03a92dd1076399404b802280eb01d404bc0c300f5016e0348723005e01fc08a8d25002e1084247863d012e0c4442e92e525ae016a08ac069022e01c203fc11701ca01c2034c723005e01fc034863d017b024404bd25b01e23fa203fc42b010e132c034802300fe025a034c021134d017e24780bc808713f41bd82072616349415380430c8e0452019c033009310dc692811080671c8c08b80250066036403880d500920474a384049822e009401980d900e24cec00180251dc2017c0248001050e07440e7812f044601a41cb82490f25036601289a680e322740389285095a1a5205ac56119d5018693280612321017e0918287009202d4099805e816b03648bf404996c2))) (q (ReplayFast.packedGroup 6 0x29c56b803b00360c443d98135050e02a48bc8e6500ba3a6200dc08d25f6000c05d929b014e2b5c01d801b00421344732800300b245ba00dc00f06f6085c2b9807a802702440068011007a134c26880df00063ecc6f38de301764a6c858800f06221ecc3758b8901560b5412a8359043a4d6a008c00f000600440098a6f00e242c2008c0110027003c00f800300e2480a008c00f0196000c24780bb011a030421287a125c64bec0088013012e0a9c010809322dd004e0078561062a195c0594011801e02ec9718821253617ac226848f084a15840018087001600ec3c68fdb008e0c447e9400d801a019c007400d801a004400f80a5236d0046006801100ae2b5c0874011803e003c0068311236e46cc2b080c70042004c051807f0996208c06492c11076227ca1280111c6d004e00f800f001a0c448db91b300d202ac10b810f084210947e58089010e3d5c04a806501ae2f9c8dc400d8066043c006801315ae476a009c10f009203fa006c00d080a009407e40118c0a158436380b0801f004400186a7001e001c0058ad70026008c067803e801f004c01b800b001e35447e1400f80fa003a008c01105ae46ba009c01f0022004a007c01f0022003c009d1c7000647d2007c00f0022004a00bc01700a5003e008800f235e01bc34f400f80064454007800300762b5c005805722da02bc4b64013a3e2000c8e14011803a0104000800d0062004c008801b1e16022c7be4013806200bc024804a802300040088013004a2b5c805404b803a01064b38000805f0264000401d803a0094000804103ca02743e3802f19ee02fa017c001005e03aa020c01d006200040068f810ed23df200ec1b7000200bc7fc80751d21006e0008031003a006c00880410112402a020c001001a34c47be4031803a007c896401d80260006000801d006234c402b804100da47c403180a9215d000600e8001013e209402b40018136012c0008fd30436029c47b9206800300042ff89d880970c440538031013a1dbc3f880d505060a3c02f8015802a026a00ec01f23ea480c00e80a724420c4409a804a8063007c01891f5240645d4187801d014e488400a804b94e200ec10d85ff1fad00c60df80ad00a200c402684371bf60c7c0254051815a06fc8f7916f0102159405e80511fa502f600f82b10002111c1d98f6b1cb20a5c102825f181102b605691ff23de45bc0408565013a02ec53880c7018a1e9c971821b09a602ce09588a7016502b60df8031009a45b4053808122f2027409a876f007603542ff8fc080630c4c2b2808d0f4a4bec0968e99020200c204fc56100ad026e56b803a8127158404940979d363f02047cf7122ee0216005809a81030c4418a916e80f700b4903407781a60272029c0a700a501ce01691fe80cf00b48d8406389a601da02fcfdb010e42ea000c00100bd006e000801a80bb000404f40598002023a01ec00300ad00de000807a800f0004003400b81ce000602e80730002015c56b80968003016401b84a9000201740404001801601cc000806d1c95002e02e806300163daa01bc01f00e600dc05e805d0236007490780ad010900de01b803c806b00d49b6403780ba00dc85b403d817a00f4001811b241e000c033805700e247d201ec0bd007a03d2005c00b00e500f6053803c806f00dc05ed20300bb004c0394037851e00dc3d991f4806f0a3c03982bb00b900a61878029006d01ce03980bd005a449a05ec07301b6016405e40db80ce037436e811b01b5037656b817a81b7007c89d40818102480a061c44d0185014610d8a70804f009c0284093804e024a06cc0272591035e013832c81ab009c60f407d804e01f2057c027015d034e01380d6816f009c05b40d1804e1952066c0270c4103260138e56818f009c98c405d804e0172062c02725ed030e01392ca8183009c96e40bb804e4a5a05ac0271aa902ce01387308163009c39940ab804e084a050c0272585008689180a100ae008451a40a38ac2388c03f40a195ae264204ec02710cd026e004803a812f003c01d4085801e004c01d4083804e217a01dc0d9004e4a5c94d92dd258200ec08780970082406c81a8d55206d00ee01392972536020c81c8085008200ec80d9035018a3ea2041c1110106005c8224097810a01b481c409198820232042c0270c1e021400f903d0122005c5314091a5f62044422408d804e183a042d045010740dc018801f207a029c683904080ef009c4264075804e02ea034d293004f009c03480738062445a013c00b004d01a6006802680cb020c8dd4027804e019400980a71fe9009e31e802700cb01a431f8065004a3db2032c0a700c901a603280a70c7647ca032c06500d247e431b91f300e60c248f8407380e647e431b91f30dba0234353406980ca18e431f9219003e488403492110dba023431c943280d318e431f8309243101967b486391ee5016e048802d8c7a00b2018c03100b6440c02c911b014e448488a83b31f760334032405b8062007c88e805b22364454030c03725624bec034405b8062029c890810b222a363c8774031a22a0184018911b00b63cf4004806595ae4022018c0612232007c88e80630c7e3cf4018912309a201947dd8075288500c6031801f223a0c44018842500ee3eea018c56100624e8483d4061a206018479e801f223a446436e91150622) (q (ReplayFast.packedGroup 4 0x12004c00907260032004c00d000e005c002400780560032002c00f00b6001c00280a700c9001e00f8005011a4bec8df91b700ae01e48814005801a0014001806f15ae029c01d800300b2004c00d9448800b00340378003007a00143f6800f00c2003c00f8003008601bc7b79203216e0024003803b26d2002c0149174800b003c006803d00de000c010800507920f3472c83d909960054008920501b2023a008c003004239641e483d9079a132c00a8011001e000c0378f77007a482c06c808522f9005600f8003244a487c008c0d102520332002c421007a030c00683d307b21084002801f07a60f641eb850b072610840018021007a020c3e98561244a187c90f4005803e003c1c98003004202ec04e929b0fe2004401d800b006e001400a9203016a45d200ac00f000602ec3be803d0fa60e4c0378d510aaa45f471d917722de3d3c01380cd00d607bc00c81f1060e0c04089804e802300f4001800f003e2b4c2478451244100360068011001e000c00a80570046003c00e8072804701ac8ff4015801e000c8ff801d014e0054908401d8622003a00dc00f047a00247bb80b91e9d004e00f803880230034009801f0006480c007801f0006004401e80bb01824a6c96080b500b245d2009c00d002200f4009800f011a4bec05d87a10006) (ReplayFast.packedGroup 2 0x3000a0004007809d0f96001c05b800903820154050400980060004002800f016e076413f8bfa800f00040018077001d0016000802d001d00060008003801e003400380030012011401e4003803e001c001911d003e00340038003006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41449 : (runProg 6 (evenMask 217) (s41449,get4 s41449 0) p41449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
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
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h61 h66 h75 h83 h85 h89 h99 h114 h115 h117 h118 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41449 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3616,Z7049,(R u65 Z28 65)⟩,⟨(R Z1036 u83 83),Z4658,(R (R Z7580 u83 83) u89 89),(R Z1036 u83 83)⟩,⟨Z1864,Z5357,Z1864,Z1864⟩,⟨(R u112 Z2480 112),Z6207,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u3 Z319 3),Z3848,(R Z7178 u75 75),(R u3 Z319 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4906,Z7813,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5540,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2866 u54 54),(R (R Z6402 u83 83) u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u3 Z530 3),Z4106,(R Z7305 u75 75),(R u3 Z530 3)⟩,⟨Z1471,Z5072,Z1471,Z1471⟩,⟨Z2184,Z5743,Z2184,Z2184⟩,⟨Z3081,Z6692,Z3081,Z3081⟩⟩,⟨⟨Z724,Z4382,(R Z7424 u85 85),Z724⟩,⟨(R u32 Z1630 32),Z5198,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2347 u125 125),Z6035,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3392,(R Z6823 u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z160,Z3665,Z7072,Z160⟩,⟨(R Z1121 u54 54),Z4722,(R Z7614 u83 83),(R Z1121 u54 54)⟩,⟨Z1924,Z5416,Z1924,Z1924⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6248 u75 75) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z352 u67 67),Z3871,(R Z7203 u85 85),(R Z352 u67 67)⟩,⟨Z1333,Z4932,Z1333,Z1333⟩,⟨(R u112 Z2073 112),Z5583,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6452 u85 85) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z4170,(R (R Z7328 u75 75) u83 83),Z618⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5101,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u99 Z2229 99),Z5810,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u61 Z3113 61),Z6742,(R u61 Z3113 61),(R u61 Z3113 61)⟩⟩,⟨⟨(R Z771 u75 75),Z4446,Z7461,(R Z771 u75 75)⟩,⟨(R u96 Z1649 96),Z5231,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),Z6076,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3445,Z6871,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3708,(R Z7103 u83 83),(R u65 Z238 65)⟩,⟨Z1173,Z4770,(R Z7649 u85 85),Z1173⟩,⟨(R u118 Z1966 118),Z5459,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2774 118),(R Z6304 u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z405,Z3974,(R (R Z7227 u85 85) u89 89),Z405⟩,⟨Z1380,Z4971,Z1380,Z1380⟩,⟨(R Z2130 u97 97),Z5637,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3005,(R Z6504 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z656,Z4242,(R (R Z7351 u75 75) u89 89),Z656⟩,⟨(R u96 Z1549 96),Z5139,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z5870,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3204 118),(R (R Z6768 u75 75) u89 89),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z894,Z4510,(R (R Z7501 u85 85) u89 89),Z894⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5266,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6126 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3491,(R Z6933 u83 83),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z287,Z3769,Z7130,Z287⟩,⟨(R u32 Z1216 32),Z4827,(R Z7710 u89 89),(R u32 Z1216 32)⟩,⟨(R u99 Z2009 99),Z5510,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2807,(R Z6350 u83 83),Z2807,Z2807⟩⟩,⟨⟨Z495,Z4042,Z7269,Z495⟩,⟨(R u32 Z1426 32),Z5046,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2165,Z5697,Z2165,Z2165⟩,⟨Z3041,Z6560,Z3041,Z3041⟩⟩,⟨⟨Z693,Z4306,(R Z7399 u85 85),Z693⟩,⟨(R u32 Z1581 32),Z5171,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u61 Z2312 61),(R Z5978 u83 83),(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6800,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z991,Z4578,Z7539,Z991⟩,⟨(R Z1839 u35 35),Z5320,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u48 Z2461 48),Z6180,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3531,(R (R Z6971 u85 85) u89 89),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3620,(R (R Z7055 u75 75) u83 83),(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1040 u83 83),Z4674,(R (R Z7585 u83 83) u89 89),(R Z1040 u83 83)⟩,⟨(R Z1892 u33 33),Z5368,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u112 Z2484 112),Z6221,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z330,Z3855,(R Z7185 u75 75),Z330⟩,⟨Z1312,Z4912,Z1312,Z1312⟩,⟨(R u48 Z2044 48),Z5549,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2872,(R Z6409 u83 83),Z2872,Z2872⟩⟩,⟨⟨Z567,Z4122,(R Z7312 u75 75),Z567⟩,⟨(R u61 Z1479 61),Z5079,(R u61 Z1479 61),(R u61 Z1479 61)⟩,⟨Z2188,Z5748,Z2188,Z2188⟩,⟨Z3092,(R Z6718 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z738,Z4398,(R Z7431 u85 85),Z738⟩,⟨(R u32 Z1636 32),Z5211,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z6042,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,(R Z6832 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z186,Z3672,Z7079,Z186⟩,⟨(R u118 Z1139 118),Z4734,(R Z7621 u83 83),(R u118 Z1139 118)⟩,⟨Z1946,Z5432,Z1946,Z1946⟩,⟨Z2674,(R Z6268 u75 75),Z2674,Z2674⟩⟩,⟨⟨Z377,Z3875,Z7208,Z377⟩,⟨(R Z1354 u89 89),Z4937,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2083,Z5587,Z2083,Z2083⟩,⟨Z2979,(R Z6466 u85 85),Z2979,Z2979⟩⟩,⟨⟨Z634,Z4190,(R (R Z7333 u75 75) u85 85),Z634⟩,⟨(R u32 Z1521 32),Z5116,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z5837,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u61 Z3120 61),Z6750,(R u61 Z3120 61),(R u61 Z3120 61)⟩⟩,⟨⟨(R Z775 u75 75),Z4462,Z7471,(R Z775 u75 75)⟩,⟨(R u96 Z1653 96),Z5241,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),Z6102,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R Z6888 u83 83),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z262,Z3719,(R Z7108 u85 85),Z262⟩,⟨(R (R Z1196 u83 83) u85 85),Z4775,(R Z7665 u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u118 Z1970 118),Z5476,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6310,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z3994,(R Z7234 u85 85),(R (R Z455 u75 75) u89 89)⟩,⟨(R (R Z1408 u83 83) u89 89),Z4985,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R Z2135 u97 97),Z5652,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6512 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z666,Z4258,(R Z7360 u75 75),Z666⟩,⟨(R u96 Z1559 96),Z5143,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),Z5879,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3236,(R Z6775 u75 75),Z3236,Z3236⟩⟩,⟨⟨Z920,Z4526,(R Z7506 u85 85),Z920⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5287,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2430 112),Z6132,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3500,Z6939,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3794,Z7149,(R Z294 u66 66)⟩,⟨(R u96 Z1229 96),Z4852,(R Z7716 u89 89),(R u96 Z1229 96)⟩,⟨(R u99 Z2015 99),Z5522,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2823,(R Z6356 u85 85),Z2823,Z2823⟩⟩,⟨⟨Z504,Z4058,Z7280,Z504⟩,⟨(R u96 Z1440 96),Z5057,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2169,Z5702,Z2169,Z2169⟩,⟨(R Z3049 u115 115),Z6608,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z702,Z4322,Z7404,Z702⟩,⟨(R u96 Z1601 96),Z5177,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2326,Z5998,Z2326,Z2326⟩,⟨Z3318,(R (R Z6806 u83 83) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z999,Z4594,Z7549,Z999⟩,⟨(R u99 Z1845 99),Z5332,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u48 Z2465 48),(R Z6184 u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3553,(R Z6984 u89 89),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3639,(R Z7060 u75 75),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z1065 u5 5) u17 17),Z4690,(R Z7593 u83 83),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1899,Z5385,Z1899,Z1899⟩,⟨(R u113 Z2519 113),Z6228,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3861,(R Z7190 u85 85),Z340⟩,⟨Z1316,Z4921,Z1316,Z1316⟩,⟨(R u48 Z2050 48),Z5565,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),(R Z6420 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z591,Z4138,(R Z7317 u75 75),Z591⟩,⟨(R u61 Z1484 61),Z5087,(R u61 Z1484 61),(R u61 Z1484 61)⟩,⟨Z2208,Z5752,Z2208,Z2208⟩,⟨Z3099,Z6725,Z3099,Z3099⟩⟩,⟨⟨Z742,Z4414,(R Z7437 u89 89),Z742⟩,⟨(R u32 Z1640 32),Z5215,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2361 48),(R Z6050 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3418,(R Z6837 u89 89),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3680,Z7089,(R (R Z190 u66 66) u67 67)⟩,⟨Z1148,Z4743,(R (R Z7633 u85 85) u89 89),Z1148⟩,⟨(R u118 Z1953 118),Z5440,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6284 u75 75),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z383,Z3879,(R (R Z7216 u83 83) u89 89),Z383⟩,⟨(R Z1358 u89 89),Z4945,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5601,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R Z6478 u85 85),Z2988,Z2988⟩⟩,⟨⟨Z646,Z4206,(R (R Z7339 u75 75) u85 85),Z646⟩,⟨(R u32 Z1531 32),Z5122,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z5859,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u61 (R Z3130 u57 57) 61),Z6757,(R u61 (R Z3130 u57 57) 61),(R u61 (R Z3130 u57 57) 61)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4478,(R (R Z7490 u83 83) u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z5258,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),Z6110,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3456,Z6903,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3759,(R Z7115 u85 85),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4782,(R Z7690 u89 89),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1993,Z5492,Z1993,Z1993⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6324,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z475,Z4010,(R Z7241 u89 89),Z475⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z4996,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2144,Z5668,Z2144,Z2144⟩,⟨Z3026,(R Z6524 u89 89),Z3026,Z3026⟩⟩,⟨⟨Z670,Z4274,(R Z7375 u75 75),Z670⟩,⟨(R u32 Z1573 32),Z5147,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2292,Z5943,Z2292,Z2292⟩,⟨(R Z3260 u125 125),(R Z6781 u85 85),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4542,(R Z7514 u89 89),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5304,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2434 112),Z6148,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3514,(R (R Z6959 u83 83) u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3827,Z7156,(R Z299 u66 66)⟩,⟨(R u96 Z1238 96),Z4857,(R Z7728 u89 89),(R u96 Z1238 96)⟩,⟨Z2019,Z5530,Z2019,Z2019⟩,⟨(R (R Z2836 u115 115) u117 117),Z6372,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R Z510 u66 66),Z4074,(R (R Z7295 u75 75) u85 85),(R Z510 u66 66)⟩,⟨(R u96 Z1450 96),Z5062,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2176,Z5712,Z2176,Z2176⟩,⟨Z3054,Z6632,Z3054,Z3054⟩⟩,⟨⟨Z706,Z4342,(R Z7413 u83 83),Z706⟩,⟨(R u96 Z1605 96),Z5185,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2334,Z6016,Z2334,Z2334⟩,⟨Z3331,(R Z6812 u83 83),Z3331,Z3331⟩⟩,⟨⟨Z1009,Z4614,(R (R Z7568 u83 83) u85 85),Z1009⟩,⟨(R u99 Z1850 99),Z5340,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u112 Z2472 112),(R Z6192 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3561,Z7014,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z3656,(R Z7066 u75 75),(R u3 Z147 3)⟩,⟨Z1096,Z4706,(R Z7608 u83 83),Z1096⟩,⟨(R Z1919 u97 97),Z5402,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2646,(R (R Z6242 u75 75) u83 83),Z2646,Z2646⟩⟩,⟨⟨(R Z347 u67 67),Z3866,Z7195,(R Z347 u67 67)⟩,⟨Z1325,Z4926,Z1325,Z1325⟩,⟨(R u112 Z2065 112),Z5579,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,(R Z6436 u83 83),Z2958,Z2958⟩⟩,⟨⟨(R Z613 u75 75),Z4154,(R (R Z7322 u75 75) u83 83),(R Z613 u75 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5095,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2218,Z5800,Z2218,Z2218⟩,⟨Z3104,(R Z6735 u83 83),Z3104,Z3104⟩⟩,⟨⟨Z749,Z4430,(R Z7442 u89 89),Z749⟩,⟨(R u96 Z1645 96),Z5225,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),(R Z6058 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,Z6863,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3701,(R Z7097 u83 83),(R u65 Z225 65)⟩,⟨Z1160,Z4763,(R (R Z7639 u85 85) u89 89),Z1160⟩,⟨Z1957,Z5447,Z1957,Z1957⟩,⟨(R u49 Z2694 49),(R Z6298 u83 83),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z391,Z3883,(R Z7221 u83 83),Z391⟩,⟨Z1371,Z4959,Z1371,Z1371⟩,⟨Z2113,Z5619,Z2113,Z2113⟩,⟨(R Z2996 u114 114),(R Z6488 u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z651,Z4222,(R (R Z7345 u75 75) u89 89),Z651⟩,⟨(R u32 Z1535 32),Z5131,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z5865,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u61 Z3165 61),(R Z6764 u75 75),(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4494,(R Z7495 u83 83),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5262,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R Z6118 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3464,(R Z6917 u75 75),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z277,Z3763,(R Z7121 u89 89),Z277⟩,⟨(R u32 Z1209 32),Z4807,(R Z7705 u89 89),(R u32 Z1209 32)⟩,⟨(R Z2002 u35 35),Z5502,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2795,Z6336,Z2795,Z2795⟩⟩,⟨⟨Z486,Z4026,(R Z7246 u89 89),Z486⟩,⟨(R u32 Z1419 32),Z5010,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2156,Z5674,Z2156,Z2156⟩,⟨Z3032,Z6548,Z3032,Z3032⟩⟩,⟨⟨Z678,Z4290,(R Z7386 u75 75),Z678⟩,⟨(R u32 Z1577 32),Z5160,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2304,Z5964,Z2304,Z2304⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6794 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u3 Z953 3),Z4558,(R Z7520 u89 89),(R u3 Z953 3)⟩,⟨Z1818,Z5312,Z1818,Z1818⟩,⟨(R u48 Z2456 48),Z6164,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3522,(R Z6965 u83 83),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z309,Z3831,(R Z7174 u75 75),Z309⟩,⟨(R u96 Z1245 96),Z4902,Z7750,(R u96 Z1245 96)⟩,⟨Z2023,Z5535,Z2023,Z2023⟩,⟨(R Z2861 u54 54),Z6388,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z519,Z4090,(R Z7300 u75 75),Z519⟩,⟨(R u96 Z1457 96),Z5068,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2180,Z5728,Z2180,Z2180⟩,⟨Z3075,Z6644,Z3075,Z3075⟩⟩,⟨⟨Z719,Z4362,(R Z7419 u83 83),Z719⟩,⟨Z1624,Z5192,Z1624,Z1624⟩,⟨Z2343,Z6029,Z2343,Z2343⟩,⟨Z3339,(R (R Z6818 u85 85) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z1027,Z4642,(R (R Z7574 u83 83) u85 85),Z1027⟩,⟨(R u99 Z1854 99),Z5351,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u112 Z2476 112),Z6202,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3591,(R Z7041 u85 85),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3617,Z7050,(R u65 Z29 65)⟩,⟨(R Z1037 u83 83),Z4662,(R (R Z7581 u83 83) u89 89),(R Z1037 u83 83)⟩,⟨Z1870,Z5359,Z1870,Z1870⟩,⟨(R u112 Z2481 112),Z6208,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z320,Z3850,(R Z7180 u75 75),Z320⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4907,Z7837,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5541,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2867 118),(R (R Z6403 u83 83) u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z531,Z4110,(R (R Z7307 u75 75) u83 83),Z531⟩,⟨(R u61 Z1475 61),Z5073,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨Z2185,Z5744,Z2185,Z2185⟩,⟨Z3082,Z6696,Z3082,Z3082⟩⟩,⟨⟨Z735,Z4386,(R Z7426 u85 85),Z735⟩,⟨(R u32 Z1632 32),Z5202,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2348,Z6036,Z2348,Z2348⟩,⟨Z3393,(R Z6826 u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z161,Z3666,Z7074,Z161⟩,⟨(R u118 Z1134 118),Z4726,(R Z7615 u83 83),(R u118 Z1134 118)⟩,⟨Z1925,Z5417,Z1925,Z1925⟩,⟨Z2671,(R (R Z6252 u75 75) u89 89),Z2671,Z2671⟩⟩,⟨⟨Z353,Z3872,(R Z7204 u89 89),Z353⟩,⟨Z1349,Z4934,Z1349,Z1349⟩,⟨(R u112 Z2074 112),Z5584,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6454 u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z4174,(R (R Z7329 u75 75) u83 83),Z621⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5104,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u99 Z2232 99),Z5816,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u61 Z3114 61),Z6744,(R u61 Z3114 61),(R u61 Z3114 61)⟩⟩,⟨⟨(R Z772 u75 75),Z4450,Z7464,(R Z772 u75 75)⟩,⟨(R u96 Z1650 96),Z5235,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),Z6088,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3446,Z6872,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3710,(R Z7104 u83 83),(R Z244 u85 85)⟩,⟨Z1184,Z4771,(R Z7660 u85 85),Z1184⟩,⟨(R u118 Z1967 118),Z5463,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2775 118),(R Z6306 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3982,(R Z7228 u85 85),(R u65 Z437 65)⟩,⟨Z1383,Z4979,Z1383,Z1383⟩,⟨(R Z2131 u97 97),Z5642,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3006,(R Z6505 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z657,Z4246,(R Z7354 u75 75),Z657⟩,⟨(R u96 Z1556 96),Z5140,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z5871,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3207 u125 125),(R Z6771 u75 75),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4514,(R Z7502 u85 85),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5267,Z1749,Z1749⟩,⟨(R u48 Z2411 48),(R Z6128 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3493,(R Z6934 u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z288,Z3771,Z7133,Z288⟩,⟨(R u32 Z1218 32),Z4838,(R Z7712 u89 89),(R u32 Z1218 32)⟩,⟨(R u99 Z2010 99),Z5517,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R Z2813 u51 51),(R Z6351 u83 83),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z497,Z4046,Z7272,Z497⟩,⟨(R u32 Z1430 32),Z5053,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2166,Z5699,Z2166,Z2166⟩,⟨Z3044,Z6564,Z3044,Z3044⟩⟩,⟨⟨Z694,Z4310,(R Z7400 u89 89),Z694⟩,⟨(R u32 Z1582 32),Z5172,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,(R Z5980 u83 83),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6802,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z992,Z4582,Z7542,Z992⟩,⟨(R Z1842 u35 35),Z5321,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u48 Z2462 48),(R Z6181 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3533,(R Z6975 u85 85),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3632,(R (R Z7056 u75 75) u85 85),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1041,Z4678,(R (R Z7586 u83 83) u89 89),Z1041⟩,⟨(R (R Z1894 u5 5) u33 33),Z5372,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2485 112),Z6222,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z334,Z3858,(R Z7186 u75 75),Z334⟩,⟨Z1313,Z4914,Z1313,Z1313⟩,⟨(R u48 Z2045 48),Z5550,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2878 118),(R Z6410 u83 83),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z586,Z4126,(R Z7313 u75 75),Z586⟩,⟨(R u61 Z1481 61),Z5081,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨Z3093,(R Z6719 u85 85),Z3093,Z3093⟩⟩,⟨⟨Z739,Z4402,(R Z7432 u85 85),Z739⟩,⟨(R u32 Z1637 32),Z5212,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2352 48),Z6044,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3399,(R Z6833 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z187,Z3674,(R Z7082 u83 83),Z187⟩,⟨(R u118 Z1140 118),Z4736,(R Z7627 u83 83),(R u118 Z1140 118)⟩,⟨(R Z1948 u54 54),Z5434,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6272 u75 75),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z378,Z3876,Z7209,Z378⟩,⟨(R Z1355 u89 89),Z4939,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2084,Z5589,Z2084,Z2084⟩,⟨Z2982,(R Z6468 u85 85),Z2982,Z2982⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4194,(R (R Z7335 u75 75) u85 85),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5118,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z5849,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u61 Z3121 61),(R Z6751 u83 83),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z777,Z4466,Z7477,Z777⟩,⟨(R u96 Z1654 96),Z5242,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),Z6104,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,(R Z6889 u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z263,Z3724,(R Z7110 u85 85),Z263⟩,⟨(R (R Z1197 u83 83) u85 85),Z4777,(R Z7669 u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1972,Z5480,Z1972,Z1972⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6318,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z459,Z3998,(R Z7235 u85 85),Z459⟩,⟨(R (R Z1409 u75 75) u89 89),Z4986,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2136,Z5658,Z2136,Z2136⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6520 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z667,Z4262,(R Z7370 u75 75),Z667⟩,⟨(R u96 Z1560 96),Z5144,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z5882,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3254,(R Z6776 u75 75),Z3254,Z3254⟩⟩,⟨⟨(R Z931 u114 114),Z4530,(R Z7508 u85 85),(R Z931 u114 114)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5293,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2431 112),Z6138,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3506,(R Z6946 u83 83),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3821,Z7150,(R Z295 u66 66)⟩,⟨(R u96 Z1232 96),Z4853,(R Z7719 u89 89),(R u96 Z1232 96)⟩,⟨(R u99 Z2016 99),Z5524,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2833,(R Z6357 u89 89),Z2833,Z2833⟩⟩,⟨⟨(R Z506 u66 66),Z4062,Z7290,(R Z506 u66 66)⟩,⟨(R u96 Z1444 96),Z5058,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2170,Z5704,Z2170,Z2170⟩,⟨(R Z3050 u115 115),Z6616,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z703,Z4326,Z7408,Z703⟩,⟨(R u96 Z1602 96),Z5182,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2328,Z6004,Z2328,Z2328⟩,⟨Z3322,(R (R Z6807 u83 83) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z1002,Z4602,Z7553,Z1002⟩,⟨(R u99 Z1846 99),Z5336,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u48 Z2467 48),(R Z6186 u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3557,(R Z6985 u89 89),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3641,(R Z7061 u75 75),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R Z1067 u5 5) u17 17),Z4694,(R Z7594 u83 83),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1901,Z5389,Z1901,Z1901⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z6234 u75 75),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨Z341,Z3862,(R Z7191 u89 89),Z341⟩,⟨Z1317,Z4922,Z1317,Z1317⟩,⟨(R u112 Z2058 112),Z5571,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),(R Z6424 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,Z4142,(R Z7318 u75 75),Z605⟩,⟨(R u61 Z1485 61),Z5089,(R u61 Z1485 61),(R u61 Z1485 61)⟩,⟨Z2212,Z5785,Z2212,Z2212⟩,⟨Z3100,(R Z6732 u75 75),Z3100,Z3100⟩⟩,⟨⟨Z745,Z4418,(R Z7438 u89 89),Z745⟩,⟨(R u32 Z1642 32),Z5217,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R Z6052 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3420,Z6841,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3682,Z7091,(R (R Z191 u66 66) u67 67)⟩,⟨Z1149,Z4751,(R (R Z7635 u85 85) u89 89),Z1149⟩,⟨Z1954,Z5441,Z1954,Z1954⟩,⟨(R Z2679 u115 115),(R Z6288 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z385,Z3880,(R Z7217 u83 83),Z385⟩,⟨Z1359,Z4946,Z1359,Z1359⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5602,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R Z6480 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z647,Z4210,(R (R Z7340 u75 75) u85 85),Z647⟩,⟨(R u32 Z1532 32),Z5126,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z5861,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u61 (R Z3131 u57 57) 61),Z6758,(R u61 (R Z3131 u57 57) 61),(R u61 (R Z3131 u57 57) 61)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4482,(R Z7491 u83 83),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z5259,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),Z6112,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3458,(R Z6904 u83 83),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3760,(R Z7116 u85 85),(R (R Z272 u2 2) u5 5)⟩,⟨Z1201,Z4785,(R Z7691 u89 89),Z1201⟩,⟨Z1997,Z5493,Z1997,Z1997⟩,⟨Z2787,Z6326,Z2787,Z2787⟩⟩,⟨⟨Z478,Z4014,(R Z7242 u89 89),Z478⟩,⟨Z1413,Z5001,Z1413,Z1413⟩,⟨Z2145,Z5669,Z2145,Z2145⟩,⟨Z3028,(R Z6528 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z671,Z4278,(R Z7379 u75 75),Z671⟩,⟨(R u32 Z1574 32),Z5152,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨(R Z3261 u125 125),(R Z6782 u89 89),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z941,Z4546,(R Z7515 u89 89),Z941⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5305,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2435 112),Z6154,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3515,(R (R Z6960 u83 83) u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z300,Z3828,Z7159,Z300⟩,⟨(R u96 Z1241 96),Z4858,(R Z7730 u89 89),(R u96 Z1241 96)⟩,⟨(R u99 Z2020 99),Z5531,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R Z2838 u115 115),Z6373,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z511 u66 66),Z4078,(R (R Z7296 u75 75) u89 89),(R Z511 u66 66)⟩,⟨(R u96 Z1451 96),Z5063,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2177,Z5718,Z2177,Z2177⟩,⟨Z3066,Z6640,Z3066,Z3066⟩⟩,⟨⟨Z715,Z4346,(R Z7415 u83 83),Z715⟩,⟨(R u96 Z1606 96),Z5186,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2336,Z6018,Z2336,Z2336⟩,⟨Z3333,(R Z6814 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z1010,Z4630,(R (R Z7570 u83 83) u85 85),Z1010⟩,⟨(R u99 Z1851 99),Z5343,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u112 Z2473 112),Z6193,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3564,Z7018,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z3658,(R Z7069 u83 83),(R u3 Z151 3)⟩,⟨Z1101,Z4710,(R Z7609 u83 83),Z1101⟩,⟨(R (R Z1920 u97 97) u117 117),Z5407,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2647,(R (R Z6243 u75 75) u83 83),Z2647,Z2647⟩⟩,⟨⟨(R Z348 u67 67),Z3868,Z7198,(R Z348 u67 67)⟩,⟨Z1327,Z4927,Z1327,Z1327⟩,⟨(R u112 Z2067 112),Z5580,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,(R Z6440 u83 83),Z2959,Z2959⟩⟩,⟨⟨(R Z614 u75 75),Z4158,(R (R Z7324 u75 75) u83 83),(R Z614 u75 75)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5096,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u99 Z2223 99),Z5801,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u61 Z3107 61),(R Z6736 u85 85),(R u61 Z3107 61),(R u61 Z3107 61)⟩⟩,⟨⟨Z764,Z4434,Z7445,Z764⟩,⟨(R u96 Z1646 96),Z5226,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),Z6061,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,Z6866,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3703,(R Z7099 u83 83),(R u65 Z227 65)⟩,⟨Z1161,Z4767,(R (R Z7640 u85 85) u89 89),Z1161⟩,⟨(R u118 Z1958 118),Z5448,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u61 (R u49 Z2698 49) 61),(R Z6299 u83 83),(R u61 (R u49 Z2698 49) 61),(R u61 (R u49 Z2698 49) 61)⟩⟩,⟨⟨Z401,Z3884,(R Z7223 u83 83),Z401⟩,⟨Z1374,Z4960,Z1374,Z1374⟩,⟨Z2116,Z5624,Z2116,Z2116⟩,⟨(R Z2997 u114 114),(R Z6494 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z652,Z4226,(R (R Z7346 u75 75) u89 89),Z652⟩,⟨(R u96 Z1546 96),Z5133,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z5866,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3184 u54 54),(R Z6765 u75 75),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4498,(R Z7497 u83 83),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5263,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2407 48),(R Z6120 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,(R (R Z6919 u75 75) u83 83),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z281,Z3764,(R Z7124 u89 89),Z281⟩,⟨(R u32 Z1210 32),Z4812,(R Z7706 u89 89),(R u32 Z1210 32)⟩,⟨(R u99 Z2004 99),Z5505,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2796,Z6338,Z2796,Z2796⟩⟩,⟨⟨Z488,Z4030,Z7255,Z488⟩,⟨(R u32 Z1420 32),Z5011,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2159,Z5675,Z2159,Z2159⟩,⟨Z3035,Z6556,Z3035,Z3035⟩⟩,⟨⟨Z679,Z4294,(R Z7393 u75 75),Z679⟩,⟨(R u32 Z1578 32),Z5163,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2306,(R Z5966 u75 75),Z2306,Z2306⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6795 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4562,Z7523,(R (R Z958 u17 17) u51 51)⟩,⟨Z1831,Z5314,Z1831,Z1831⟩,⟨(R u48 Z2457 48),(R Z6172 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3524,(R Z6967 u83 83),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z310,Z3832,(R (R Z7175 u75 75) u83 83),Z310⟩,⟨(R u96 Z1247 96),Z4903,Z7763,(R u96 Z1247 96)⟩,⟨Z2027,Z5537,Z2027,Z2027⟩,⟨(R Z2862 u54 54),Z6390,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R u3 Z520 3),Z4094,(R Z7301 u75 75),(R u3 Z520 3)⟩,⟨(R u96 Z1458 96),Z5069,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2181,Z5731,Z2181,Z2181⟩,⟨Z3077,Z6660,Z3077,Z3077⟩⟩,⟨⟨Z720,Z4370,(R Z7420 u83 83),Z720⟩,⟨(R u32 Z1627 32),Z5193,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2344 u125 125),Z6030,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,(R Z6819 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z1031,Z4646,(R (R Z7575 u83 83) u85 85),Z1031⟩,⟨Z1856,Z5353,Z1856,Z1856⟩,⟨(R u112 Z2477 112),Z6204,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3613,(R Z7042 u89 89),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R Z7053 u75 75),(R u65 Z31 65)⟩,⟨(R Z1038 u83 83),Z4666,(R (R Z7582 u83 83) u89 89),(R Z1038 u83 83)⟩,⟨Z1871,Z5360,Z1871,Z1871⟩,⟨(R u112 Z2482 112),Z6212,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z328,Z3852,(R Z7181 u75 75),Z328⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4908,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z5547,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2869 118),(R (R Z6404 u83 83) u85 85),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u3 Z532 3),Z4114,(R (R Z7308 u75 75) u85 85),(R u3 Z532 3)⟩,⟨(R u61 Z1476 61),Z5075,(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨Z2186,Z5745,Z2186,Z2186⟩,⟨Z3087,Z6713,Z3087,Z3087⟩⟩,⟨⟨Z736,Z4390,(R Z7427 u85 85),Z736⟩,⟨(R u32 Z1633 32),Z5203,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),(R Z6037 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,(R Z6829 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z184,Z3668,Z7075,Z184⟩,⟨(R u118 Z1137 118),Z4730,(R Z7616 u83 83),(R u118 Z1137 118)⟩,⟨Z1931,Z5423,Z1931,Z1931⟩,⟨Z2672,(R Z6253 u75 75),Z2672,Z2672⟩⟩,⟨⟨Z354,Z3873,Z7205,Z354⟩,⟨Z1350,Z4935,Z1350,Z1350⟩,⟨(R u112 Z2076 112),Z5585,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2973,(R Z6456 u85 85),Z2973,Z2973⟩⟩,⟨⟨Z622,Z4178,(R (R Z7330 u75 75) u83 83),Z622⟩,⟨Z1519,Z5114,Z1519,Z1519⟩,⟨(R Z2238 u75 75),Z5831,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u61 Z3115 61),Z6745,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨(R Z773 u75 75),Z4454,Z7465,(R Z773 u75 75)⟩,⟨(R u96 Z1651 96),Z5236,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),Z6090,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3447,Z6878,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z247,Z3715,(R Z7105 u83 83),Z247⟩,⟨Z1194,Z4773,(R Z7663 u85 85),Z1194⟩,⟨Z1968,Z5474,Z1968,Z1968⟩,⟨(R u118 Z2776 118),(R Z6307 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3986,(R Z7230 u85 85),(R u65 Z441 65)⟩,⟨Z1385,Z4980,Z1385,Z1385⟩,⟨(R Z2133 u97 97),Z5646,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3009,(R Z6506 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z660,Z4250,(R Z7355 u75 75),Z660⟩,⟨(R u96 Z1557 96),Z5141,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z5872,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,(R Z6772 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4518,(R Z7504 u85 85),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5272,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2428 112),Z6129,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3495,(R Z6935 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z289,Z3773,Z7145,Z289⟩,⟨(R u32 Z1219 32),Z4848,(R Z7714 u89 89),(R u32 Z1219 32)⟩,⟨Z2013,Z5520,Z2013,Z2013⟩,⟨Z2821,(R Z6352 u83 83),Z2821,Z2821⟩⟩,⟨⟨Z498,Z4050,Z7274,Z498⟩,⟨(R u32 Z1431 32),Z5055,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2167,Z5700,Z2167,Z2167⟩,⟨(R Z3046 u115 115),Z6604,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z695,Z4314,Z7401,Z695⟩,⟨(R u96 Z1599 96),Z5173,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u61 Z2314 61),(R Z5982 u85 85),(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6803,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z993,Z4586,Z7543,Z993⟩,⟨(R Z1843 u35 35),Z5326,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u48 Z2463 48),(R Z6182 u83 83),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3540,(R Z6979 u85 85),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3635,(R (R Z7057 u75 75) u89 89),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1044,Z4682,(R Z7589 u83 83),Z1044⟩,⟨(R (R Z1896 u5 5) u33 33),Z5383,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2487 112),Z6224,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z335,Z3859,Z7188,Z335⟩,⟨Z1314,Z4916,Z1314,Z1314⟩,⟨(R u48 Z2047 48),Z5563,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2891,(R Z6412 u83 83),Z2891,Z2891⟩⟩,⟨⟨Z588,Z4130,(R Z7314 u75 75),Z588⟩,⟨(R u61 Z1482 61),Z5082,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨Z2201,Z5750,Z2201,Z2201⟩,⟨Z3094,(R Z6720 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z740,Z4406,(R Z7434 u89 89),Z740⟩,⟨(R u32 Z1638 32),Z5213,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2359 48),Z6046,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3412,(R Z6835 u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3675,(R Z7083 u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨(R u118 Z1141 118),Z4737,(R Z7628 u83 83),(R u118 Z1141 118)⟩,⟨(R Z1950 u54 54),Z5436,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6280 u75 75),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z379,Z3877,Z7212,Z379⟩,⟨(R Z1356 u89 89),Z4940,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5592,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2984,(R Z6470 u85 85),Z2984,Z2984⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4198,(R (R Z7336 u75 75) u85 85),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5120,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z5851,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u61 Z3125 61),(R Z6752 u85 85),(R u61 Z3125 61),(R u61 Z3125 61)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4470,Z7484,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z5247,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2399,(R Z6106 u75 75),Z2399,Z2399⟩,⟨Z3454,(R Z6890 u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z267,Z3756,(R Z7111 u85 85),Z267⟩,⟨(R Z1198 u85 85),Z4779,(R Z7670 u85 85),(R Z1198 u85 85)⟩,⟨Z1977,Z5488,Z1977,Z1977⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6320,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z471,Z4002,(R Z7238 u89 89),Z471⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z4990,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2138,Z5661,Z2138,Z2138⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6521 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z668,Z4266,(R Z7373 u75 75),Z668⟩,⟨(R u96 Z1561 96),Z5145,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z5895,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3255,(R Z6777 u75 75),Z3255,Z3255⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4534,(R Z7509 u85 85),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5298,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2432 112),Z6142,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3510,(R Z6948 u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3823,Z7154,(R Z296 u66 66)⟩,⟨(R u96 Z1235 96),Z4854,(R Z7720 u89 89),(R u96 Z1235 96)⟩,⟨Z2017,Z5528,Z2017,Z2017⟩,⟨(R (R Z2834 u115 115) u117 117),Z6361,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R Z507 u66 66),Z4066,(R Z7293 u75 75),(R Z507 u66 66)⟩,⟨(R u96 Z1445 96),Z5059,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2171,Z5706,Z2171,Z2171⟩,⟨(R Z3051 u115 115),Z6617,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z704,Z4334,(R (R Z7411 u83 83) u85 85),Z704⟩,⟨(R u96 Z1603 96),Z5183,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2330,Z6008,Z2330,Z2330⟩,⟨Z3326,(R Z6810 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z1005,Z4606,Z7555,Z1005⟩,⟨(R u99 Z1847 99),Z5337,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u48 Z2469 48),(R Z6188 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3559,(R Z6986 u89 89),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3653,(R Z7064 u75 75),Z141⟩,⟨(R (R Z1068 u5 5) u17 17),Z4698,(R Z7595 u83 83),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1906,Z5397,Z1906,Z1906⟩,⟨Z2628,(R Z6236 u75 75),Z2628,Z2628⟩⟩,⟨⟨Z342,Z3863,Z7192,Z342⟩,⟨Z1322,Z4923,Z1322,Z1322⟩,⟨(R u112 Z2061 112),Z5577,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2942 u89 89) u125 125),(R Z6428 u83 83),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨Z606,Z4146,(R (R (R Z7320 u75 75) u83 83) u85 85),Z606⟩,⟨(R u61 Z1486 61),Z5091,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R Z2214 u35 35),Z5788,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3101,Z6733,Z3101,Z3101⟩⟩,⟨⟨Z747,Z4422,(R Z7440 u89 89),Z747⟩,⟨(R u96 Z1643 96),Z5218,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),(R Z6054 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,Z6845,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3684,(R (R Z7095 u83 83) u85 85),(R Z192 u67 67)⟩,⟨Z1152,Z4757,(R (R Z7636 u85 85) u89 89),Z1152⟩,⟨Z1955,Z5442,Z1955,Z1955⟩,⟨(R u61 (R u49 Z2692 49) 61),Z6293,(R u61 (R u49 Z2692 49) 61),(R u61 (R u49 Z2692 49) 61)⟩⟩,⟨⟨Z386,Z3881,(R Z7219 u83 83),Z386⟩,⟨Z1360,Z4951,Z1360,Z1360⟩,⟨Z2110,Z5603,Z2110,Z2110⟩,⟨(R Z2993 u114 114),(R Z6482 u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z648,Z4214,(R (R Z7341 u75 75) u85 85),Z648⟩,⟨(R u32 Z1533 32),Z5127,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z5862,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,Z6761,Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4486,(R Z7493 u83 83),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z5260,Z1712,Z1712⟩,⟨(R u48 Z2404 48),Z6113,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,(R Z6905 u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z275,Z3761,(R Z7118 u89 89),Z275⟩,⟨(R u32 Z1203 32),Z4798,(R Z7693 u89 89),(R u32 Z1203 32)⟩,⟨(R Z1999 u35 35),Z5494,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2789,Z6328,Z2789,Z2789⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4018,(R Z7244 u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1414 32),Z5003,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2146,Z5671,Z2146,Z2146⟩,⟨Z3029,Z6541,Z3029,Z3029⟩⟩,⟨⟨Z676,Z4282,(R Z7380 u75 75),Z676⟩,⟨(R u32 Z1575 32),Z5158,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2300,Z5956,Z2300,Z2300⟩,⟨Z3262,Z6787,Z3262,Z3262⟩⟩,⟨⟨(R u3 Z942 3),Z4550,(R Z7516 u89 89),(R u3 Z942 3)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5306,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2436 112),Z6156,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3517,(R Z6963 u83 83),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3829,Z7167,(R u3 Z305 3)⟩,⟨(R u96 Z1242 96),Z4875,Z7741,(R u96 Z1242 96)⟩,⟨(R u99 Z2021 99),Z5532,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6380,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u3 Z517 3),Z4082,(R Z7297 u75 75),(R u3 Z517 3)⟩,⟨(R u96 Z1452 96),Z5065,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2178,Z5720,Z2178,Z2178⟩,⟨Z3067,Z6641,Z3067,Z3067⟩⟩,⟨⟨Z716,Z4350,(R Z7416 u83 83),Z716⟩,⟨(R u96 Z1607 96),Z5189,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2339,Z6020,Z2339,Z2339⟩,⟨Z3335,(R Z6815 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z1014,Z4634,(R (R Z7571 u83 83) u85 85),Z1014⟩,⟨(R u99 Z1852 99),Z5345,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u112 Z2474 112),Z6194,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3566,(R Z7037 u75 75),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3660,(R Z7070 u85 85),Z158⟩,⟨Z1103,Z4714,(R Z7610 u83 83),Z1103⟩,⟨(R (R Z1922 u97 97) u117 117),Z5411,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2648,(R (R Z6244 u75 75) u83 83),Z2648,Z2648⟩⟩,⟨⟨(R Z349 u67 67),Z3869,Z7199,(R Z349 u67 67)⟩,⟨Z1328,Z4928,Z1328,Z1328⟩,⟨(R u112 Z2070 112),Z5581,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,(R Z6444 u83 83),Z2962,Z2962⟩⟩,⟨⟨(R Z616 u75 75),Z4162,(R (R Z7325 u75 75) u83 83),(R Z616 u75 75)⟩,⟨(R (R Z1515 u89 89) u125 125),Z5097,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u99 Z2226 99),Z5802,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u61 Z3108 61),(R Z6737 u89 89),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z765,Z4438,Z7446,Z765⟩,⟨(R u96 Z1647 96),Z5228,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),Z6062,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z6867,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3704,(R Z7100 u83 83),(R u65 Z231 65)⟩,⟨Z1164,Z4768,(R Z7645 u85 85),Z1164⟩,⟨(R u118 Z1960 118),Z5449,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u61 (R u49 Z2699 49) 61),(R Z6300 u83 83),(R u61 (R u49 Z2699 49) 61),(R u61 (R u49 Z2699 49) 61)⟩⟩,⟨⟨Z403,Z3885,(R Z7224 u83 83),Z403⟩,⟨Z1375,Z4961,Z1375,Z1375⟩,⟨Z2122,Z5633,Z2122,Z2122⟩,⟨(R Z2998 u114 114),(R Z6496 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z653,Z4230,(R (R Z7349 u75 75) u89 89),Z653⟩,⟨(R u96 Z1547 96),Z5137,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z5867,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u118 Z3201 118),(R (R Z6766 u75 75) u83 83),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4502,(R Z7498 u83 83),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5264,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R Z6122 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,(R (R Z6920 u75 75) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z282,Z3765,(R Z7125 u89 89),Z282⟩,⟨(R u32 Z1212 32),Z4819,(R Z7708 u89 89),(R u32 Z1212 32)⟩,⟨Z2006,Z5506,Z2006,Z2006⟩,⟨Z2797,Z6340,Z2797,Z2797⟩⟩,⟨⟨Z489,Z4034,Z7265,Z489⟩,⟨(R u32 Z1424 32),Z5022,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2162,Z5683,Z2162,Z2162⟩,⟨Z3037,Z6557,Z3037,Z3037⟩⟩,⟨⟨Z680,Z4298,(R Z7395 u75 75),Z680⟩,⟨(R u32 Z1579 32),Z5164,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2310,(R Z5968 u75 75),Z2310,Z2310⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6798,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z989,Z4570,Z7524,Z989⟩,⟨Z1833,Z5315,Z1833,Z1833⟩,⟨(R u48 Z2458 48),Z6174,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3525,(R Z6968 u83 83),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z3842,(R (R Z7176 u75 75) u85 85),(R u3 Z317 3)⟩,⟨Z1250,Z4904,Z7800,Z1250⟩,⟨Z2030,Z5538,Z2030,Z2030⟩,⟨(R Z2864 u54 54),Z6392,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z522,Z4098,(R Z7303 u75 75),Z522⟩,⟨Z1463,Z5070,Z1463,Z1463⟩,⟨Z2182,Z5733,Z2182,Z2182⟩,⟨Z3078,Z6664,Z3078,Z3078⟩⟩,⟨⟨Z721,Z4374,(R Z7421 u83 83),Z721⟩,⟨(R u32 Z1628 32),Z5196,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2345 u125 125),Z6032,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,(R Z6821 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z1034,Z4650,(R (R Z7576 u83 83) u85 85),Z1034⟩,⟨Z1859,Z5354,Z1859,Z1859⟩,⟨(R u112 Z2478 112),Z6205,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3614,Z7045,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3619,(R Z7054 u75 75),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R Z1039 u83 83),Z4670,(R (R Z7584 u83 83) u89 89),(R Z1039 u83 83)⟩,⟨Z1873,Z5362,Z1873,Z1873⟩,⟨(R u112 Z2483 112),Z6220,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z329,Z3854,(R Z7184 u75 75),Z329⟩,⟨Z1307,Z4910,Z1307,Z1307⟩,⟨(R u48 Z2041 48),Z5548,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2870 118),(R (R Z6408 u83 83) u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z565,Z4118,(R (R Z7309 u75 75) u89 89),Z565⟩,⟨Z1477,Z5077,Z1477,Z1477⟩,⟨Z2187,Z5746,Z2187,Z2187⟩,⟨Z3088,Z6717,Z3088,Z3088⟩⟩,⟨⟨Z737,Z4394,(R Z7430 u85 85),Z737⟩,⟨(R u32 Z1634 32),Z5208,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2350 48),(R Z6040 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,(R Z6831 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z185,Z3670,Z7078,Z185⟩,⟨Z1138,Z4733,(R Z7619 u83 83),Z1138⟩,⟨Z1933,Z5431,Z1933,Z1933⟩,⟨Z2673,(R Z6262 u75 75),Z2673,Z2673⟩⟩,⟨⟨Z366,Z3874,Z7207,Z366⟩,⟨Z1353,Z4936,Z1353,Z1353⟩,⟨Z2079,Z5586,Z2079,Z2079⟩,⟨Z2978,(R Z6464 u85 85),Z2978,Z2978⟩⟩,⟨⟨Z628,Z4182,(R (R (R Z7332 u75 75) u85 85) u89 89),Z628⟩,⟨(R u32 Z1520 32),Z5115,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,Z5834,Z2242,Z2242⟩,⟨(R u61 Z3119 61),(R Z6748 u75 75),(R u61 Z3119 61),(R u61 Z3119 61)⟩⟩,⟨⟨Z774,Z4458,Z7470,Z774⟩,⟨(R u96 Z1652 96),Z5237,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),Z6092,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3449,(R Z6885 u75 75),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z261,Z3716,(R (R Z7107 u85 85) u89 89),Z261⟩,⟨(R (R Z1195 u83 83) u85 85),Z4774,(R Z7664 u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u118 Z1969 118),Z5475,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2780 118),(R Z6308 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3990,(R Z7231 u85 85),(R u65 Z450 65)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z4982,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R Z2134 u97 97),Z5649,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3018,(R Z6508 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z665,Z4254,(R Z7359 u75 75),Z665⟩,⟨(R u96 Z1558 96),Z5142,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z5875,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u61 Z3222 61),(R Z6773 u75 75),(R u61 Z3222 61),(R u61 Z3222 61)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4522,(R Z7505 u85 85),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5280,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2429 112),Z6130,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3496,Z6936,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z293,Z3774,Z7148,Z293⟩,⟨(R u32 Z1221 32),Z4850,(R Z7715 u89 89),(R u32 Z1221 32)⟩,⟨(R u99 Z2014 99),Z5521,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2822,(R Z6354 u85 85),Z2822,Z2822⟩⟩,⟨⟨Z501,Z4054,Z7275,Z501⟩,⟨(R u32 Z1432 32),Z5056,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2168,Z5701,Z2168,Z2168⟩,⟨(R Z3047 u115 115),Z6606,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z697,Z4318,Z7403,Z697⟩,⟨(R u96 Z1600 96),Z5176,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u61 Z2315 61),(R Z5988 u89 89),(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6804,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z996,Z4590,Z7548,Z996⟩,⟨Z1844,Z5330,Z1844,Z1844⟩,⟨(R u48 Z2464 48),(R Z6183 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3543,(R Z6982 u89 89),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3637,(R Z7058 u75 75),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1046,Z4686,(R Z7590 u83 83),Z1046⟩,⟨(R (R Z1897 u5 5) u33 33),Z5384,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6227,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z336,Z3860,(R Z7189 u83 83),Z336⟩,⟨Z1315,Z4920,Z1315,Z1315⟩,⟨(R u48 Z2048 48),Z5564,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),(R Z6418 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z590,Z4134,(R Z7316 u75 75),Z590⟩,⟨Z1483,Z5083,Z1483,Z1483⟩,⟨Z2205,Z5751,Z2205,Z2205⟩,⟨Z3098,Z6724,Z3098,Z3098⟩⟩,⟨⟨Z741,Z4410,(R Z7436 u89 89),Z741⟩,⟨(R u32 Z1639 32),Z5214,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2360 48),Z6048,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3417,(R Z6836 u89 89),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3677,(R Z7084 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1142 u85 85),Z4740,(R Z7630 u83 83),(R Z1142 u85 85)⟩,⟨Z1951,Z5437,Z1951,Z1951⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6283 u75 75),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z380,Z3878,(R (R Z7215 u83 83) u85 85),Z380⟩,⟨(R Z1357 u89 89),Z4943,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5597,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2985,(R Z6472 u85 85),Z2985,Z2985⟩⟩,⟨⟨Z645,Z4202,(R (R Z7337 u75 75) u85 85),Z645⟩,⟨(R u32 Z1530 32),Z5121,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),Z5852,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u61 (R Z3126 u57 57) 61),(R Z6753 u89 89),(R u61 (R Z3126 u57 57) 61),(R u61 (R Z3126 u57 57) 61)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4474,(R (R Z7489 u83 83) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z5253,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,(R Z6108 u75 75),Z2401,Z2401⟩,⟨Z3455,Z6897,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3758,(R Z7114 u85 85),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1199 u83 83),Z4780,(R Z7689 u89 89),(R Z1199 u83 83)⟩,⟨Z1992,Z5491,Z1992,Z1992⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6322,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z472,Z4006,(R Z7240 u89 89),Z472⟩,⟨(R (R Z1411 u75 75) u83 83),Z4995,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2141,Z5662,Z2141,Z2141⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6522 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z669,Z4270,(R Z7374 u75 75),Z669⟩,⟨Z1572,Z5146,Z1572,Z1572⟩,⟨(R u112 Z2287 112),Z5930,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3258 u125 125),(R Z6780 u83 83),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4538,(R Z7512 u89 89),(R (R Z933 u66 66) u114 114)⟩,⟨(R u99 Z1796 99),Z5303,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2433 112),Z6144,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3512,Z6956,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3826,Z7155,(R Z298 u66 66)⟩,⟨(R u96 Z1236 96),Z4855,(R Z7721 u89 89),(R u96 Z1236 96)⟩,⟨Z2018,Z5529,Z2018,Z2018⟩,⟨(R (R Z2835 u115 115) u117 117),Z6370,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R Z509 u66 66),Z4070,(R (R Z7294 u75 75) u83 83),(R Z509 u66 66)⟩,⟨(R u96 Z1446 96),Z5060,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2172,Z5707,Z2172,Z2172⟩,⟨Z3052,Z6624,Z3052,Z3052⟩⟩,⟨⟨Z705,Z4338,(R (R Z7412 u83 83) u89 89),Z705⟩,⟨(R u96 Z1604 96),Z5184,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,Z6014,Z2332,Z2332⟩,⟨Z3328,(R Z6811 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z1008,Z4610,(R (R (R Z7567 u83 83) u85 85) u89 89),Z1008⟩,⟨(R u99 Z1848 99),Z5339,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u48 Z2471 48),(R Z6190 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3560,(R Z6989 u89 89),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3654,(R Z7065 u75 75),(R u3 Z146 3)⟩,⟨Z1095,Z4702,(R Z7605 u83 83),Z1095⟩,⟨(R (R Z1918 u97 97) u117 117),Z5398,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2645,(R Z6237 u75 75),Z2645,Z2645⟩⟩,⟨⟨Z346,Z3864,Z7194,Z346⟩,⟨Z1324,Z4924,Z1324,Z1324⟩,⟨(R u112 Z2064 112),Z5578,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,(R Z6434 u83 83),Z2946,Z2946⟩⟩,⟨⟨(R Z612 u75 75),Z4150,(R (R (R Z7321 u75 75) u83 83) u89 89),(R Z612 u75 75)⟩,⟨Z1487,Z5093,Z1487,Z1487⟩,⟨(R u99 Z2217 99),Z5796,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3103,Z6734,Z3103,Z3103⟩⟩,⟨⟨Z748,Z4426,(R Z7441 u89 89),Z748⟩,⟨(R u96 Z1644 96),Z5224,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),(R Z6056 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,Z6857,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3697,(R (R Z7096 u83 83) u89 89),(R u65 Z221 65)⟩,⟨Z1159,Z4762,(R (R Z7637 u85 85) u89 89),Z1159⟩,⟨(R u118 Z1956 118),Z5445,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2693 49),Z6294,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z389,Z3882,(R Z7220 u83 83),Z389⟩,⟨Z1362,Z4953,Z1362,Z1362⟩,⟨Z2112,Z5618,Z2112,Z2112⟩,⟨(R Z2994 u114 114),(R Z6484 u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z650,Z4218,(R (R Z7343 u75 75) u89 89),Z650⟩,⟨(R u32 Z1534 32),Z5129,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z5864,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u61 Z3164 61),Z6762,(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4490,(R Z7494 u83 83),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z5261,Z1723,Z1723⟩,⟨(R u48 Z2405 48),Z6114,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3463,(R Z6906 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z276,Z3762,(R Z7120 u89 89),Z276⟩,⟨(R u32 Z1206 32),Z4802,(R Z7694 u89 89),(R u32 Z1206 32)⟩,⟨Z2001,Z5498,Z2001,Z2001⟩,⟨Z2790,Z6334,Z2790,Z2790⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4022,(R Z7245 u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z5007,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2154,Z5673,Z2154,Z2154⟩,⟨Z3031,Z6542,Z3031,Z3031⟩⟩,⟨⟨Z677,Z4286,(R Z7381 u75 75),Z677⟩,⟨(R u32 Z1576 32),Z5159,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u61 Z2303 61),Z5958,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨Z3264,(R Z6793 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R u3 Z944 3),Z4554,(R Z7518 u89 89),(R u3 Z944 3)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5309,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2437 112),Z6160,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3521,(R Z6964 u83 83),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z308,Z3830,Z7168,Z308⟩,⟨(R u96 Z1244 96),Z4900,Z7745,(R u96 Z1244 96)⟩,⟨(R u99 Z2022 99),Z5534,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2840,Z6386,Z2840,Z2840⟩⟩,⟨⟨Z518,Z4086,(R Z7299 u75 75),Z518⟩,⟨(R u96 Z1456 96),Z5066,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2179,Z5727,Z2179,Z2179⟩,⟨Z3073,Z6642,Z3073,Z3073⟩⟩,⟨⟨Z718,Z4358,(R Z7417 u83 83),Z718⟩,⟨(R u96 Z1608 96),Z5191,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2342 u125 125),Z6022,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3337,(R Z6816 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z1015,Z4638,(R (R Z7572 u83 83) u85 85),Z1015⟩,⟨(R u99 Z1853 99),Z5346,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u112 Z2475 112),Z6196,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3572,(R Z7040 u83 83),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3661,(R Z7071 u89 89),Z159⟩,⟨(R Z1119 u54 54),Z4718,(R Z7612 u83 83),(R Z1119 u54 54)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5414,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6245 u75 75) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3870,(R Z7202 u83 83),(R Z351 u67 67)⟩,⟨Z1330,Z4929,Z1330,Z1330⟩,⟨(R u112 Z2071 112),Z5582,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,(R (R Z6450 u85 85) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z617,Z4166,(R (R Z7326 u75 75) u83 83),Z617⟩,⟨(R (R Z1516 u85 85) u125 125),Z5100,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2227,Z5806,Z2227,Z2227⟩,⟨(R u61 Z3109 61),Z6741,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z766,Z4442,Z7450,Z766⟩,⟨(R u96 Z1648 96),Z5230,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),Z6070,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,Z6870,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3706,(R Z7101 u83 83),(R u65 Z233 65)⟩,⟨Z1167,Z4769,(R Z7648 u85 85),Z1167⟩,⟨(R u118 Z1962 118),Z5455,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u49 Z2700 49),(R Z6302 u85 85),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z404,Z3886,(R Z7225 u83 83),Z404⟩,⟨Z1376,Z4968,Z1376,Z1376⟩,⟨Z2125,Z5636,Z2125,Z2125⟩,⟨Z2999,(R Z6502 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z654,Z4234,(R (R Z7350 u75 75) u89 89),Z654⟩,⟨(R u96 Z1548 96),Z5138,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z5868,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3203,(R (R Z6767 u75 75) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z883,Z4506,(R Z7499 u83 83),Z883⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5265,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R Z6124 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3488,(R Z6930 u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z283,Z3767,(R Z7126 u89 89),Z283⟩,⟨(R u32 Z1215 32),Z4822,(R Z7709 u89 89),(R u32 Z1215 32)⟩,⟨Z2007,Z5508,Z2007,Z2007⟩,⟨Z2801,Z6342,Z2801,Z2801⟩⟩,⟨⟨Z491,Z4038,Z7268,Z491⟩,⟨(R u32 Z1425 32),Z5041,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,Z5692,Z2164,Z2164⟩,⟨Z3038,Z6558,Z3038,Z3038⟩⟩,⟨⟨Z692,Z4302,(R Z7398 u83 83),Z692⟩,⟨(R u32 Z1580 32),Z5167,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u61 Z2311 61),Z5973,(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6799,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z990,Z4574,Z7528,Z990⟩,⟨Z1834,Z5318,Z1834,Z1834⟩,⟨(R u48 Z2460 48),Z6178,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3528,(R Z6969 u83 83),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3847,(R (R Z7177 u75 75) u89 89),(R u3 Z318 3)⟩,⟨Z1255,Z4905,Z7806,Z1255⟩,⟨(R u48 Z2032 48),Z5539,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,(R (R Z6401 u83 83) u85 85),Z2865,Z2865⟩⟩,⟨⟨(R u3 Z529 3),Z4102,(R Z7304 u75 75),(R u3 Z529 3)⟩,⟨Z1466,Z5071,Z1466,Z1466⟩,⟨Z2183,Z5742,Z2183,Z2183⟩,⟨Z3080,Z6668,Z3080,Z3080⟩⟩,⟨⟨Z723,Z4378,(R (R Z7423 u85 85) u89 89),Z723⟩,⟨(R u32 Z1629 32),Z5197,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2346 u125 125),Z6034,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,(R Z6822 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z1035,Z4654,(R (R Z7578 u83 83) u89 89),Z1035⟩,⟨Z1860,Z5356,Z1860,Z1860⟩,⟨(R u112 Z2479 112),Z6206,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3615,Z7046,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41449 ok41449)
