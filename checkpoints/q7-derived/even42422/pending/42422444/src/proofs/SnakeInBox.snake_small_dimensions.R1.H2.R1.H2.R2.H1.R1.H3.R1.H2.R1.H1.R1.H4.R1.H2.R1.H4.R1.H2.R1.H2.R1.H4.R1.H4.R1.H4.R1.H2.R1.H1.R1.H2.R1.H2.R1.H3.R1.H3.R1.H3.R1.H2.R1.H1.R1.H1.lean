import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s40626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 7305604289999667413014) (lf 57349)) (node (lf 11879653541) (lf 1144006675268616232) (lf 11879653541) (lf 11879653541)) (node (lf 5302198343) (lf 7600833264370896437278) (lf 5302198343) (lf 5302198343)) (node (lf 14967070927) (lf 1157536168062566468) (lf 14967070927) (lf 14967070927))) (node (node (lf 113809185431691) (lf 3293515) (lf 8707745992987516633114) (lf 113809185431691)) (node (lf 32439284441139) (lf 981886984287633466) (lf 32439284441139) (lf 32439284441139)) (node (lf 1062970472298815684) (lf 7896107278036934131756) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 136355549839528) (lf 8707538817509052563464) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 963870386419859607) (lf 3219847) (lf 9224317884044176670758) (lf 963870386419859607)) (node (lf 8120639529) (lf 7600761199080276983824) (lf 8120639529) (lf 8120639529)) (node (lf 14564368595) (lf 17248092168) (lf 14564368595) (lf 14564368595)) (node (lf 1135043461982748852) (lf 134149948997646) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 122608365592731) (lf 1144003925751349272) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 8043744270026546003992) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905995) (lf 891801246435426318) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093889002893577273406) (lf 137453047332946) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1613957) (lf 3309863) (lf 7748380190965030502422) (lf 1613957)) (node (lf 4094009381) (lf 1144008874291871788) (lf 4094009381) (lf 4094009381)) (node (lf 48933166964745) (lf 7600896314765679738910) (lf 48933166964745) (lf 48933166964745)) (node (lf 761889) (lf 1157540566511796298) (lf 761889) (lf 761889))) (node (node (lf 44533509398537) (lf 3391829) (lf 6567788577942053109796) (lf 44533509398537)) (node (lf 64325524299813) (lf 954875282128011340) (lf 64325524299813) (lf 64325524299813)) (node (lf 14966972615) (lf 9372080992216517935150) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091597) (lf 8707601867903835865096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 50031738724379) (lf 3473791) (lf 9002920932959310135346) (lf 50031738724379)) (node (lf 4228341811) (lf 9297870661063897497616) (lf 4228341811) (lf 4228341811)) (node (lf 52232641470487) (lf 9529729038) (lf 52232641470487) (lf 52232641470487)) (node (lf 1693423836756377656) (lf 107762474844186) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 1351843) (lf 963859940924637212) (lf 1351843) (lf 1351843)) (node (lf 1056831) (lf 9150296715071022415900) (lf 1056831) (lf 1056831)) (node (lf 122610245066907) (lf 801725404724740122) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105593) (lf 7305604285601620901902) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40133852274697) (lf 3309875) (lf 9224263832052555104278) (lf 40133852274697)) (node (lf 4228243471) (lf 837768497676632116) (lf 4228243471) (lf 4228243471)) (node (lf 1663051) (lf 9298140884738121613342) (lf 1663051) (lf 1663051)) (node (lf 2105561) (lf 82472499068936) (lf 2105561) (lf 2105561))) (node (node (lf 14295441541) (lf 3440993) (lf 8707745998485074772004) (lf 14295441541)) (node (lf 31339772796967) (lf 1144030864524427348) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448525) (lf 8043708259921224646714) (lf 14027448525) (lf 14027448525)) (node (lf 17047617710) (lf 9224173752363426136072) (lf 17047617710) (lf 17047617710))) (node (node (lf 981871590655615114) (lf 837759150552727568) (lf 8707809066472044118084) (lf 981871590655615114)) (node (lf 9224227824150620029082) (lf 6420169582758764707864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14430134423) (lf 13154656324) (lf 14430134423) (lf 14430134423)) (node (lf 140204713140443) (lf 97867675353126) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8412526037914533249156) (lf 837759151492251678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548449) (lf 8043591149838238384156) (lf 1548449) (lf 1548449)) (node (lf 6241869901) (lf 747687708901818404) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 9002758783581515202574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652502148) (lf 3178821) (lf 6567788572444494970906) (lf 900812294652502148)) (node (lf 3288702993) (lf 918834390481076278) (lf 3288702993) (lf 3288702993)) (node (lf 51132458688581) (lf 7600869300864496861228) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443547845) (lf 6567680476157833232392) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238650327047) (lf 3482023) (lf 7453286337776762372134) (lf 30238650327047)) (node (lf 12282388647) (lf 1144052854756982908) (lf 12282388647) (lf 12282388647)) (node (lf 185823505596499) (lf 9372026966613175435342) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175177937) (lf 8707809033486695284744) (lf 16175177937) (lf 16175177937))) (node (node (lf 34636696870935) (lf 774708756306296856) (lf 8707809069770579001418) (lf 34636696870935)) (node (lf 12685107357) (lf 7895918115857467949080) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 17248977012) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245805) (lf 111063828348996) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100067236438178) (lf 774711505823563816) (lf 100067236438178) (lf 100067236438178)) (node (lf 46734143692805) (lf 8855419025868775440412) (lf 46734143692805) (lf 46734143692805)) (node (lf 16980353229) (lf 945847192018108454) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 7748524301755060109326) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 9002704744784033169430) (lf 1597573)) (node (lf 11879653513) (lf 837764099630121004) (lf 11879653513) (lf 11879653513)) (node (lf 5839118407) (lf 6862972508620426952734) (lf 5839118407) (lf 5839118407)) (node (lf 17114587351) (lf 1126007667169984545) (lf 17114587351) (lf 17114587351))) (node (node (lf 96217938911371) (lf 3539277) (lf 7748524308352129875994) (lf 96217938911371)) (node (lf 102816619602099) (lf 1135009371618508858) (lf 102816619602099) (lf 102816619602099)) (node (lf 12322848423588720590862) (lf 9298077842039919706156) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1117024664285675688) (lf 6125012661583527231496) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 10330573028833030774806) (lf 3342715) (lf 7453367409167124955186) (lf 10330573028833030774806)) (node (lf 12416639129) (lf 8855139796094808195088) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319301) (lf 801715509120090120) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114800343) (lf 91269531746326) (lf 17114800343) (lf 17114800343))) (node (node (lf 8191210140627843104918) (lf 774708756574732316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 6198817663272125448220) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 1157559254183215118) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114816703) (lf 5682272792713718054926) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 2617319431) (lf 3522857) (lf 7453286328980669349910) (lf 2617319431)) (node (lf 130304007577765) (lf 837765199141748782) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 8855274911780210950174) (lf 110514274869385) (lf 110514274869385)) (node (lf 663585) (lf 1126010968322555978) (lf 663585) (lf 663585))) (node (node (lf 10035389090458612408328) (lf 3424599) (lf 7748380198661611896868) (lf 10035389090458612408328)) (node (lf 12416622771) (lf 1135019267223158860) (lf 12416622771) (lf 12416622771)) (node (lf 8191291231262545068174) (lf 9372026952319524274228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 7231871349203642138632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1270064576834273307) (lf 878285499884830736) (lf 9224317890641246437426) (lf 1270064576834273307)) (node (lf 3959840795) (lf 7895981161854204739600) (lf 3959840795) (lf 3959840795)) (node (lf 12617996333166656798742) (lf 10805755926) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2039993) (lf 129752707727386) (lf 2039993) (lf 2039993))) (node (node (lf 29140078370853) (lf 1080953531236483100) (lf 29140078370853) (lf 29140078370853)) (node (lf 466977) (lf 8043537106642709839900) (lf 466977) (lf 466977)) (node (lf 138003407855819) (lf 891797397272313882) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227907) (lf 9002704740385986658318) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869319544422404) (lf 3359031) (lf 9224317875248083648534) (lf 79791760605869319544422404)) (node (lf 11879702671) (lf 918841538447507508) (lf 11879702671) (lf 11879702671)) (node (lf 181425459019851) (lf 6641602578033813061672) (lf 181425459019851) (lf 181425459019851)) (node (lf 9445732885817342951584) (lf 97865662087176) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 14295670941) (lf 3539297) (lf 8707755005684329529380) (lf 14295670941)) (node (lf 30239992635415) (lf 1144031964036055126) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432137) (lf 9298122885732774887482) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 8707745983091911983112) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 963859940119330832) (lf 9224434994127162933316) (lf 1286173)) (node (lf 1548349) (lf 7600761203478323494936) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 13288874054) (lf 1777753) (lf 1777753)) (node (lf 139654890217658) (lf 115459861659686) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 25841275035655) (lf 918823944785068062) (lf 25841275035655) (lf 25841275035655)) (node (lf 2105529) (lf 7527109337371195686940) (lf 2105529) (lf 2105529)) (node (lf 8389369941) (lf 1157533966891794468) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 7453286324582622838798) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13624369291) (lf 3293509) (lf 9002758790178584969242) (lf 13624369291)) (node (lf 7583703057) (lf 981884785264377910) (lf 7583703057) (lf 7583703057)) (node (lf 12249124504285802504260) (lf 8855247897879028072492) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 24025546790) (lf 7748272096877392019464) (lf 24025546790) (lf 24025546790))) (node (node (lf 10256632915856673923078) (lf 3277173) (lf 7748515307749944885286) (lf 10256632915856673923078)) (node (lf 12819292311) (lf 6198790635077291409424) (lf 12819292311) (lf 12819292311)) (node (lf 119860996235458) (lf 9372026971011221946454) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528305913909) (lf 9224434961141814099976) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 52231030431771) (lf 819744752580083736) (lf 9224434997425697816650) (lf 52231030431771)) (node (lf 16980091061) (lf 9371657641756916432920) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 693632416597884942) (lf 14564368585) (lf 14564368585)) (node (lf 139105067180221) (lf 137452107808836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 22542605918217) (lf 878301994170105896) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459212463588810756) (lf 9372026939125384740892) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1826911) (lf 891810587452260385) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 7748542316153569624078) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1089541) (lf 3522847) (lf 7453223278585886048278) (lf 1089541)) (node (lf 163831125229612) (lf 927836092177694764) (lf 163831125229612) (lf 163831125229612)) (node (lf 12027664488512367419398) (lf 8043564129339985739806) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 17114587295) (lf 1157536168196784198) (lf 17114587295) (lf 17114587295))) (node (node (lf 783713206245908618) (lf 3457359) (lf 9002920919765170602010) (lf 783713206245908618)) (node (lf 102266796662946) (lf 954873083104755784) (lf 102266796662946) (lf 102266796662946)) (node (lf 14027448519) (lf 8855419034664868462636) (lf 14027448519) (lf 14027448519)) (node (lf 62129722466349) (lf 8707556831907562078216) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 119307280507017) (lf 3441021) (lf 9224254840246463135794) (lf 119307280507017)) (node (lf 16711622837) (lf 6420178585559972954128) (lf 16711622837) (lf 16711622837)) (node (lf 16443449557) (lf 891787501667663880) (lf 16443449557) (lf 16443449557)) (node (lf 17047683286) (lf 111060741341206) (lf 17047683286) (lf 17047683286))) (node (node (lf 270367) (lf 837759151358033948) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 6862900449926877265948) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357895706) (lf 882787998994300950) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089151) (lf 7305586271203111387150) (lf 2089151) (lf 2089151)))) (node (node (node (lf 4764852231) (lf 3260715) (lf 7453367393773962166294) (lf 4764852231)) (node (lf 129754184655012) (lf 954858789453594670) (lf 129754184655012) (lf 129754184655012)) (node (lf 119310502125705) (lf 8043681222930297585694) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827025) (lf 1062964969438281810) (lf 1827025) (lf 1827025))) (node (node (lf 114910844559497) (lf 3359067) (lf 7231925407792333471780) (lf 114910844559497)) (node (lf 16443154611) (lf 1080977171206242382) (lf 16443154611) (lf 16443154611)) (node (lf 7583965263) (lf 9371864823832450269238) (lf 7583965263) (lf 7583965263)) (node (lf 1080994217999302828) (lf 9002758780282980319240) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 120407194837147) (lf 756694357259911184) (lf 7453376426261984362564) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 9371765723749927010320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384967) (lf 17248239642) (lf 14564384967) (lf 14564384967)) (node (lf 2056315) (lf 97867541135396) (lf 2056315) (lf 2056315))) (node (node (lf 1315075283132653572) (lf 1144003926019784732) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 96718788214909369626001440) (lf 8043555121041219354652) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029675210) (lf 945840592800858138) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 7305649321597894688782) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92919001325701) (lf 3350935) (lf 6567779565245240213530) (lf 92919001325701)) (node (lf 12819226767) (lf 963869287243235380) (lf 12819226767) (lf 12819226767)) (node (lf 120410416439435) (lf 9372080988917983051816) (lf 120410416439435) (lf 120410416439435)) (node (lf 15302410402) (lf 115457848393736) (lf 15302410402) (lf 15302410402))) (node (node (lf 116560313417880) (lf 3244397) (lf 9002920925262728740900) (lf 116560313417880)) (node (lf 101717107957911) (lf 1144034163059310682) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027399313) (lf 9371927876426256826426) (lf 14027399313) (lf 14027399313)) (node (lf 1657395039200477232) (lf 7748524298456525225992) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 10478164998020239958042) (lf 1134996725959720976) (lf 9002920943954426413126) (lf 10478164998020239958042)) (node (lf 8389107771) (lf 6198817661073102192664) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 14094180434) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 107764085456946) (lf 2072701) (lf 2072701))) (node (node (lf 3691372583) (lf 954870333990141982) (lf 3691372583) (lf 3691372583)) (node (lf 9445588753034933305504) (lf 8043618171436002656284) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369885) (lf 945846087204503585) (lf 8389369885) (lf 8389369885)) (node (lf 3293455) (lf 9224173755661961019406) (lf 3293455) (lf 3293455)))) (node (node (node (lf 43432789811215) (lf 3424585) (lf 7453286331179692605466) (lf 43432789811215)) (node (lf 16174686383) (lf 1144014371850010678) (lf 16174686383) (lf 16174686383)) (node (lf 130305886871749) (lf 7379535393577343860780) (lf 130305886871749) (lf 130305886871749)) (node (lf 16711983305) (lf 5682272789415183171592) (lf 16711983305) (lf 16711983305))) (node (node (lf 10256777044239291965446) (lf 3375481) (lf 9002902911963730853926) (lf 10256777044239291965446)) (node (lf 3825655861) (lf 6862873421732043227152) (lf 3825655861) (lf 3825655861)) (node (lf 51132995625029) (lf 9372063014101892137072) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675407238955171892) (lf 90169483231246) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 86441664369572614550798358) (lf 918823944382414872) (lf 9224471030620763357266) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 7527046284777389129752) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 747686058359308302) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345131228) (lf 134153707094086) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 92919941079177) (lf 927833893154439208) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747289221) (lf 6862945487022662680606) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376087583) (lf 909824989921361970) (lf 6376087583) (lf 6376087583)) (node (lf 3195163) (lf 8707809036785230168078) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1122437) (lf 3260709) (lf 6567788570245471715350) (lf 1122437)) (node (lf 19998916654) (lf 981879287706239020) (lf 19998916654) (lf 19998916654)) (node (lf 117661167575234) (lf 6863008537417445982238) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056863) (lf 1157554859894734918) (lf 1056863) (lf 1056863))) (node (node (lf 927837191354310794) (lf 3227987) (lf 9224317877447106904090) (lf 927837191354310794)) (node (lf 33538661834789) (lf 1117002669690388552) (lf 33538661834789) (lf 33538661834789)) (node (lf 113813078204559) (lf 9372080991117006307372) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639371844329504812) (lf 7231862342004387381256) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7969822190145161576584) (lf 3359103) (lf 9002902918560800620594) (lf 7969822190145161576584)) (node (lf 9150418326558640242840) (lf 7526983229984559317008) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9003002018649834406084) (lf 1157540562082611208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17047404726) (lf 137449020801046) (lf 17047404726) (lf 17047404726))) (node (node (lf 1319071) (lf 918823944650850332) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 7822131141761518780444) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139083) (lf 1157559254720086038) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056889) (lf 9002686725987477143566) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1122313) (lf 3162419) (lf 7453376400973216923670) (lf 1122313)) (node (lf 1433647) (lf 1080959579020197934) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 8043735266125826129950) (lf 13490495625) (lf 13490495625)) (node (lf 1810641) (lf 1126029660020228204) (lf 1810641) (lf 1810641))) (node (node (lf 936845490254913672) (lf 3539291) (lf 9224173767756588924964) (lf 936845490254913672)) (node (lf 134702859460773) (lf 981901277938794580) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448785) (lf 9372062982216054931510) (lf 5436448785) (lf 5436448785)) (node (lf 17114734767) (lf 7453286321284087955464) (lf 17114734767) (lf 17114734767))) (node (node (lf 102815008776331) (lf 783715955024183312) (lf 7748542345840383574084) (lf 102815008776331)) (node (lf 138001528610971) (lf 9372080975723843518480) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967038163) (lf 11141390374) (lf 14967038163) (lf 14967038163)) (node (lf 69827243499579) (lf 115459727441956) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 125905692598437) (lf 783715955963707422) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564833) (lf 7379481341585722294300) (lf 1564833) (lf 1564833)) (node (lf 9224362949183415074970) (lf 1125988427864424474) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 7231871352502177021966) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261243017) (lf 3473729) (lf 7748371185964799000602) (lf 110512261243017)) (node (lf 3288719401) (lf 1135006073083625524) (lf 3288719401) (lf 3288719401)) (node (lf 981896882577490058) (lf 6715425585324827770924) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1876133) (lf 5534662808028219293704) (lf 1876133) (lf 1876133))) (node (node (lf 17044108140551) (lf 3375473) (lf 9224317882944665042980) (lf 17044108140551)) (node (lf 12416639127) (lf 1144046257687216240) (lf 12416639127) (lf 12416639127)) (node (lf 50033618231379) (lf 9372081006510169096264) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177905) (lf 7748542312855034740744) (lf 16175177905) (lf 16175177905))) (node (node (lf 14832607389) (lf 878287699444989976) (lf 9224317901636362715206) (lf 14832607389)) (node (lf 8389107757) (lf 6862900447727854010392) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 15838748780) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658419804) (lf 129754318340146) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 100617059377319) (lf 1080953531370700830) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 9371783744745506291740) (lf 1728707) (lf 1728707)) (node (lf 14832853149) (lf 891803990382395425) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 8707745986390446866446) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9961448981879765196806) (lf 3162443) (lf 9224173762259030786074) (lf 9961448981879765196806)) (node (lf 11879653521) (lf 927843788759089210) (lf 11879653521) (lf 11879653521)) (node (lf 990906280989769924) (lf 8043618180232095678508) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712081577) (lf 7231799291609604079624) (lf 16712081577) (lf 16712081577))) (node (node (lf 118209782210711) (lf 3473785) (lf 9002920926362240368678) (lf 118209782210711)) (node (lf 3825639465) (lf 6420169578360718196752) (lf 3825639465) (lf 3825639465)) (node (lf 12544200349672429731908) (lf 88520216551438) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104664461525) (lf 108861181181966) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014032031895) (lf 981874339165716504) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341883) (lf 7896026202248525037592) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 1157522970298957838) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872510601273245884) (lf 134153975529546) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 101716168335497) (lf 1080956280485314600) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 6641602572536254922782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523604047) (lf 1125997771565187105) (lf 8523604047) (lf 8523604047)) (node (lf 3326235) (lf 9224434964440348983310) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 17314136068) (lf 3490077) (lf 7453178242589612261398) (lf 17314136068)) (node (lf 101716168319113) (lf 783720904101576748) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839069255) (lf 7822194193255813709854) (lf 5839069255) (lf 5839069255)) (node (lf 17114587355) (lf 1062957271447273505) (lf 17114587355) (lf 17114587355))) (node (node (lf 96217938927759) (lf 3342667) (lf 9002893898167406329882) (lf 96217938927759)) (node (lf 168228903354419) (lf 981891933633462330) (lf 168228903354419) (lf 168228903354419)) (node (lf 1695823) (lf 8043681230626878980140) (lf 1695823) (lf 1695823)) (node (lf 131956697792680) (lf 9002686722688942260232) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 117659959279767) (lf 3244411) (lf 9003074048749571244070) (lf 117659959279767)) (node (lf 8120639513) (lf 7822122127965194256400) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785989) (lf 725157614459142152) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982617780) (lf 137448483930126) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 122606218043535) (lf 734173611149213724) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 9372026936926361485336) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 1157536164438687758) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720445434923302974) (lf 134156257230956) (lf 1720445434923302974) (lf 1720445434923302974)))) (node (node (node (lf 13221798021) (lf 3424553) (lf 8707610882799672016918) (lf 13221798021)) (node (lf 7315234853) (lf 810743601377476654) (lf 7315234853) (lf 7315234853)) (node (lf 12101460473106039095304) (lf 7822257243650597011486) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 729169) (lf 1157554860163170378) (lf 729169) (lf 729169))) (node (node (lf 10035244966473436872712) (lf 3424597) (lf 7231871364596804927524) (lf 10035244966473436872712)) (node (lf 11363716799950966136882) (lf 981896879892283468) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609439662223) (lf 9371765743541136310324) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091565) (lf 9002749773083725561864) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50031738740763) (lf 3506559) (lf 9224281861844227407922) (lf 50031738740763)) (node (lf 34638576115739) (lf 6641602564839673528336) (lf 34638576115739) (lf 34638576115739)) (node (lf 47834326425623) (lf 10805690382) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710125068344) (lf 108861986488346) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1368227) (lf 963877533110681628) (lf 1368227) (lf 1368227)) (node (lf 499769) (lf 9297870667660967264284) (lf 499769) (lf 499769)) (node (lf 138003676356811) (lf 1157522971104264218) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 7453178238191565750286) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926016521) (lf 3326259) (lf 7748542320551616135190) (lf 40134926016521)) (node (lf 11142112670088899641358) (lf 900818892459933748) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 50033081294923) (lf 9371927861033094037534) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777825) (lf 84671522357256) (lf 1777825) (lf 1777825))) (node (node (lf 14295670937) (lf 3473761) (lf 9224254832549881741348) (lf 14295670937)) (node (lf 31339772796951) (lf 1080981569252753494) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448521) (lf 9298086856935755857978) (lf 14027448521) (lf 14027448521)) (node (lf 16107815086) (lf 7305793433487435923464) (lf 16107815086) (lf 16107815086))) (node (node (lf 981886983952629915) (lf 900809545336029200) (lf 9002956971651933814852) (lf 981886983952629915)) (node (lf 1126004373065261210) (lf 6862891440528599253016) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038151) (lf 13154394180) (lf 14967038151) (lf 14967038151)) (node (lf 139105067032763) (lf 107763280150566) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8412526040113556504708) (lf 878304192522305566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2105533) (lf 6863008536317934354460) (lf 2105533) (lf 2105533)) (node (lf 8389369947) (lf 1157516374705487908) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 9224119712466432475150) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294652559497) (lf 3195205) (lf 7305658335394219212826) (lf 900812294652559497)) (node (lf 7583703085) (lf 927841589735833654) (lf 7583703085) (lf 7583703085)) (node (lf 59928551710789) (lf 7822230229749414133804) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547813) (lf 7231763262812585050120) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836371463) (lf 3506545) (lf 7748434242956652068902) (lf 47830836371463)) (node (lf 12282388631) (lf 1144052856904466556) (lf 12282388631) (lf 12282388631)) (node (lf 120410953392339) (lf 9372081009808703979598) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 9002956938666584981512) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915351) (lf 878296495538143256) (lf 9002956974950468698186) (lf 52228882915351)) (node (lf 16980091067) (lf 8043492068447412797464) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 16778535034) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245789) (lf 115461874925636) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1384489) (lf 783718705078321192) (lf 1384489) (lf 1384489)) (node (lf 46734412128261) (lf 9150566931048665137180) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832738461) (lf 1062940782329954342) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 8707754993589701623822) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 9224065673668950442006) (lf 1335435)) (node (lf 12416524425) (lf 900814494413422636) (lf 12416524425) (lf 12416524425)) (node (lf 47834057990151) (lf 7379481342685233922078) (lf 47834057990151) (lf 47834057990151)) (node (lf 14967038111) (lf 1126007667640188996) (lf 14967038111) (lf 14967038111))) (node (node (lf 113810124955787) (lf 3359055) (lf 8707755000186771390490) (lf 113810124955787)) (node (lf 837769598330101922) (lf 1144016570873266234) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 114912858300615) (lf 9371864818334892130348) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 7231817306008113594376) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107210760) (lf 3375485) (lf 7748515314347014651954) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 9371648630159615164432) (lf 16711622839) (lf 16711622839)) (node (lf 14295916741) (lf 1157532865501102088) (lf 14295916741) (lf 14295916741)) (node (lf 17114800311) (lf 97866601611286) (lf 17114800311) (lf 17114800311))) (node (node (lf 8191210140627843104910) (lf 783715955829489692) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 6346391615862070296604) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 1125988427059118094) (lf 67626072694811) (lf 67626072694811)) (node (lf 17114816735) (lf 6124994650483552600078) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 4764803079) (lf 3162411) (lf 8707664925995200561174) (lf 4764803079)) (node (lf 130304812884133) (lf 900815593925050414) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399367) (lf 9150422816960100646942) (lf 14027399367) (lf 14027399367)) (node (lf 106390194915959185433296928) (lf 1126010966175072330) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 97316511015049) (lf 3473751) (lf 8707610890496253411364) (lf 97316511015049)) (node (lf 12685058227) (lf 1144026466477916236) (lf 12685058227) (lf 12685058227)) (node (lf 1712209) (lf 9372080995515052818484) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 7305658325498614562824) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1270064576834289691) (lf 878287698908119056) (lf 9003074055346641010738) (lf 1270064576834289691)) (node (lf 8254873651) (lf 8043555114444149587984) (lf 8254873651) (lf 8254873651)) (node (lf 119311441748167) (lf 17248206870) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114393) (lf 134150754304026) (lf 16712114393) (lf 16712114393))) (node (node (lf 24741763391493) (lf 1080971123422527516) (lf 24741763391493) (lf 24741763391493)) (node (lf 1056825) (lf 6641602571436743295004) (lf 1056825) (lf 1056825)) (node (lf 120410684874907) (lf 1157533966220705818) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 9224065669270903930894) (lf 3252619) (lf 3252619)))) (node (node (node (lf 84122371432581) (lf 3522871) (lf 9224434968838395494422) (lf 84122371432581)) (node (lf 105015105872015) (lf 927840490224205876) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410416455883) (lf 9371765736944066543656) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876163) (lf 107761266884616) (lf 1876163) (lf 1876163))) (node (node (lf 14295670917) (lf 3359079) (lf 9002902910864219226148) (lf 14295670917)) (node (lf 93694038668630720082395158) (lf 1080983768276009050) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948557) (lf 8855419042361449857082) (lf 16174948557) (lf 16174948557)) (node (lf 1657395039200706640) (lf 9002893888271801679880) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1279055281669775386) (lf 981874338628845584) (lf 9224471022924181962820) (lf 1279055281669775386)) (node (lf 4094124085) (lf 7895909108658213191704) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 13288611910) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663316666) (lf 129753513033766) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 30239321546759) (lf 918841536971112478) (lf 30239321546759) (lf 30239321546759)) (node (lf 1450145) (lf 7600896313666168111132) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 909817289648668705) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 7748434229762512535566) (lf 3211535) (lf 3211535)))) (node (node (node (lf 111061010333835) (lf 3342661) (lf 9224119719063502241818) (lf 111061010333835)) (node (lf 11879702701) (lf 1080971125167358006) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082885) (lf 9150395803058917769260) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712081637) (lf 8707502788712033533960) (lf 16712081637) (lf 16712081637))) (node (node (lf 10256777031044749778950) (lf 3309941) (lf 8707745999584586399782) (lf 10256777031044749778950)) (node (lf 12282290327) (lf 6346364587667236257808) (lf 12282290327) (lf 12282290327)) (node (lf 119861130453186) (lf 9372081014206750490710) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727329169461) (lf 9224470989938833129480) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 52228882882575) (lf 837759151089598488) (lf 9224471026222716846154) (lf 52228882882575)) (node (lf 12684992669) (lf 6641602569237720039448) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 1157509776159227918) (lf 16711885013) (lf 16711885013)) (node (lf 139104664527069) (lf 111063962566726) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 89462576903014139050622984) (lf 837761900606865448) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1459212463857246212) (lf 9372080982320913285148) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376087639) (lf 891810591411847218) (lf 6376087639) (lf 6376087639)) (node (lf 3473689) (lf 8707773007988211138574) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 2483101701) (lf 3178789) (lf 7748371183765775745046) (lf 2483101701)) (node (lf 163831125229612) (lf 927848737165393964) (lf 163831125229612) (lf 163831125229612)) (node (lf 118211393167559) (lf 6862999530218191224862) (lf 118211393167559) (lf 118211393167559)) (node (lf 778333) (lf 945864778902454305) (lf 778333) (lf 778333))) (node (node (lf 927828394321764490) (lf 3539279) (lf 9224281848650087874586) (lf 927828394321764490)) (node (lf 1482805) (lf 963880282359513160) (lf 1482805) (lf 1482805)) (node (lf 114912858267791) (lf 9298140892434703007788) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792233005) (lf 9224065665972369047560) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119309428007063) (lf 3473789) (lf 7453376416366379712562) (lf 119309428007063)) (node (lf 12416524441) (lf 6641539514444890226704) (lf 12416524441) (lf 12416524441)) (node (lf 14832804037) (lf 909815644542287880) (lf 14832804037) (lf 14832804037)) (node (lf 17047683254) (lf 115458787917846) (lf 17047683254) (lf 17047683254))) (node (node (lf 270365) (lf 878304192388087836) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 7379409283991684235292) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439179) (lf 1157536164975558678) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 7453160223793056235534) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617434119) (lf 3309867) (lf 7748515298953851863062) (lf 2617434119)) (node (lf 129754989985965) (lf 954870335063883822) (lf 129754989985965) (lf 129754989985965)) (node (lf 13490512009) (lf 8043699237328807100446) (lf 13490512009) (lf 13490512009)) (node (lf 2105567) (lf 1098993765584617505) (lf 2105567) (lf 2105567))) (node (node (lf 936836693155233928) (lf 3391835) (lf 7305712384087305895972) (lf 936836693155233928)) (node (lf 12416622757) (lf 1135020366734786638) (lf 12416622757) (lf 12416622757)) (node (lf 5436465169) (lf 9371900852629469298742) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399170220) (lf 9224119709167897591816) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 102814874558603) (lf 878294295977984016) (lf 7748524331441874059332) (lf 102814874558603)) (node (lf 138001394393267) (lf 8043618164838932889616) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311441649815) (lf 11006148641) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827377979483) (lf 107763145932836) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1315079681179164676) (lf 756694358199435294) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1564861) (lf 8855211860285916020764) (lf 1564861) (lf 1564861)) (node (lf 8191345281055680184474) (lf 1062934181702803482) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 7748371179367729233934) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001391241) (lf 3375425) (lf 7231862351899992031258) (lf 92919001391241)) (node (lf 855780697969049742) (lf 981883685752750132) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 981897982156300482) (lf 6641611587432091074604) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1941733) (lf 129751499767816) (lf 1941733) (lf 1941733))) (node (node (lf 116560313385092) (lf 3309933) (lf 9224281854147646013476) (lf 116560313385092)) (node (lf 12416639155) (lf 1117024659922944112) (lf 12416639155) (lf 12416639155)) (node (lf 16174948497) (lf 9372026955618059157562) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161132188794928) (lf 8707754990291166740488) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1279072875734892573) (lf 1135014318145765392) (lf 9224281872839343685702) (lf 1279072875734892573)) (node (lf 4094074909) (lf 6346391613663047041048) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 17248698450) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084845) (lf 108863597101106) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3154436103) (lf 963859941058854942) (lf 3154436103) (lf 3154436103)) (node (lf 1614019) (lf 8855274910680699322396) (lf 1614019) (lf 1614019)) (node (lf 14832853205) (lf 1157559255659610148) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 7305793436785970806798) (lf 3408145) (lf 3408145)))) (node (node (node (lf 43433863553039) (lf 3457353) (lf 7748434236359582302234) (lf 43433863553039)) (node (lf 11879686313) (lf 1144021519950659638) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629963) (lf 7527109346167288709164) (lf 130306960629963) (lf 130306960629963)) (node (lf 16711983273) (lf 6051207670890045292552) (lf 16711983273) (lf 16711983273))) (node (node (lf 100615985504407) (lf 3408249) (lf 9224263840848648126502) (lf 100615985504407)) (node (lf 3825655849) (lf 7895891089861657165840) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158341) (lf 9372081028500401651824) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028053) (lf 91268994875406) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572614550798350) (lf 927831143637172248) (lf 9224471044914414518380) (lf 86441664369572614550798350)) (node (lf 4228341815) (lf 7600833261072361553944) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 1157516373229092878) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131196) (lf 137452242026566) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11342766245) (lf 954855490918711336) (lf 11342766245) (lf 11342766245)) (node (lf 125908377182341) (lf 7379454321087469649950) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376054863) (lf 1157536166854606898) (lf 6376054863) (lf 6376054863)) (node (lf 3244315) (lf 9002956941965119864846) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 11074084997) (lf 3309861) (lf 7231871356900223533078) (lf 11074084997)) (node (lf 1417261) (lf 1080958479508570156) (lf 1417261) (lf 1417261)) (node (lf 117661570228418) (lf 8043600158137004769310) (lf 117661570228418) (lf 117661570228418)) (node (lf 778273) (lf 1098987171535028294) (lf 778273) (lf 778273))) (node (node (lf 1187857) (lf 3277139) (lf 9003074042152501477402) (lf 1187857)) (node (lf 64325524299827) (lf 1135017068199903304) (lf 64325524299827) (lf 64325524299827)) (node (lf 14966972619) (lf 8043618181331607306286) (lf 14966972619) (lf 14966972619)) (node (lf 1639378441399271468) (lf 7305649318299359805448) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1269787) (lf 3383707) (lf 9224263847445717893170) (lf 1269787)) (node (lf 1531963) (lf 7822131135164449013776) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1098966828892192776) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 90170288537626) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 927831143905607708) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 7895918118056491204636) (lf 516153) (lf 516153)) (node (lf 138003542139035) (lf 1125988427595989014) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056881) (lf 9224047654872394416142) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13745036271623) (lf 3195187) (lf 7748524306153106620438) (lf 13745036271623)) (node (lf 3288719375) (lf 1080971124630487086) (lf 3288719375) (lf 3288719375)) (node (lf 14027399305) (lf 8043744273325080887326) (lf 14027399305) (lf 14027399305)) (node (lf 2105565) (lf 1126034055449444385) (lf 2105565) (lf 2105565))) (node (node (lf 12147990681) (lf 3318163) (lf 7305793448880598712356) (lf 12147990681)) (node (lf 16443154597) (lf 981901280086278228) (lf 16443154597) (lf 16443154597)) (node (lf 7583965257) (lf 9372080996614564446262) (lf 7583965257) (lf 7583965257)) (node (lf 16174932143) (lf 7748434226463977652232) (lf 16174932143) (lf 16174932143))) (node (node (lf 120407194820747) (lf 810737552788455440) (lf 8707773037675025088580) (lf 120407194820747)) (node (lf 138001260109979) (lf 5829873772398985314328) (lf 138001260109979) (lf 138001260109979)) (node (lf 122609976631447) (lf 17248337958) (lf 122609976631447) (lf 122609976631447)) (node (lf 13946306041455445753914) (lf 129753378816036) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 125906229502117) (lf 810737553727979550) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105535) (lf 8043564128240474112028) (lf 2105535) (lf 2105535)) (node (lf 9224371956382669815962) (lf 1125984577896005658) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 7453232281387094294542) (lf 3449251) (lf 3449251)))) (node (node (node (lf 756688309946753156) (lf 3506497) (lf 8707601877799440515098) (lf 756688309946753156)) (node (lf 3288719377) (lf 1144013272338382900) (lf 3288719377) (lf 3288719377)) (node (lf 981897982089117834) (lf 6862999537914772619308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443613413) (lf 5682236760618164142088) (lf 16443613413) (lf 16443613413))) (node (node (lf 30238650343447) (lf 3408241) (lf 9224434976534976888868) (lf 30238650343447)) (node (lf 105015642841239) (lf 1144046259834699888) (lf 105015642841239) (lf 105015642841239)) (node (lf 1522266157846528083) (lf 9372026965513663807564) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1974481) (lf 8707773004689676255240) (lf 1974481) (lf 1974481))) (node (node (lf 990895282853224602) (lf 734173610880778264) (lf 9003074066341757288518) (lf 990895282853224602)) (node (lf 8389107741) (lf 7379409281792660979736) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 17248911468) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658288700) (lf 134152364916786) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 819750800968704162) (lf 1116982328389730334) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1613893) (lf 8043681221830785957916) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 891803996489564198) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 9002893891570336563214) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9961593105864873598982) (lf 3195211) (lf 7305793443383040573466) (lf 9961593105864873598982)) (node (lf 16174686377) (lf 954865386523361338) (lf 16174686377) (lf 16174686377)) (node (lf 1062963875027697860) (lf 8855274919476792344620) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16174882985) (lf 7305586267904576503816) (lf 16174882985) (lf 16174882985))) (node (node (lf 100066162573463) (lf 3506553) (lf 9224281855247157641254) (lf 100066162573463)) (node (lf 3825639449) (lf 6862891436130552741904) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230546) (lf 9127075848) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664461493) (lf 111060204470286) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 122606218076311) (lf 1080953530968047640) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228309039) (lf 9371765728147973521432) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978123) (lf 882783596853862414) (lf 67626206978123) (lf 67626206978123)) (node (lf 2089087) (lf 137452510462026) (lf 2089087) (lf 2089087))) (node (node (lf 12416524455) (lf 1080971124227833896) (lf 12416524455) (lf 12416524455)) (node (lf 8412670172895966150788) (lf 6862963501421172195358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6375989279) (lf 1157562555134066738) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 9224470993237368012814) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1138821) (lf 3522845) (lf 7748326147769501958166) (lf 1138821)) (node (lf 12416524453) (lf 810742501865848876) (lf 12416524453) (lf 12416524453)) (node (lf 47833655336967) (lf 8043555122140730982430) (lf 47833655336967) (lf 47833655336967)) (node (lf 14967070879) (lf 1062957272856887364) (lf 14967070879) (lf 14967070879))) (node (node (lf 113810124972175) (lf 3391821) (lf 9224254827052323602458) (lf 113810124972175)) (node (lf 168229171789875) (lf 1080966176089964602) (lf 168229171789875) (lf 168229171789875)) (node (lf 43435743043599) (lf 8855337969871575646252) (lf 43435743043599) (lf 43435743043599)) (node (lf 136354744303784) (lf 9224047651573859532808) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 1253401) (lf 3277179) (lf 9224471006431507546150) (lf 1253401)) (node (lf 12416639157) (lf 7895909104260166680592) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206611) (lf 1157515273314795528) (lf 134705007206611) (lf 134705007206611)) (node (lf 1117027413064843444) (lf 84672461881366) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 7010483411371519295630) (lf 878288799225069596) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 9372062965723380514840) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 1157540562485264398) (lf 67626341195803) (lf 67626341195803)) (node (lf 2089211) (lf 137454792163436) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3457321) (lf 9224119716864478986262) (lf 1006706695)) (node (lf 59926672416805) (lf 819750800632234030) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101460473106039078920) (lf 7896044219945569435678) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1056857) (lf 1157559258209747018) (lf 1056857) (lf 1056857))) (node (node (lf 10035389090458612408334) (lf 3359063) (lf 7305658340891777351716) (lf 10035389090458612408334)) (node (lf 11363716799950966136868) (lf 1080976071694614604) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 13893165199) (lf 8043618184630142189620) (lf 13893165199) (lf 13893165199)) (node (lf 132507057627309) (lf 9224110701968642834440) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1270046982769180699) (lf 3539327) (lf 8707809056576439468082) (lf 1270046982769180699)) (node (lf 4228341787) (lf 6862963493724590800912) (lf 4228341787) (lf 4228341787)) (node (lf 12617996333166656897094) (lf 17248141326) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2040053) (lf 111061009776666) (lf 2040053) (lf 2040053))) (node (node (lf 1466531) (lf 981874339434151964) (lf 1466531) (lf 1466531)) (node (lf 499745) (lf 9371657643955939688476) (lf 499745) (lf 499745)) (node (lf 122610245001371) (lf 891797393312587802) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 7748326143371455447054) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 9002920917566147346454) (lf 40134926082057)) (node (lf 97318524477583) (lf 900827139937992756) (lf 97318524477583) (lf 97318524477583)) (node (lf 181424653697099) (lf 9372026940224896368670) (lf 181424653697099) (lf 181424653697099)) (node (lf 2105553) (lf 90169080578056) (lf 2105553) (lf 2105553))) (node (node (lf 12147990661) (lf 3490145) (lf 7453376408669798318116) (lf 12147990661)) (node (lf 34638307680295) (lf 1117010366271782998) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948559) (lf 8043735281518988918842) (lf 16174948559) (lf 16174948559)) (node (lf 139654084542638) (lf 7453367386077380771848) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 981886983818403978) (lf 918823943845543952) (lf 9224317900536851087428) (lf 981886983818403978)) (node (lf 1126003273486450842) (lf 7379400274593406222360) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14430036119) (lf 17248583748) (lf 14430036119) (lf 14430036119)) (node (lf 140204578660539) (lf 108862791794726) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1368103) (lf 900809546275553310) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 8043600157037493141532) (lf 1515697) (lf 1515697)) (node (lf 6241869853) (lf 801730896981164065) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 7231925395697705566222) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10403045515) (lf 3227973) (lf 7453232287984164061210) (lf 10403045515)) (node (lf 3288670225) (lf 927848737836482614) (lf 3288670225) (lf 3288670225)) (node (lf 59928820162629) (lf 7896017206044386557996) (lf 59928820162629) (lf 59928820162629)) (node (lf 15369543845) (lf 7305550239107557474312) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447049751) (lf 3539313) (lf 8707664934791293583398) (lf 47832447049751)) (node (lf 105015642742935) (lf 5756068777307456864272) (lf 105015642742935) (lf 105015642742935)) (node (lf 981902380739748034) (lf 9372026969911710318676) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727597867093) (lf 9224317867551502254088) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 34636696870927) (lf 783715955561054232) (lf 9224317903835385970762) (lf 34636696870927)) (node (lf 12685058221) (lf 8855148807692109463576) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 17249026170) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 129755526299716) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 26940786663461) (lf 810740302842593320) (lf 26940786663461) (lf 26940786663461)) (node (lf 1459212463857270853) (lf 9298140883638609985564) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353181) (lf 1157554857747251238) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 9002902898769591320590) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597579) (lf 3473695) (lf 7231862349700968775702) (lf 1597579)) (node (lf 6789194545579406164104) (lf 918828892922937388) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302181895) (lf 7527055295275178770462) (lf 5302181895) (lf 5302181895)) (node (lf 17114587343) (lf 909835981346619425) (lf 17114587343) (lf 17114587343))) (node (node (lf 113811198697611) (lf 3408207) (lf 9002902905366661087258) (lf 113811198697611)) (node (lf 100067639189666) (lf 918844286085726280) (lf 100067639189666) (lf 100067639189666)) (node (lf 14027448523) (lf 7896134299634698403884) (lf 14027448523) (lf 14027448523)) (node (lf 68727060930637) (lf 7305604282303086018568) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573028833030774792) (lf 3391869) (lf 8707746006181656166450) (lf 10330573028833030774792)) (node (lf 12416622761) (lf 6198817656675055681552) (lf 12416622761) (lf 12416622761)) (node (lf 16443416787) (lf 891787497707937800) (lf 16443416787) (lf 16443416787)) (node (lf 16711868599) (lf 107762206408726) (lf 16711868599) (lf 16711868599))) (node (node (lf 8191210140627843072142) (lf 810737553593761820) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 6420178592157042720796) (lf 17114325179) (lf 17114325179)) (node (lf 67626072629275) (lf 738672804677034006) (lf 67626072629275) (lf 67626072629275)) (node (lf 17114816703) (lf 6567716508253387145230) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1543626759) (lf 3195179) (lf 9002812831175090257942) (lf 1543626759)) (node (lf 103365905588388) (lf 918829992434565166) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912455614601) (lf 9297996769550045495326) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827037) (lf 1157562556744679498) (lf 1827037) (lf 1827037))) (node (node (lf 114908697059465) (lf 3539287) (lf 9002758795676143108132) (lf 114908697059465)) (node (lf 12148170917) (lf 963883580894396494) (lf 12148170917) (lf 12148170917)) (node (lf 5436465229) (lf 8043618185729653817398) (lf 5436465229) (lf 5436465229)) (node (lf 1135039063399366860) (lf 7453232278088559411208) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 87421711769739) (lf 734173610343907344) (lf 9224434984231558283314) (lf 87421711769739)) (node (lf 67623924949019) (lf 8855211853688846254096) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384979) (lf 10335035418) (lf 14564384979) (lf 14564384979)) (node (lf 16712114361) (lf 137449289236506) (lf 16712114361) (lf 16712114361))) (node (node (lf 29139809902597) (lf 1116982328255512604) (lf 29139809902597) (lf 29139809902597)) (node (lf 401441) (lf 6862963500321660567580) (lf 401441) (lf 401441)) (node (lf 138003407855771) (lf 1157536165243994138) (lf 138003407855771) (lf 138003407855771)) (node (lf 3260675) (lf 6125057700878335901710) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92918464454789) (lf 3359035) (lf 9224470997635414523926) (lf 92918464454789)) (node (lf 12819226791) (lf 954862087988478004) (lf 12819226791) (lf 12819226791)) (node (lf 113813212455051) (lf 8043618178033072422952) (lf 113813212455051) (lf 113813212455051)) (node (lf 1876131) (lf 108860778528776) (lf 1876131) (lf 1876131))) (node (node (lf 98966516727940) (lf 3424615) (lf 9224263839749136498724) (lf 98966516727940)) (node (lf 11437260579666835849238) (lf 1117012565295038554) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14027432081) (lf 9150566947541339553850) (lf 14027432081) (lf 14027432081)) (node (lf 1657395039200706608) (lf 9224254817156718952456) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 1279072873855819802) (lf 981891930814890000) (lf 7748542346939895201862) (lf 1279072873855819802)) (node (lf 4094124077) (lf 8043483061248158040088) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 17248600134) (lf 5973401673) (lf 5973401673)) (node (lf 138555311210682) (lf 134151559610406) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 3691323431) (lf 927831144039825438) (lf 3691323431) (lf 3691323431)) (node (lf 2105521) (lf 7822257242551085383708) (lf 2105521) (lf 2105521)) (node (lf 8389369933) (lf 909817295487451172) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 8707664921597154050062) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171471) (lf 3211591) (lf 7231925402294775332890) (lf 1171471)) (node (lf 11879702697) (lf 1116992774085738550) (lf 11879702697) (lf 11879702697)) (node (lf 130306155323595) (lf 9371756731943835041836) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175112393) (lf 9002650693891923230728) (lf 16175112393) (lf 16175112393))) (node (node (lf 10256777044238889312262) (lf 3342709) (lf 7453376409769309945894) (lf 10256777044238889312262)) (node (lf 7010591510958326464662) (lf 6420151563962208682000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 9298239996915272777818) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768852) (lf 82472901722126) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 86440483642843358226989070) (lf 878304192119652376) (lf 9003074072938827055186) (lf 86440483642843358226989070)) (node (lf 16980091053) (lf 6862963498122637312024) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 738668406630522894) (lf 14564368537) (lf 14564368537)) (node (lf 139104664527037) (lf 115462009143366) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10920724719606218145800) (lf 900812295390167080) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 117111747322053) (lf 6346436652957855711262) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087631) (lf 1157533967831318578) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 9002920913168100835342) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 4630585349) (lf 3195173) (lf 9002749780780306956310) (lf 4630585349)) (node (lf 19998818348) (lf 954857689941966892) (lf 19998818348) (lf 19998818348)) (node (lf 963883583378350274) (lf 7379508364282998194206) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778329) (lf 945864784204152902) (lf 778329) (lf 778329))) (node (node (lf 927837190414786698) (lf 3162451) (lf 8707809043382299934746) (lf 927837190414786698)) (node (lf 31339638579237) (lf 981894680869027912) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448463) (lf 9150666019036560490540) (lf 14027448463) (lf 14027448463)) (node (lf 1639378441600868428) (lf 6125057697579801018376) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 12416393353) (lf 3506557) (lf 7748524321546269409330) (lf 12416393353)) (node (lf 16711622825) (lf 6862900443329807499280) (lf 16711622825) (lf 16711622825)) (node (lf 16443482325) (lf 1157536164036034568) (lf 16443482325) (lf 16443482325)) (node (lf 16644751542) (lf 129752439291926) (lf 16644751542) (lf 16644751542))) (node (node (lf 270361) (lf 900809546141335580) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 7526983236581629083676) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139091) (lf 1062938032812687382) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056895) (lf 7748308128972945932302) (lf 1056895) (lf 1056895)))) (node (node (node (lf 4764917767) (lf 3326251) (lf 8707745990788493377558) (lf 4764917767)) (node (lf 129754989961380) (lf 963865988708352046) (lf 129754989961380) (lf 129754989961380)) (node (lf 14027399365) (lf 7896134291938117009438) (lf 14027399365) (lf 14027399365)) (node (lf 1826977) (lf 1098993766457311314) (lf 1826977) (lf 1826977))) (node (node (lf 936845490254913678) (lf 3440987) (lf 7453286336677250744356) (lf 936845490254913678)) (node (lf 16443187381) (lf 1144027565989544014) (lf 16443187381) (lf 16443187381)) (node (lf 5436448841) (lf 8043744286519220420662) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413527748780) (lf 7231925392399170682888) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 120407060603019) (lf 774708755769425936) (lf 8707755023276515573828) (lf 120407060603019)) (node (lf 138001394393243) (lf 7896134284241535614992) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384919) (lf 11007172644) (lf 14564384919) (lf 14564384919)) (node (lf 69827377979451) (lf 108862657576996) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1315079681447600132) (lf 774708756708950046) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1564857) (lf 9297933718055750565916) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 1157559254988521498) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326211) (lf 9002749776382260445198) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110511187435657) (lf 3408193) (lf 7305649328194964455450) (lf 110511187435657)) (node (lf 1450033) (lf 1080962877555081268) (lf 1450033) (lf 1450033)) (node (lf 8043708269824413548682) (lf 6862972516317008347180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 134149546344456) (lf 2007269) (lf 2007269))) (node (node (lf 116560313417860) (lf 3342701) (lf 8707809048879858073636) (lf 116560313417860)) (node (lf 101717107859607) (lf 1135039058432458864) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855378520966094717072) (lf 9372080998813587701818) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974509) (lf 9002902895471056437256) (lf 1974509) (lf 1974509))) (node (node (lf 12684861595) (lf 1144003925214478352) (lf 8707809067571555745862) (lf 12684861595)) (node (lf 8389107765) (lf 6420178589958019465240) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 15838576673) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019261) (lf 111062620389426) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3691307015) (lf 981874339568369694) (lf 3691307015) (lf 3691307015)) (node (lf 1630403) (lf 9150422815860589019164) (lf 1630403) (lf 1630403)) (node (lf 14832853197) (lf 882796790993436705) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 7453367389375915655182) (lf 3440913) (lf 3440913)))) (node (node (node (lf 43432789794823) (lf 3490121) (lf 8707664928194223816730) (lf 43432789794823)) (node (lf 11879686289) (lf 900822190994817082) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629957) (lf 7822257251347178405932) (lf 130306960629957) (lf 130306960629957)) (node (lf 15369576617) (lf 6124994647185017716744) (lf 15369576617) (lf 15369576617))) (node (node (lf 118208171548823) (lf 3424633) (lf 7748542329347709157414) (lf 118208171548823)) (node (lf 3825655833) (lf 5829873768000938803216) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610181) (lf 9372081032898448162936) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028021) (lf 97866064740366) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664369572614550765582) (lf 954852741401444376) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341807) (lf 7895981166252251250712) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 801718802353233934) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 115462277578826) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 97318121824393) (lf 963862690173468712) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 8043537107742221467678) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523604055) (lf 945853783786012705) (lf 8523604055) (lf 8523604055)) (node (lf 3277083) (lf 9224317870850037137422) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 13221568645) (lf 3326245) (lf 7305658333195195957270) (lf 13221568645)) (node (lf 3288703013) (lf 1116987276527599660) (lf 3288703013) (lf 3288703013)) (node (lf 1646665) (lf 7379535385880762466334) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 1157562556476244038) (lf 761945) (lf 761945))) (node (node (lf 26939175854089) (lf 3293523) (lf 9224434971037418749978) (lf 26939175854089)) (node (lf 64324987412517) (lf 1144024267454660680) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609439694991) (lf 9297996778346138517550) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091621) (lf 7453223270889304653832) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 32437673631771) (lf 3408255) (lf 7748542335944778924082) (lf 32437673631771)) (node (lf 33539064487963) (lf 8043492064049366286352) (lf 33539064487963) (lf 33539064487963)) (node (lf 48934106587207) (lf 1157559253780561928) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693423836756607064) (lf 91269800181786) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 1319065) (lf 927848736091652124) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 8043492070646436053020) (lf 516145) (lf 516145)) (node (lf 122610245066955) (lf 738675003700289562) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 6051225688587089690638) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13745036271621) (lf 3227955) (lf 8707754997987748134934) (lf 13745036271621)) (node (lf 4228243495) (lf 1116988376039227438) (lf 4228243495) (lf 4228243495)) (node (lf 14564270217) (lf 8855419026968287068190) (lf 14564270217) (lf 14564270217)) (node (lf 1810593) (lf 1126034055919255668) (lf 1810593) (lf 1810593))) (node (node (lf 14295474329) (lf 3375457) (lf 7453367401470543560740) (lf 14295474329)) (node (lf 9002857885867424759972) (lf 1117009266760155220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436416017) (lf 8043681238323460374586) (lf 5436416017) (lf 5436416017)) (node (lf 17114456239) (lf 8707664918298619166728) (lf 17114456239) (lf 17114456239))) (node (node (lf 120409073901723) (lf 878300893047848976) (lf 9002920942854914785348) (lf 120409073901723)) (node (lf 855787295844221082) (lf 6198808653873847435288) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430134471) (lf 11946696754) (lf 14430134471) (lf 14430134471)) (node (lf 1702428837122097210) (lf 134151425392676) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 6641602578041397330052) (lf 878300893987373086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548473) (lf 8855220867485170778140) (lf 1548473) (lf 1548473)) (node (lf 1810525) (lf 1157562553523453978) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 7748380186566983991310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900803498022609028) (lf 3522881) (lf 9002749782979330211866) (lf 900803498022609028)) (node (lf 7583703087) (lf 1144021519816441908) (lf 7583703087) (lf 7583703087)) (node (lf 1679437) (lf 7379508371979579588652) (lf 1679437) (lf 1679437)) (node (lf 15906676933) (lf 6051171642093026263048) (lf 15906676933) (lf 15906676933))) (node (node (lf 47830836387863) (lf 3441009) (lf 7231925408891845099558) (lf 47830836387863)) (node (lf 12819292339) (lf 1135043456478969976) (lf 12819292339) (lf 12819292339)) (node (lf 185823237144659) (lf 9372062994310682837068) (lf 185823237144659) (lf 185823237144659)) (node (lf 1974449) (lf 9002920909869565952008) (lf 1974449) (lf 1974449))) (node (node (lf 1302559) (lf 878288798956634136) (lf 9224434995226674561094) (lf 1302559)) (node (lf 12685107381) (lf 7526983234382605828120) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 16375513121) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 137450899849266) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 95668787273890) (lf 1134996726899245086) (lf 95668787273890) (lf 95668787273890)) (node (lf 46734412161093) (lf 8043699236229295472668) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 909818394999078950) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 9224254820455253835790) (lf 3211543) (lf 3211543)))) (node (node (node (lf 87420906365067) (lf 3244363) (lf 7453367395972985421850) (lf 87420906365067)) (node (lf 16174686353) (lf 954870335869190202) (lf 16174686353) (lf 16174686353)) (node (lf 1062970472298815690) (lf 9150422824656682041388) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16711753897) (lf 7453160220494521352200) (lf 16711753897) (lf 16711753897))) (node (node (lf 117658348617879) (lf 3539321) (lf 8707809049979369701414) (lf 117658348617879)) (node (lf 8120639541) (lf 7379400270195359711248) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230532) (lf 10805641224) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664330421) (lf 115458251046926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 105014032031887) (lf 1116982327987077144) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 8043618169236979400728) (lf 4228309023) (lf 4228309023)) (node (lf 51133398212635) (lf 1157532865903755278) (lf 51133398212635) (lf 51133398212635)) (node (lf 1720445434923532350) (lf 129756465823826) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 11342766217) (lf 1116985077504344104) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 7379472335485979164702) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 1157533969039278148) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 6051225692985136201750) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1335429) (lf 3359007) (lf 8707556839604143472662) (lf 1335429)) (node (lf 11342749833) (lf 878300894926897196) (lf 11342749833) (lf 11342749833)) (node (lf 4899528711) (lf 8855211861385427648542) (lf 4899528711) (lf 4899528711)) (node (lf 14967038159) (lf 1157554859760517188) (lf 14967038159) (lf 14967038159))) (node (node (lf 113811198713999) (lf 3457357) (lf 7453376403172240179226) (lf 113811198713999)) (node (lf 168229171806259) (lf 1116994973108994106) (lf 168229171806259) (lf 168229171806259)) (node (lf 12322848423588720623630) (lf 9150485875051465343020) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 136355549610152) (lf 6051225685288554807304) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 10330428900450345598984) (lf 3309947) (lf 7305793456577180106802) (lf 10330428900450345598984)) (node (lf 12416639145) (lf 8043483056850111528976) (lf 12416639145) (lf 12416639145)) (node (lf 14832804051) (lf 801715503818350600) (lf 14832804051) (lf 14832804051)) (node (lf 1135041811574325428) (lf 90170020102166) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8191075032088930599054) (lf 756694358065217564) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 9372080980121890029592) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 1157554856136638478) (lf 67626072694859) (lf 67626072694859)) (node (lf 17114816735) (lf 137455329034356) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 1543577607) (lf 3506473) (lf 7231925400095752077334) (lf 1543577607)) (node (lf 59927477723173) (lf 878301994572759086) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512069) (lf 8043618172535514284062) (lf 13490512069) (lf 13490512069)) (node (lf 729121) (lf 1126010965704917025) (lf 729121) (lf 729121))) (node (node (lf 82209907429036952849072136) (lf 3408215) (lf 7453232293481722200100) (lf 82209907429036952849072136)) (node (lf 101716973740197) (lf 1117004868713644108) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966972559) (lf 9371864822732938641460) (lf 14966972559) (lf 14966972559)) (node (lf 139104127590605) (lf 6567788562548890320904) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1270064574955225115) (lf 734170311808974864) (lf 9002956961756329164850) (lf 1270064574955225115)) (node (lf 8254906427) (lf 7379472327789397770256) (lf 8254906427) (lf 8254906427)) (node (lf 12617996333166656897046) (lf 10066599958) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2040025) (lf 115459056353306) (lf 2040025) (lf 2040025))) (node (node (lf 1351717) (lf 981891931620196380) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 6862945485923151052828) (lf 466993) (lf 466993)) (node (lf 138003676356763) (lf 891801247240732698) (lf 138003676356763) (lf 138003676356763)) (node (lf 3195139) (lf 8707556835206096961550) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605864921497911300) (lf 3424565) (lf 9224281846451064619030) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 918833290969448500) (lf 11879702695) (lf 11879702695)) (node (lf 181425459003467) (lf 9372080983420424912926) (lf 181425459003467) (lf 181425459003467)) (node (lf 1712289) (lf 91268592222216) (lf 1712289) (lf 1712289))) (node (node (lf 14295474309) (lf 3514795) (lf 7748524313849688014884) (lf 14295474309)) (node (lf 34638307680279) (lf 1135024764781297750) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027448465) (lf 8043744288718243676218) (lf 14027448465) (lf 14027448465)) (node (lf 17047339182) (lf 7748515291257270468616) (lf 17047339182) (lf 17047339182))) (node (node (lf 981886983952621706) (lf 927831143100301328) (lf 9003074065242245660740) (lf 981886983952621706)) (node (lf 1126004372998078618) (lf 7526974227183351070744) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8191327264458147414166) (lf 13288128545) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139654890217690) (lf 111061815083046) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 30239724216359) (lf 900827138461597726) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515681) (lf 7379535384781250838556) (lf 1515681) (lf 1515681)) (node (lf 6241820749) (lf 1157532867380150308) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 7305712371992677990414) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624270987) (lf 3260741) (lf 7748380193164053757978) (lf 13624270987)) (node (lf 7583703081) (lf 963870386754863158) (lf 7583703081) (lf 7583703081)) (node (lf 12249124504285802504266) (lf 8043591158634331406380) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 581671) (lf 7453124191697502322696) (lf 581671) (lf 581671))) (node (node (lf 47832446984199) (lf 3178869) (lf 7453367402570055188518) (lf 47832446984199)) (node (lf 12819292327) (lf 5829855753602429288464) (lf 12819292327) (lf 12819292327)) (node (lf 117661972979906) (lf 9372081013107238862932) (lf 117661972979906) (lf 117661972979906)) (node (lf 68727597867061) (lf 9003074032256896827400) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 52228882915343) (lf 878297595049787416) (lf 9003074068540780544074) (lf 52228882915343)) (node (lf 12685058205) (lf 9297870665461944008728) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 1157507577135939598) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180253) (lf 134153572876356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31338833174565) (lf 819747502097350696) (lf 31338833174565) (lf 31338833174565)) (node (lf 1459208065542299652) (lf 9371927859933582409756) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 9298154428528259072156) (lf 1125991177113255974) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408153) (lf 9224263827654508593166) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 106663500660868) (lf 3490079) (lf 7305649325995941199894) (lf 106663500660868)) (node (lf 3959808045) (lf 918841537910636588) (lf 3959808045) (lf 3959808045)) (node (lf 5839052807) (lf 7822203200455068467230) (lf 5839052807) (lf 5839052807)) (node (lf 14966972575) (lf 909835987185123398) (lf 14966972575) (lf 14966972575))) (node (node (lf 113811198828687) (lf 3440975) (lf 9224263834251578359834) (lf 113811198828687)) (node (lf 102266662445218) (lf 918844288233209928) (lf 102266662445218) (lf 102266662445218)) (node (lf 114912858300559) (lf 8043708252224643252268) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 7453178234893030866952) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893321) (lf 3416479) (lf 9002893911361545863218) (lf 10268893321)) (node (lf 12416622745) (lf 6346391609265000529936) (lf 12416622745) (lf 12416622745)) (node (lf 14564368581) (lf 891801246032773128) (lf 14564368581) (lf 14564368581)) (node (lf 17114521783) (lf 108861718052886) (lf 17114521783) (lf 17114521783))) (node (node (lf 1318945) (lf 819744752848519196) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 6641539521041959993372) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961242) (lf 1157522970835828758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089183) (lf 7231799294908138962958) (lf 2089183) (lf 2089183)))) (node (node (node (lf 2617368583) (lf 3244331) (lf 7305793441184017317910) (lf 2617368583)) (node (lf 1062952877965025444) (lf 927837191689322542) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14564270279) (lf 9371783745845017919518) (lf 14564270279) (lf 14564270279)) (node (lf 1827033) (lf 1062964968028782625) (lf 1827033) (lf 1827033))) (node (node (lf 114910844559503) (lf 3178841) (lf 9224119724561060380708) (lf 114910844559503)) (node (lf 134702322573477) (lf 981897979403911246) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436465225) (lf 9371846809433940754486) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399366828) (lf 8707610875103090622472) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 102815008792731) (lf 878288798419763216) (lf 9224471013028577312818) (lf 102815008792731)) (node (lf 8254873627) (lf 9150359758868735950864) (lf 8254873627) (lf 8254873627)) (node (lf 119311441748119) (lf 10805788698) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 91270471270436) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 29140078338053) (lf 1134996726765027356) (lf 29140078338053) (lf 29140078338053)) (node (lf 1056817) (lf 7379472334386467536924) (lf 1056817) (lf 1056817)) (node (lf 138003407790235) (lf 945840589646340122) (lf 138003407790235) (lf 138003407790235)) (node (lf 3285391) (lf 7231862345302922264590) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110510650499205) (lf 3506491) (lf 6125057707475405668378) (lf 110510650499205)) (node (lf 11745419407) (lf 954870335466537012) (lf 11745419407) (lf 11745419407)) (node (lf 120410282221707) (lf 9372026945722454507560) (lf 120410282221707) (lf 120410282221707)) (node (lf 1597603) (lf 111059801817096) (lf 1597603) (lf 1597603))) (node (node (lf 116558702772356) (lf 3178861) (lf 7748542328248197529636) (lf 116558702772356)) (node (lf 101717107957927) (lf 1135026963804553306) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948553) (lf 9298140900131284402234) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132188794928) (lf 7453376393276635529224) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10478164998020239958042) (lf 1116982327450206224) (lf 8707773038774536716358) (lf 10478164998020239958042)) (node (lf 4094124061) (lf 8855139800492854706200) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 13557309514) (lf 8120901719) (lf 8120901719)) (node (lf 139654822838458) (lf 137450094542886) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 2751782919) (lf 954852741804097566) (lf 2751782919) (lf 2751782919)) (node (lf 2105505) (lf 7896044218846057807900) (lf 2105505) (lf 2105505)) (node (lf 6241755165) (lf 1157536165915082788) (lf 6241755165) (lf 6241755165)) (node (lf 3260687) (lf 9002812826777043746830) (lf 3260687) (lf 3260687)))) (node (node (node (lf 25840603766799) (lf 3342663) (lf 7305712378589747757082) (lf 25840603766799)) (node (lf 11879702673) (lf 1135007172595253302) (lf 11879702673) (lf 11879702673)) (node (lf 121509793849541) (lf 9371765739143089799212) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175112361) (lf 9224011622776840503304) (lf 16175112361) (lf 16175112361))) (node (node (lf 84023517546408279848181766) (lf 3252619) (lf 8707755006783841157158) (lf 84023517546408279848181766)) (node (lf 1515577) (lf 6641512492847125954576) (lf 1515577) (lf 1515577)) (node (lf 48933972369477) (lf 9372026973210245202010) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675405039931916340) (lf 84671925010446) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 86441664234464075638292494) (lf 900809545872900120) (lf 9224435001823744327762) (lf 86441664234464075638292494)) (node (lf 16980091037) (lf 7379472332187444281368) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 1157515273717448718) (lf 16711885001) (lf 16711885001)) (node (lf 139104664395965) (lf 129755660517446) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10920724719606218129416) (lf 918826693899681832) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 125908377247941) (lf 6641584558137745408030) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604059) (lf 909824986230177825) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 9224281842053018107918) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 4630814725) (lf 3227941) (lf 9224110709665224228886) (lf 4630814725)) (node (lf 19998916652) (lf 963864889196724268) (lf 19998916652) (lf 19998916652)) (node (lf 113263121064130) (lf 8043591150937750011934) (lf 113263121064130) (lf 113263121064130)) (node (lf 778321) (lf 1157540566243360838) (lf 778321) (lf 778321))) (node (node (lf 927837191354318991) (lf 3195219) (lf 9002956948562189631514) (lf 927837191354318991)) (node (lf 64325255864371) (lf 1080973872671359048) (lf 64325255864371) (lf 64325255864371)) (node (lf 13893198023) (lf 9372026947921477763116) (lf 13893198023) (lf 13893198023)) (node (lf 1639378441600868396) (lf 6567779555349635563528) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 14563877001) (lf 3539325) (lf 8707755013380910923826) (lf 14563877001)) (node (lf 16711622809) (lf 7379409277394614468624) (lf 16711622809) (lf 16711622809)) (node (lf 16443416773) (lf 945844441561317384) (lf 16443416773) (lf 16443416773)) (node (lf 139654621479094) (lf 134150485868566) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 270353) (lf 900827138327379996) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 7600770212876601507868) (lf 17114325167) (lf 17114325167)) (node (lf 121510733439131) (lf 1098966829831716886) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 8707538820807587446798) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 9224254824853300346902) (lf 4765048839)) (node (lf 1062952877965025444) (lf 981880387217866798) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14564270277) (lf 8043708244528061857822) (lf 14564270277) (lf 14564270277)) (node (lf 1810649) (lf 1157559260491448428) (lf 1810649) (lf 1810649))) (node (node (lf 7674638256168252850312) (lf 3490139) (lf 7748434241857140441124) (lf 7674638256168252850312)) (node (lf 12685058213) (lf 963886881576763476) (lf 12685058213) (lf 12685058213)) (node (lf 7583965261) (lf 9372026953419035902006) (lf 7583965261) (lf 7583965261)) (node (lf 17114734799) (lf 7305712368694143107080) (lf 17114734799) (lf 17114734799))) (node (node (lf 120409073885339) (lf 878296495001272336) (lf 9002902928456405270596) (lf 120409073885339)) (node (lf 138001528610995) (lf 9372026932528314974224) (lf 138001528610995) (lf 138001528610995)) (node (lf 122609976631495) (lf 17248321572) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727731871803) (lf 111061680865316) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99517413531813) (lf 878296495940796446) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564849) (lf 6862972507520915324956) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029609626) (lf 1125984577425514522) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 6567788565847425204238) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 3440961) (lf 7453223280784909303834) (lf 110512261177481)) (node (lf 3288719405) (lf 1116991674574110772) (lf 3288719405) (lf 3288719405)) (node (lf 927853687049044106) (lf 7600842279266732589100) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1876165) (lf 137448081276936) (lf 1876165) (lf 1876165))) (node (node (lf 1237015) (lf 3285391) (lf 9002956954059747770404) (lf 1237015)) (node (lf 12416639143) (lf 1135039060579942512) (lf 12416639143) (lf 12416639143)) (node (lf 1728595) (lf 9372026963314640552008) (lf 1728595) (lf 1728595)) (node (lf 16175177937) (lf 9224263824355973709832) (lf 16175177937) (lf 16175177937))) (node (node (lf 14832345243) (lf 734172511369134104) (lf 9002956972751445442630) (lf 14832345243)) (node (lf 4094009373) (lf 6641539518842936737816) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 15839010924) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366077) (lf 115460666966066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10846928735012546469894) (lf 981891931754414110) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1663171) (lf 9297996768450533867548) (lf 1663171) (lf 1663171)) (node (lf 16980353243) (lf 1157532867514368038) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 7748515294555805351950) (lf 3457297) (lf 3457297)))) (node (node (node (lf 43433863667727) (lf 3539273) (lf 9002812833374113513498) (lf 43433863667727)) (node (lf 16174686381) (lf 918836589504331834) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 7896044227642150830124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712081609) (lf 6567716504954852261896) (lf 16712081609) (lf 16712081609))) (node (node (lf 118209782161559) (lf 3449251) (lf 8707773021182350671910) (lf 118209782161559)) (node (lf 8120639543) (lf 6198808649475800924176) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045637) (lf 1319041) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641074869) (lf 107761669537806) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87421577519247) (lf 963859940656201752) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 8043555118842196099096) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278219) (lf 801718807654973454) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513899808129212) (lf 129755928952906) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11879653543) (lf 981877088682983464) (lf 11879653543) (lf 11879653543)) (node (lf 8412634141899923931268) (lf 6420241643651337650206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376054815) (lf 945853786940391474) (lf 6376054815) (lf 6376054815)) (node (lf 3293467) (lf 9003074035555431710734) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1351813) (lf 3211559) (lf 7453232285785140805654) (lf 1351813)) (node (lf 7315267629) (lf 1135001675037114412) (lf 7315267629) (lf 7315267629)) (node (lf 40136939708425) (lf 7527109338470707314718) (lf 40136939708425) (lf 40136939708425)) (node (lf 761937) (lf 945866983227408458) (lf 761937) (lf 761937))) (node (node (lf 44531361898505) (lf 3342675) (lf 9224470999834437779482) (lf 44531361898505)) (node (lf 64325255864357) (lf 927853686511222860) (lf 64325255864357) (lf 64325255864357)) (node (lf 13893197967) (lf 9371783754641110941742) (lf 13893197967) (lf 13893197967)) (node (lf 132507057823949) (lf 7748371176069194350600) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 50029859676187) (lf 3441023) (lf 8707773027779420438578) (lf 50029859676187)) (node (lf 4094124059) (lf 8855148803294062952464) (lf 4094124059) (lf 4094124059)) (node (lf 48934106587159) (lf 1125988426656464904) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710125068344) (lf 97866870046746) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1319057) (lf 954852741669879836) (lf 1319057) (lf 1319057)) (node (lf 516129) (lf 8855148809891132719132) (lf 516129) (lf 516129)) (node (lf 138003676356819) (lf 747686059164614682) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 6125012664882062114830) (lf 2105597) (lf 2105597)))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 9002902903167637831702) (lf 22541666230281)) (node (lf 3154436111) (lf 1144009973803499566) (lf 3154436111) (lf 3154436111)) (node (lf 7969930299079227113608) (lf 9150566932148176764958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1777873) (lf 78074452492296) (lf 1777873) (lf 1777873))) (node (node (lf 12147957893) (lf 3408225) (lf 7748515306650433257508) (lf 12147957893)) (node (lf 1499191) (lf 1135023665269669972) (lf 1499191) (lf 1499191)) (node (lf 7583965201) (lf 8043699252721969889338) (lf 7583965201) (lf 7583965201)) (node (lf 17047617742) (lf 9002812823478508863496) (lf 17047617742) (lf 17047617742))) (node (node (lf 837756402579759242) (lf 819744752043212816) (lf 9224281871739832057924) (lf 837756402579759242)) (node (lf 1126004373065261234) (lf 6346382606463792283672) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 118211661586583) (lf 13153894433) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936633724986) (lf 137449960325156) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 8412490009117514285188) (lf 819744752982736926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548465) (lf 6862999529118679597084) (lf 1548465) (lf 1548465)) (node (lf 6241869909) (lf 747687700647411745) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 8707610878401625505806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294115631236) (lf 3547567) (lf 9224110711864247484442) (lf 900812294115631236)) (node (lf 3288703017) (lf 837769597188259894) (lf 3288703017) (lf 3288703017)) (node (lf 44535388921925) (lf 7527082324569524437036) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676901) (lf 6124958618387998687240) (lf 15906676901) (lf 15906676901))) (node (node (lf 47832447000599) (lf 3457393) (lf 7305712385186817523750) (lf 47832447000599)) (node (lf 100617327796375) (lf 1144050655733727352) (lf 100617327796375) (lf 100617327796375)) (node (lf 185823505580115) (lf 9372081008709192351820) (lf 185823505580115) (lf 185823505580115)) (node (lf 16174948529) (lf 9224281838754483224584) (lf 16174948529) (lf 16174948529))) (node (node (lf 17044242358287) (lf 756694357796782104) (lf 9224471024023693590598) (lf 17044242358287)) (node (lf 12685107373) (lf 7600770210677578252312) (lf 12685107373) (lf 12685107373)) (node (lf 103972048106303450790821912) (lf 16375881844) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 114852675792886373586534460) (lf 108864805060676) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100066833784994) (lf 1144003926154002462) (lf 100066833784994) (lf 100066833784994)) (node (lf 42336097181701) (lf 7896134290838605381660) (lf 42336097181701) (lf 42336097181701)) (node (lf 14832803997) (lf 1157536166049300518) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 7453376396575170412558) (lf 3227927) (lf 3227927)))) (node (node (node (lf 96216999387275) (lf 3260747) (lf 7748515301152875118618) (lf 96216999387275)) (node (lf 1466419) (lf 963872585778118714) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464516) (lf 9297996777246626889772) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136355549839560) (lf 7748308125674411048968) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 117659959230615) (lf 3187075) (lf 9002956955159259398182) (lf 117659959230615)) (node (lf 3825541145) (lf 7526974222785304559632) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 9127862280) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982748884) (lf 129751902421006) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 122606218076303) (lf 1134996726496591896) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341879) (lf 7896134288639582126104) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978075) (lf 891790796242821134) (lf 67626206978075) (lf 67626206978075)) (node (lf 14093889002893577273406) (lf 134154512400466) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 97318121808009) (lf 1134999476013858856) (lf 97318121808009) (lf 97318121808009)) (node (lf 47834058006599) (lf 7527046288075924013086) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070935) (lf 909834881834975265) (lf 14967070935) (lf 14967070935)) (node (lf 3440925) (lf 7231817313704694988822) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p40626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c7038cbaa57732cc539879d0f4632dc3d08cb925361e7c65d8c6f0d1e38dc703c6e70186328a659c7a30f42228495d4a738f3a22845398cb300424872659c79f0f3a32ec65987a3196e2284657929b0c8a18ec703848119614b0e3d187a12577195433f4e078d1a0f7470352b58cc2312e01083fa91431e7445092bb1961228694d86450c764af43ce87a119724ad4625830125361e7c65d87930c8a18ec65986e50aaa172439188f30f72228427e92bf87b6120295ad2b525364afc71b86450c7619d495e87a10f3e1bfa960c01507cd4afe94d879d0f4232e43cf8cbb0c8a18ec3728cb3257b0fb424052b5a536191431d84810f3a1e7c65d92b50f4232e43c983db07da32cc37285550b921c8c47987b9114213f295dc79d0f4632dc3cf8cbb0d1a4a6c6ad52b982b64ade034800ea56b1e743d18cb70f3e32ec3478c6f25361e8465c83cd07860c0417e8c4b194606dc11b52b388721202958c5550e454a6e329929aa55f23cc39052ad84d212fc36952ab86aa1d7a954c35b0ba21c8c3af92a791e62436487890ca54b19141e783cd01714a8e37285550b921c8c27d923511e54a7e00b929f07d54a863d087a30d014a7e435881d03694a7640d8869917621a294dc79d14e229cc3285299908e23dc48852978f821fba94ac1a506760a42949c64d0521462e331918aa5230cac8d1528f80ca051a946c7a30f3e1ab2945c33f028d4a26270889b8006226c46b87aca50f1e8c3ce86bea50b0cec09f528382ee0502940c7a10f3a1c423e2c8ff0f8949fe29f91bca4fb0194007527b8b0e137a93cc79d0c1a192209ac5d9026a056a93bc38b0272062a93ac5c50bd649ca5dad27506a20d345da5275975a0d645eb525589924952939d23902a549c63ce86c0a3fb130c00791fd07a610fa937c3bb0c66062a936c133001d49ae32b83faa4d304d400752378c5648dc27e52658f2a16fc39c877f8c5649943bf52678c564744932d2271179494e0cd9252a4c70f642a352538bb2494a422c845054924661c792628f871f0c48c91d0a4c709b4930c1d904a5497e0cd8361070e0f4292ec19b02b5496e1c7828f247545de1e283b522ed496632c81c0a4af09ac119525587da10fa929c6010c9149466a08d4507a1493e319863507a149361f685db08f1492e2e985d507f5492622584a8a48f21541d85245889611f2921c3d307f148a691483b0a48306840d1820c970b1e543cc8b84a47f0cac143523d8f82232291dc1d905d923d63dd88f4a47318ac3fe890f117d052e901814aa463066c9185237917e48d648788a0918b1efc462862aa467066c2ef815aa463178c0ad522f8c5e12a2916c20f024948ae1d891d12453214c913c91b12311f7648087dca44b08340f0c1a303c1488e86c858921a5488626f921f825622643f9c8ef0fe5487632b83f8a437197c11952198a2e0af243dc87b0fb9485e1398365036e485669b8d3507a1484e1398365036e08b2908c19d23da19041e8520f82a60a943ff920d91ee211a905c1b724130d9415e5207861a0332902c6530ca106160cc8184a407200c1d887bf10b548063c686c0a3ff0e1c19e51fd87aa003a8e3c3d3238d46ce27091b30fb947ee46b8830a3f315b48f651f7855a03328fac445230f461c10b51f38cae19428f8c65d0ca147be0ce8571023147b60ce8118a3d7121489951e983320e2c0c2487b920221ea8f3c011001d479626f91e3888e478643e8898a39f0d6c8e751df91de1f323c1c7950bea1e0a8eec6590ca1213648d884ca3b70f5424b845aa3b31e1438c441587aa10528ebc7850d7d47563ca85f90f05474e8e58696a3a31e543c151cf8f2e17441d8815310aa473648787fca3971e6c36891c98762237c4708858a38f142c27447af82561fd43d7887f0891471644c890391de240a8e1c62b1162246c45e51c18cc6194220dc00d083546fe48d88a49117246c44551bd87aa106a44ec4df0f67227437887b311d5467e34b882b119f23fc4674ded8cb20aec0e147e191ae1f82046c1c50f461e7c3ce863b0c660f341dd8ded034a1d1c3a4831b233e1afc360823904a6023424f85b307b2003c00891baa323464422451bba36e08623d4c7a9000546e611f8218906b463c3f947b78f6e20d28dbc8330f63000c3d987b0a33f00dc3cf879d0e920c6c3a38575038a1e8c1e683bb0d7e1b04241823904a6127c2528e111c2f11248c382189bdb07143d187a10f3e1e7431d86330e8e1d248cf86bf0e221c4c2ba831b0b66146c15f84971bda468c3338e169bdb199c6f647f182be04ac03d87f10f9724043e551b5803e003a8d9c901112d21f6477887ca363005c0da482f802e1eae41781b10f56205a40ec7b7103946be409882aa35b218444a517b800645ec0da40cb8196003a8d5c2852353468426f51a7917622728d2c8d71135468e27082872343227445d8840a33f1e843ce83c907761c44389854105d9467600f80d4a33720e4409c8ff1025466614e8284a32f1e843cf850d0dfd465646b883ea327111c8c8c00310fa463e47787a8a31b005c0d8518b8f421e7c1578700a313460c1f351879066220645d8880a30b118c223518390f2218647f8860a3031e843ce853d0e2145fe0d9917d800645ee40988ff0f4921b6480886ca2f323bc417481f9202207a8bbc1a304a545d625d82670da1) (ReplayFast.packedGroup 6 0x15743cf8cf306b617440c98793029e1ff43dc92ae99d300840074509813a035c3d1879d0c660f3c1dd8189188a1424677811f1a6114263cf879d0f4633cc1ad85d103261e4c322863b1c0e33a45c1884b029e36d4401929d0f7e24543af850925d933a6703879d0f460eec319809d01ae0f3c0c48c450f3e33cc3d08cf10c76037467492b12586339427187490b694b0e181855d06b617440c987930dca053c97c87fca56302743ce87a3077618cc06b83cf0312311406d80dd0f4233c42ae8e070aea1e7c679835b0ba2064c18d81bb19ca1b946da814f0e060ac43ff8da30f76468c953c8a309f5381e3ce87a3077618cc04e80d7079e062462283c3023a334c7038ce525621cc41a14e078f3a1e8c1dd8633013a035c1e78189188a047466981bb1706057c42580c11c0e019c227929d1b11381e3ce87a315b22b6c00741bb8f3a1e8c1dd8633013a035c1e78189188a2b643cf8cf315b61e8467887930c8218ec2ae830301ba036c67481bb09c616d43988651254e1b8c3738519195219941448e06a54f0d6c2e8875b254e1c7a958c79f0f3a1e8c679835b0ba2064c3d08cf10f261b943ad89150f7e200c96e523987860f341168d998f461e7c6458c978d66325c6ad450986b617443c9863b0c661b8c3308509247134ae33283f899c311f464b8c8a8e471b9c17e82a4813b02743dc879d0f461ff43cf8cf301ef0d6c2e8809f8326054a04ec79d0f46064c3d08cf10fce02745c1855d0606042204ec79d0f46027465488f30f4233c41e683c907860eec04f92111096030c6cc8ce50aaa33841808c4f00b24b0a04fc79d0f421e8c32283cf079a027c59b80b900a60154343409f8f3a1e843d18cf101ee33a42a788bf10121e7c67985d103261e4c391839b05ee06ec079810f188a17dc3158175013e3402391c8f30f3a1e8c3d08cf101ee33a42a7872299c31e743d087a319e21c8e3c9884b0e4503de3ce87a3013a32a447987a119e21e4c07b81bb05ee212c06192b119c9027640487e70f3e1e743d18cf303261e846788645079e0f3437392ff17064c0430a854f0aaa33a46728ce101ea03dc62281bb06fa05d403680b5013a2cda670c7a30f3a2b6456d8d9901824a7442ac51719c102763ce87a30f4233c4980855919ae153c67486150fce4bfc5c182fd10aa20243cf8cf306b6064c3c98d2b01ea03dc62281bb06fa0ec40ba8265013a313c02c8d00a6031e743d187a119e20bf43cf8cf30dce23cc3c9872299c3338400752ff85fa064c2ae8108a5fb1e843ce82e10e2520963f588e110494b4e0ca92d28a131e843cf85090dfd215e1d8810b10ae1fa647b87e8a5f7215c1d852f98f7223cc39152f78cae19fa97ac7a324e14bce0ca810d01524bc63f488f70fa94bbe67280c91951465e322863b253a465c32d866108ed49be32c867e90971e7c3ce87a319e61e8467886e50dce33940618ca8859b23f416687c11095212648d8848a47316d4398875a9ad7064c08f85f102a348e40a84ce18f461e74322863b079e0f341e18479089e019c034844d19de02d40ad926f19c22cdc5f48c4500e2047c6b552ed8d161202975c3030e3e0434974c8fb25cf231c3f652e584ba1b4a971c067001d4b863d1879d049e1b0296fc0f723d94b761ad8152a5571b9c95552db8f421e7c32d86fe8d131e8c3d08688a5b318ac05287bd11854b5e40388bca57318ec1e783c32572033a96ac62b0faf1fa447b88c08f7b1ef43eb48b98f8222e2403c91b100d49ae010926aa5a704346378152a34313748d08282a5334a6415152d18cce3862967c10f01fd4b3610392c4880b10141f4520f87a6483a965c6410c8a10fc961529d8caa4a349654c978f461e7c3ce8c97253a33ca965c65519161e843cf87010576356c1e683c3046e325c94d4cdd8f421e7c66e52c98b0e4a42963c58b25214b160d0866303814afe3d0879f017a02ec38152bb8a8e1c4295ac701254b032437f529d8d22326294dc79f0f3a1e8c67983cd078608dc64c86911ab5325e3d1879d0d1a1a4c64b52198f461e843228641087e19fa907c5172569381e1e483c324313376158870099b710e41fb4cb9a53a06ca653c7a30f4207f434047db8f821f6a645c3cd194e1e745bd879f19be1e8c66d83c3046e322a65bc193241d32be2ae810c994f329c32c92a0994f1e746578ca716f61e7c66f87a319b606dc645c8a1191532ce32c87a30f4207cc3404caf8cb22dec3d0879d19ba1e7c66f82930dce32bc3808e36995f0f0c5bd83cd0f3a1e8c66d879f19be1a3c1198c8a99470f9c94e81b098df1ff448787e696f7194c9464b318f7a237a539c3cd078608ba450c68f1ab521ce47c884591c221ca344c6530cfd06ee3d187a10f3e1e743c98cbb196e32e44508caf097615644228b7b032a0c0c0dd8c6f04c61a3c36988dd0f761fa4539810c83771e743d08cb911424a6c3cf8cbb079a0f0c59886e7194608bc3d187a1037606dc3444cb18f8220a2598c79d0f4232e44228b7b060632cc3d18cb7114232bc2ac84bb25361e7c65d87930c8a18ec71b87230d1a23e465887bd10e629cc95f842494e71e744228b7b114232bc01c8041254a2cc2422ca730f3a1e8465c88a1195e156494d879f19761e4c1e683c32576381c0618ca306aa0bf439188f3046e1ee40d388449c0f29cc3ce87a11972)) (q (ReplayFast.packedGroup 6 0x21d446388e311f61e7c3ce87a119ea02743c98721074e1b42412c79f0f3a336463785090f422b8c3d183cf0c8a190431d83cd079200e405b8b3900822e1c08c84190cfe14fc32b851919ce35146b084f31aa51f2666a8825020a237c4148c6f0a121e843d1841d19661964213868103c62fa46c48d731afa00a400a80490f92214443583e909e632bc6c24be98f4619643d08c6f0d02109c20e8825020a20a40d3802503c614243cf879d0f4233d41e483bb1a8a358400a80490f92214443583e707d211743748d99242e32aa412c79f0f3a2e1c3ce879f0c8a0f341e78825016e2ce40cb88df01ae1e8467a855d060604243f688c711c6027425f826919dd237e414879d0f3e19141e683cf104a02dc59c819718de0ff4320863307920eec08c818d170e311c020803f19b2314446f841319c62fa40388d6701b6498465d48df8f3e1e743d08cf50aba0c0c67580dd0bee04243f288a5923622942944829904a31bc3cf879d0f4233d41e786410792237c08c8b870aba0c0c41448df91be109c66a48df91be32be29f928091bf342c2848d1d0f3e1e74320863b1a3214642798ce6905302743ce879f0c8a0f341e78825016e2ce425f826925e520960d3879f0f3a1e8467a803919aa3374414805700aa31445c3830119e606542ae8825021920a63ce879f1672065c66a8ce119ba00e40d387a119ea02743c986d111be2394470885f0fd620a46798c5100b22e1c1818cae99e70c040f74cd58f461e849374c6f99aa1e8c3d086570cfe1e8c3ce879f0c8a0f341e78c6f016e2ce46798cd50cae1e846808681013a12fc1348cf50f26190497a86d103b2237c65d88e105ee48e447c925519ce15543904d0199aa0f3463786570f461e841e4820d0d0133ce1e683bb196633c612992f499ab191463787a30f42190421f926f195319143cf879d0c76486432984812536337a43bc85f10ed31be6378cdd19c21e743cf8cd51672065c01c8ca9118e1f640544cef8f261b42654cc6f19c2337404e8793195133962e592d299c31e7c3ce809d079e19141e684bf016a2ce266ec09d0f3e1e74133826918a2015c59c4c6f98de1e743cf8cdd021e2e1a66ec10519b931be6378cdd8032017466ac645079a0f3c05a4c6f8f3e1e7431983bb079e06346238191013a336425d80390f461e843c9868703fa081c0298b3904d231bc05387d9118e238c66a868b255933566b7879f0f3a29cc64c82231b0d31be3cf879d079a0eec037825319412fa63ce87a30d89212e4718847918e1f62391c269097e0292284c6550a124a74423872300321e7c3ce8ae30a2e10e41fc47238e461e7c3d08c6f259514265f4929d19ba191431d85090a2e11e4425872319c1212e3cf879d079e18ec31983c30776019c2278069067a062c0ad8cd50e96212c5f545098f421e7c1e683c30a121c0a05fc0bf001d33863cf879d15c22b8c007802100324b2a66bc6550ca1334e3cf879d15c22b8c0074cd1918e32a647186d0992f174496e8be70ebd1c8e3d0879f0e464a74423866118df145c37f4c4f87aa007421483f6908f191431d884709011c8e39183d5079a0f0c1168c45834246d25f3c9151007231c40143f187e212025ecc6610ca1215642a8be717b2048c5d2485590aa30bc08f8cd097d30f341e186630cb608da5c1c3d50ca12cde0d282b1051d1eee3dd832f065237ea3e0c7c11021212e3ce88550f7736f41958da28e471eec0338722908f1e8c3cf8ada8f771eec425806b108e366256dc65b0d5d2156090811d1885212e3dd87a30f3e0f341e1806b0466196c3568847889a4a1a3dfc32f042d1eee03487238c8a18ec94e847d08f2145c96d4509857608b20ddc42900b902760dd8d610a121e743d1809d17d22b643cf8adb0f421c8c3dd88550e051eee3ce87a3013a2fa431d8723257e142456c8adb0c8a032495c92db08f91c8e3d0879f018a031c38145099c0e06ee3ce87a3013a2fa43cf8cf30f4233c437286e725dd02763cf879d0f4633cc3d08cf10c8a0f3c1e683c907860eec04e80d70e4602e49088b37170606ec6458d01007e313c94e8d610dce32a49098c9683771e743d087a319e20f341dd83c30792027406b872324222e0c181855d0c8a0f3c05c8b370a121e7c679835b0ba21eec3728ce50376493466b80410f711eee32285090c7611f4345879d0f421e8c67883cd07760f0c1e4809d01ae1c8c9088b83060615743cf8cf30f264aa2391c79d0f4600e49578ce50e462e0c3cf8cf30ba20d6c0dd87a119e2157463747b983261ee2391c1bb0a121e7c3ce87a319e60d6c2e881930f4233c43c986450c760f341e1884b018632a40a787ff10061eec3df8847122a1c8c3af81a70d1608dc67041bb8a12027406b87a30f3a18ec31983cf0776046c0c48c45023a047c6698cef0b6606ec5c1884b232e3582957c509013a035c3cf879d0f4633cc1ad85d10f4233c43c9863b0c660f3c1dd86e50aaa4abc08d8189188a047c67785b70b661cc426b875b12224a9e3dd92a6a55f1e743d087a319e215543cf8cf30dca14241ad85d10326191431d814f0ffe1eec45184fd07b611e4703d29d1ac136d62aa8c6f83260c0c3dcc10d18de053a284c79d0f461ee4284806915b22b6c3fec019001d1ee63d1879d0a12046c3d08cf1079a0eec1e183c9013a035c9088b830606) (q (ReplayFast.packedGroup 6 0x64c0a54901832649d247fc37924c90fe61e983f882b706540ad48f78326325a477c353196d23a63cc92ea91cf17146b548e1860e496a46bc55719c923462e58db4919b1e5c95148cb8326473a43bc55710ed1f5e0ca87d69053171c41448c78f2e2b8a45dc799255522de3cd92e490bf0c1c91d47218f321c8238ec7990e39053e0c9814e829b064c0a647818f2a1e023bec7950ef9028e0cb80a28e3f1e6438f40a9832e02a2052c19701491b363cd86cc8d971e6c365410d832a0432084c1950211041e0ca810682170654085475b8f2e1d6a3afc7970ebd1d663cb87588ebb1e5c3ae46cf8f361b3a402c85f100921d646388b690a3231c43a480f918e203a3dac8510f69210e42888428ff321443fc47e390a21f8a3fbc8bb0fed22464708890910f2384443483791c220da45fc8f7117d22a647b88a8914723dc451487191ee21c2459c90f1165221648788848cd3246c33448b1923622c2464c8d711d11fd646b87f4918723bc46847c792021f1a2afc8ff0abd230647f88e68cd3232c33448bf919a19a2315c8c90c5522f6461862a915f2304315485b917e18aa42cc8bd0c55157e457855e8763216c1d847a590b20ec2001c7a500051ed63da80028f4f1e9c001416f832205ba0b8c19102e105ce0c8817282db06440b640a7832e029a0bac19102e91b4e25d86d297d3182c5f44c478c02311a37ec79f0df931463cf8c509933067c64c4b87833e2e1a695c0231a551f260d087c88b930d542e44d87803e37b2391c1970e4520462e288109b0b1e6c9564c4b87a6312a6bec3d324d535ce1e9924a826b066c09a4d6f833249da6b3c4c9249935861e9921c9a8b0c3490540b9833e02e2059c19f016502de0cf80b687ef0f4c1fb40b5833e02d222bc3d708ad06360cc818c831306640c443f587a60fd21fdc3d307f5139e1ec84e689cb0f642724d318f3645d220cc3d50831105e1ea841689d30f6427444eb87b213aa229c3d708a5116e1eb845a83bb068c0ee445587ae115222cc3d708b11de63cf87788523069414841df8346077a0edc1a303b506fe0d081be838306840e041bd834206f20e1c1a103850a360d2828c85170694145428f834a0a3a0c3c199030d062e0cc818a8eef1e7c3bb47758f3e1dd23b9c79f0ee51dc63cf877098df067c63748df87a6237a692c36b2461208e47b88229a3b0a1c41f821690bb1d443a64853876218ac91e885c909b0ec4198884d10a5346642983b09a030ec442f885c99eb0a1c10c883fa3f620fa679c177012533be25291bc99db05dc94748a180ca2282675cca72431339e15f828699c71c4c17592ba8f5b1eb40014ce18cce387266fc5750636468a3e8c8bb0fa133763d187a10c8a19041e683c9041a10fc34348ab912223844554cdb8f3e1e742d48746920b235c4824cd9801e030407e4cd587860eec0468342813b1e8c3cf809d19da1cd466543f18c8a18ec1f84cd38b1a112265dc73f238a1382657c7350e66385a450c1770131046639c873702311fb6220863b07861fb431983bb068616dc65d8caf11423346698858d1ac922863d1879f114132ee220863b0c6616dc3cf8d311aca16346494caf9a620cbc6b248a1999622846674c9398f21cd46494cab80e201cc6084ca982be00b43e6c07b0006463c3e6487783260bfc08647ef821a108c43b87ee99431be432846d38f36099c3694c9984ea02d216dc1a505b60a441c580fa98df134c13e80b698a30dbc3bb4c47898249225f5c4c90baa1922368c79b0da12fa60ce80f503192e1e26880b48dfb1bf42ee8774967309d411942a787a20a9c1164ae386b61d72539c8070fc9237e00e865719b522e6316863108f920d62b1860709861922414c3dd096a11a2412c62b25ae05d2408c193069e04840a747d982e2163c45c88108faf154406e81088f93007c92c4153832e173c0a9479383260d5c0a945c98f2e1724375875e824b000c41a8124879f0f6428684e882b70c0c2ae862b0fae042208cc3cf003218ec322815b0f2611e408c806719a51e4e1e683c316f608cc6cc43cf879a0f0c1e78d9904662dec1e7c64502b6046431d847909020f3c24c9286879f19140ad87a10f46190421f8ca90cbe19fa0adc79d0f3e18ec08c802119a601941e183cf02b62fac32283cd0f421e8c03387c901722ce404e819300da1e4c3f6868b255a238c46387d90e451fb6322863b079a0f0c119847d1b311f2632b84390cfd0fe61fa83f90cba11f2284c7a30f42109c97b41199a4a31bc3ce87a1079e19041e4882508661fb408c850901ea03cc38b450998de209421983cf0f3a1e7c32283cd016e2ce41dd8c4700de3284129879f0f3a311c4128c6f0c8a0f341e78433016e2ce40388ce3082633ac2fb87a119ea153c3e48427079219043f68119020601bc650809d097e065c2848ae115c61e4c31d83c305be076415e8c51254232ac3298829018202f428c800f17d613ac1a9845124e611dc2e78cde90531f243ce879f0a121e8467a8ce70dd2374c0d48a7319311fb63cf879d0f4233d45c3855d060631bc4128433013a19141e683cf016e2ce425f8269032e1e4c41480d70fda0422414c79d0f3e19141e683cf18de209421980b7167218cc1dd818d188e01c4671841325011fb666887ec904b20943d08c6f0f3e1e7404e8cd9097633d42ac83fd0846) (ReplayFast.packedGroup 6 0x4fea69bcd5b044634daa07c02107ed2dee00d8b7aa81b064c1ab8150a81705c43e0862aa813146c2705407802e0faa946c79f0f3a1d1c3a48dc78aea353618d8e1696f707c40df468996f610743444b7b8f461e7c1e683c316f6197428486af045a32cc6a686671a75342e3338e1096f71e8c3d0879f0c8a190432986810cfe078c5bd8ceb087e081c94686af08ba086c6828ca31b86199c6e44d0599d637f43338dd696f72dec22e87a10f46194c34092f527f60764659867f08661e7c6828dc71a16004ca0392389a0b1e843d186530d024fec659867f0866078c3cf8d05280f086c3574d05a5ea08e46518d05002a08541f3882b90c220aa651c0171945501600b9238a80746b426e54019c22199c6ef5189802e46229ffc84323314ff632d8650a6434c8422253e7910211246e78e251c02388400b93e6a7f74bd43d1879d079a0eec12984a50d7d4fe643083e8a7ef1e8c3ce83cd0776094c24f86bea7eb068c32853f382be01ea9f8c3d70b56050427480c7001d4fbe3d1879d092e1afa9f6c31b0e914fae209867ea7cf469c43493e6a7d313cc26d53e789e60fa49bc84daa7cb068432f8650905f20bc10b4119a31a206c08c8816a7c7220422353e1921a216a9efcd8527bb212c39153db95c620ca9ecc58709c1046644091790892046410b53d7889616c28d4d1a905054f565988920a7a745e410c43a7832e22f445787bd0fd2029c1d3810ca7a349741b380d2a79f177c1b0925ca79b174c2db53cba78e023c0448456a7930dac11953c7872a062a9e2c5690ac210529e1c5ad09d14c169828098a78309bc05c53bfa34e1382950c23925414ef60df81c104360a4c9ab53bb921a491a9dcc2bf266d4ede23183eb26b7111c276935aa76b0afc0ef53b3a36e085a9d8c1f303bd21d611c82bf19e9213e156828e86630cc42c78875109d4ebe2d684eaa75b0d7419e53ab805a4daa9d4c3d924f94e9e3d687f5024d4e961b2826b07a14e8e3a787490bae4d726a9cd531aa20f42900c24d24014e8627986f0a683118c7a843e587ca219443e844509064d048de539f800621849b7539d838206fc149821b050620fc10a539b83e64ddc0e081bf06ca495a9ccc20703814e5e7e2841f1cc14e5647a871ea387470c2c75393843606fa9c8d2290f014e3e43e8446a71b0abc146538b8a3646f29c4c6c304fa02529c3c3d318894e1615d87c8a70720cc42091ce87cb0f9420e84192683146c9a053818b12137c9bfc899113e45e442191cea6fb005499d537b89ba4de620e851b08314dde0f981dca6434c844414ce799ce07829bac32919e94dce00a8e94a63310e498c536d8a7e49fc20c84c326d94dc600a80270f514dbe23183eaa6db1064275842f26994dae3d4933b10fa48ea9b4c28726cf46543d6536589d2139c295934ca6c745f40d853618e9e1d1c1b18778a6bf0ca4143535d86d21de2343c6bb0d0d4d6e2ba84e8a6b312442158416a6af085c41f8284885310a420c53558be21f629a9c657084e0fda9a8d2f907d54d3e419886911020f9c91dd23b08894d362ca859f0c914d2e28384e8a69343a411f8fd6a68f0ad4382534583f607729a1c86107cd4d0626e8899112a21f4430844524760f9299fd1e309c14cf600a8e44a6774be41f3533983f60b540ef533785260a0a99ac44923c2137a999c247266307dc0ee532f802e3d7a062c0c5028949ce2c492728fa31f44419532d8026392a995c0131c994ca644d84dca64f13b426f5325a37a1064241841d2647462422253218f6e085298fc427082d4c7601083f4a54707a4951531b8f5a13b48d284dca63300746b053178026496a98ac7dd01e14c4e40783b0a6230694328530f834a47ca986c89111794c2e2138418a613118c7a15307844649aa982c093049202e295dd2bb051d47ce1e991f2a607043c00c8060a603005c0098ea8a5ff0a7414152f990c2000a97bc23f0429217618d885ca5df07c40de52eda5824b0a975c0ed25cb1f843d652dd804a1ec296dc7b110820a0a96bc7b511061112965cb310da14b0619a92c0a5871d3c3a6878d0eca0f426f6c6651bd94b0619c83d0a57f15cc06952bb8f6e4ae618d8216a56323cc486875aa55f118c96052ad89da0a4c38252ab9ce6005480652a9856237ea951c01303614a8615f81e0a53b325c94dc44924ef146c24191bca4eb162420b84190906146c939c44923c2325a937c4631ba716246e9526b8f52000c8bc881324cb085c0da831b196d47ee8fd81b0a4c3105c44c848310fa112292dc0270f61496612781dca4ab105c20e83e6a49b129420b523983c2077c11c81e32471492e8cd81b5057e205c0f09179249308e410a523d8b12325c1948899234645e415f82190472078291dc41d0906105a91cc7ab042948763b1874ca4330a748cdc283233606d290bc3291a39484643288c30d35482e10a91fb83c608e40ee4bd987a62f628e7c32923830a1410b82930436070a8dac3d51b69465e27984dca31f231449146958ea21b2434a5175848620dc3d24e07890611126fdc33b051d37b601181c29ba7478c64b4dbd89ba46b41f54db5834247026c4c589065211241438843110535ae3638ce58aea120c2244cb785260a3a64bc58909c12b8e440844892371b3c59888bc8fdf156c3f747d983221f62153c365054d243e0c992728297)))) (q (q (ReplayFast.packedGroup 6 0x19343404d0b8b5213a2682c6d519e233ce1cb86be99e31b543614ceb8baa176c2744ce78daa1ac2671c1fb19c30b5c0ef408d811a4e9266ec08d26d9335604692ec99a302349614cbf811a4d9265cc08d269932ce04692c097d702345f54835811a20d2153c08d054d32a604692528c93023492f43d1811a19221a3c08d07a10d161a283b3068d327e40e918c8f47088c654479d9912310205fc11f17ad023604683d7017e1e8c3ce86c10ca2068c9fb4c9d993a327c3998c9a995f0fac43488ea9927469c4754c7f90860a12602c01719720fa25fdc1f103bd2f762fe83850efd2e2e1c287808fdb13cc6de47a197ba30cc08e8cbe8f3f16b40a0408d99ba0232344cb8b180a04845fd464589c616ca320c747027a1d2231dc803029d18ce0a785098e460f263de8800878708e467343bb8606157439081198da22cc447c409d8892120ca0491bc811b190408c808d0776142431d8633078633542db83c90472199c04e43cd865e086204ec6890f3e386470e8dab065e16346678219013a20cc34693e287931e8c3ce83c909061b121e4c3bb0d120f341e492d0879b0eec0468ce0879314241dd808d0c8204641e1863b0c6616dc66a879f0cce36ac197858d199e0274347868d23e9046604683bb0a1219140e280bf0d121e8c3d083cd07921a0433f866703c6083470c8dc91c3a10e411181191a0919163d1879d09061afa046c3bb0a121e8c3ce8641011a4a1c36082390906071405f86890f461e841e683c90d0219fc333820d1c32372421c82231bfa118c99046418c8a18cc2549286811b0eec04683c380ca02fc3d187a10c8a1904340867f040e4e1c21f43bb8a121e8c3ce8caf09060eec360823925190eee6b28ce3017e19143198caf09521a241e683c30e621fb40d18cb319d608bc1e983bb00ca33a21ddc6890c8a18ec23e87310a121e7c31983c307760d0c2db8d9919a2324a3f6c0bf0f461e8433f86810c8a18cc65784a90a121a2432083cd078631fc0d08207087e0f4c011800f046601943f64ce39a761a246598d36995f32bc69d4c7f8d12379405f87a30f4219fc20e868103c60f341e48dc3041a088c21c8c7f1bad32be05f87a30f421a043ce86c503b21c4a654c0132471329e16482828a1302fc2848caf1c22329c68a802b1966373c00987a30f421a040f186891c46088c9b14509817e1e8c3d0879d0a1232a43624cdd817e4fea284c6891c4632bc05f87a30f421a04659850903b2373c7008223280932be05f87a30f421e741e683c90776377c657823928024a048c085450d0219fc28484331c42364c0f1820d083a380468a8033002a1c4c15f82ed03ae462c4108e2510d230ba66dc06519e532be6578ddf0f461e7436284a51a1532be1e683bb19e132a69f587109913333c08e8be4817f322405f879d0f3e32a43a48e2d195e1e8c35f84a50f421c4c15f86c104720f341dd825325fa37cc66cc32b19e932be05f8c890f461e7435f86450c6633642544ca999121e8c3ce86bf017e336c34480bf1912388c657879d0f3e1d1c2ba831b0f461b0411c86bf0906191431983cd07860eec03684a904a6086441986571c02195432c93e71b9e16b400b8223067a36b4654923905be364a657c0bf19121e8c3ce86bf195e336e6c184a519b34b84a004caf80da1e8c3ce86c1079a0f0c1dd833f25fa094a651c53f09d5322e15f871299131e8c3ce86c104721afc241928d1912195c6514c898cb2359405f86890c8a18ec23e8c8b0f461e7436082390d7e120c65780bf0d12191431d847d07860f3411b879f1a6e3222651c3cd07920f0c1dd925108c61a246ad4c7f88c6328a63ec813036531de2c484de98eb0c0438f4c73802e0f9a62ac8f5115d30be27983e896db465414147f1a30e111a05fd3ef017d1eee22e857508a502fe3d1879d0d8202fc9fb87a10f3a19043198ce288a3230c34c43f3805a1fc205fcb6d185e4a1c24180bf19b61e843ce92f504724fdc389845125fa0afc3dd83f2985f01a42d5845896db191431d8689250e112c27483ef09011f663e8807a8f771eec67a8d8e8f77086441687cb005a01ec0af8cf51b4511463d1879d0f764bf4a0a43f38f421e7438982bf250e127c97a823927ee4bf467a8d7887e3309460c80df16b1032e3998c2e817f4a1c06b8cdb09ae193432586890f461e7c31d863307860eec06580bf067e0fc4007806900ce113422887bb24e2062c92b925d1b320fcc34486591a6d0fce6398c7f175a31e45fd85cd0bde1ccc08f83850fb10fc606580bf0d1200141f984e307e211621f9c3c30776336c19f86890f461e843cf83cd079213a42d5844b0f76195432c82bd045e0fcc63a8c5b18f631f46398c7f0dd21a3471b43f38d1234da065c64d0c9613ac2738451001e0fcc326864b09d611443d0800f089616ac2738cdb0d121e8c32286410c660f341e183bb0196336400f80190182062c9e58237017203fc24c8cdd087e0b7c1a18d370f76316c63b8b6d18f631f45928c7118aa0bf42a6825d0976010497940bf8c9a192c9f892932822030ca0980bea82b4fdc36053f199b619341e183bb051e0a341a180f900d24fc2a09c45109d14a4e66d86890c8a18ec1e183bb28260b7c94983430b5601a42408458a8271e8c9fb9270a823193432583c30042142c00784e9026a033a9fdc3d527ea) (q (ReplayFast.packedGroup 6 0x54c27e803b007a4cea5d4c04102192e760cc879b0f3230f433c8c3e93af0e9c0cc811d2456067c58e8041186216164ea89d71ac915fe01f8265284204321d3c19b074e2f940cd863d07821de44d389a519ad0e9e0cc819b173a0ddc9158351074e2f8c181855d0f2e066c0cf8b07014206640c7872111e223f49138d0104b609a45dd8be10d721df442a43a78ea248ac1d3874b014238e40cd819f160e06642bf8be10d1a1a3c3d08bb10b0a347c020803f17b619f45d445858c8e18f4959819f07820f2c0ce8063040e08da2bfc19b033e2c1c0ce86790cee2ea41f8c063007e347a1d3c19903362e7491580a1033a1c2c3848bc50203040406d87851b3502861d38c9d0e161c24050832f03320674080863d07821cc43bb8c27199e331c65680e51b2a1d4c3928d9681431cc431e83c10eee06640c7819d0afe162c2c2946d28de02fc3cb80a1023e51c41f88c250aa22f3e45787559152149a050c79703320674080819f031e066c5c88afb17862f3c06d82f506fa15442938d95115a46fc3aa92971a322164050810aa8db06640cd9476993b0e9c31e83c10e621ddc0cc819b193a51b4a3bc12302421cdc5d1546d833e066ca39946d28e2047c57d84bf09662f4c35b8bcaa8db51b4a375475833e066458a8269185151ce0cc819b1856047c5ea40bf8332066c05f5471833e066458a84bf096630a435b8c20a8df06640cd819d1686047c5ac546d8b0a15fc0c78c54993b1cc41d3863d07821ddc1978c9ca8d72f8c08e8c3e988304742e88c40a45706640cd819d16c604745a64c558f320c0c2ae8c550e4132760cf8199031e066c0ce8c271666333c5e88b7d199a1e5c2e883030aba1c8447c88fb16624fdc66586b7198217ec25988c4874f18f41e087310eee067c0cc819b033a21543ca94150516309c5998ccf17a22df42fe85d1245609a4132825b1996313464e86790cf61aec6668cbd1982157402084bd00e20e9a915c19b17a218f41e087310eee333c2e8835b0332309c2fe83850f2a063c9158199184e17f40ce8b7d033e2ccc3ca818f05fe0c0c6268ccd0cf2332c25f867d0da232f4471855b118951a605394678f7a1e92a0ac19903361ce439a879c851706640cd8733017f02fc61641f785c20a3417087850e260c440ef82e10f0a1c4ca0a833705164a4c0d186730cf207dc32886bf068e493c1eb83d50c8e12a2a0ac2e105210a2e199941506d20a2a90ec5d52439519620b91bd083a146c9f05463886649d2a30c193032e064457a80551725517e2ff854688d3005c234545d8bb24972a2dc0f90c160622a2cc54d0be618aaa2bc223042d51561759292a8a7106426191bca8a346bc0da544f8002057c074544d86da512e135822c8fb31f6410c521fa822162c90f544988b2130422d54478ec21d32a22c01d07e9510e332850b189551064418448a87f20f444c828509be0a4c27680d4a87b08c45065283800a4a0a8c5c3870386462c9624dfd898233ac2758dfd09d113fe27f8d60a87714f48de4d2b87a634aa8e2c4df238a1cf2a1cc199033a151407e53e989e646b49f454378332067417580faa86b191c31e91f30ca2194c2405433833e06640495431893e025aa17c19f03321264049542d883a0172a15c6671a7150a63928700a84f199c7074de19bc2199c70a5425829e05c440387faa847078c34254218fd24beaa0fc5fd070a05caa0ec35b0eb5506e1ba83b0a83306cc98b881aa82f0244691541586661d22977c4c725dd504e186830503bd19162e985ff0c8950462c584e0a81310cc20b423580b601842688c98846308c41df8234a80b00c424292d6a4370f141de83050382486c0de540180c2016c2b184d107a14fee006827904da02529fbc269097e1b429f8c305061a27a2978c3030aba042c97880a6a7df0f541eb84c30951118622f8461115d4fae181871ea7cf18440c651e9a7d60a448f4838b031614ec9f353eb8722461c0c593e78c0a13aa9f1c58b09bd08ae2b48561083108a61158229068d4f8626e91ada35a0fa237ec3690df94f2e033849908ad4e968de870f0d894e1e24f845685cb0b940f0536d8a4613729b2c4d1016d2dee0f8801b0cb24ddc0e08b7b26c7077c1c7830501194d3618481dea5fb0e64308818aa5eb175c3bb4bfba50e0c145fd52ef84de021c05a52ed89e63872970c417237a49462ff9250a5a3161c99a52c3a7c21d6a960c1c3061a06fa101c01b04060702949c24f03c14a362ed83d088ff06fc1b281c088f711fc31c847aa50f006c97752818b0e47da938c6010c0e13aa92fc5a909d5494e0fe81dca4a3158c5f551f78892478427051f58baa11e28c5c3071c6d461e1c880f90c1606328c0c60f0c221b1a71bc27306be0d1a716c1f30d09389620984a89c47067c0ce801b03e2016a710c01f033606748fb4e1d87d638668d684de9c230cfc09f4b7f8042033a5b0c19b033a033a579c19f033206745bf8af300e22d82700c60b030d37f62b08df38c0e0f426f2c7850e21377e2d484589baf118c2224dcf8d7e021c36042638d1e098a6e4c54109cd370e2e88dad921a47343ae832f029d36ae2e886931b47053c6cccbe70eb9098e13186ce9b27025c04a860b01f20e446c7c0650311360e13e80b89af3158c2b880fe9acb19d43284d5b99ae1de269dc545237934de3058d6e9a2b) (ReplayFast.packedGroup 6 0x4320f7c1010332066c0cf8af5033a2cec33b867b17422e24181803f021904060cc819d03362cec2ad855d172619dc5d0403d807606640b481230242066c4c2898310ee2e8c1a88797033e2bd40ce8b3b0142063c30b84b3097a2e5c5c986b70d7619dc42a8b8d17420de412d8303272100ee0b480a1033e06640c7819b078218f4a37803b13862e4458a89c1074e00f4a3983030202185c25f84b31852308435b86bb1ab6215460480bf0706096c1ad9390820305a4a37803d28e6157418183a70332066c01d8b910b8a067c58a818f03de21542f7862b252e04045d483f1183a00fc33d8bf083df0e9c0b4946f007a51cc2ae8199033600ec5c885c5031e08dc31587db033e2c540f78c210b0a1ae4604825b00e602922c2c19900760e9c0b4946f007a51cc2ae819b172217140c78237118a238c61494750da10fc694b810c846f00ec0cc81690bda30840f7c6b7020300ec0cc8c2902d251bc01e94730aba0c0c0cd8b910b8a27040cf8b151386028443b93f7017e236c1ad890d13ae231c37286e70d1a1a3c6118c13183e07bc344403d874e066401d8169033608dc01e81010bd617bc612870910a90e9e0cc803b1382270c1e0863d0f2e356c616403d833200ec0b4946f0ab6307433b9475033230a411b819f162a19f45f8803f0152211c01e42378332067c58a8165897e12f46148677183904060b48199033600ec5c885c5033e2c54a37818f118a216c3158915104e473491a9297020230a433c867717e2307417f8ba8820305a40cc819b00762e442e2819f162a51bc05083c10c8e18f4364826902021b8c3bc80bf118e1a343478c1f0d12059461181ef18260bec5d492bd183907be1e086470c7a0f2c11b84810cb206dc1f6868282cb06640cf8b1507820f2c3758c13046e069c0db8bf1007e0bfc0f741018332067c58a819b17220f0431e941d185a1de437986f51846304c17d835317522ec201dc19f033605a408f8afb02ca2f4c25f82690332040442a803b0be202841cdc781259624820b2c1990336040442a87950076067c0b4811f15f6264c4c885f128de02840ce88770f0202fc3a5891f124624942e18e3911ea0594a3986790cee0fc45d34165833e066c57d818f0606157438f88c50eae12cc6808bcb04b61aec5db4101833e066c0b4811f15f602840cc810117a61ae435b8bb7012e01bc3c28d8a8203066c0b4811f28de02840cc819d02ca51cc385870902022f0a0b2c19f0336047c57d84bf04d21e6c2f8946f031e15740b2819b132626441e0863d0b8616fc5eb8bcd03b332843bc4165918a00f647186d08077067c0cd8169023e2beca3780a103320e741c2816502c20e041be8855176e2f0c35c870b17a651cc25f92f1007600fc01e87b1174e20840ec81d70f0a379a0b4c19903360e6c613816919960e9c1c2838110aa1ae464d43a783360e6c5e88199184e2a0c5408169199621dc644835b0ba206745be83a7199a15741818585033e2ccc050818f17ca21542fe8781124624944628d010966096c66086bb19352f960cf8b330332309c0c786b90d6e326c660825b0bf612cc4294be38bfa2e2a4ebd2b10e3d21de1e0863d1ab505a60ce839b16fa0e9c666858503362f440cf8b330332309c0c783c10c7a05a4644877915022a0c66b416984d21574181835b10ee05a40b183b125ce042243bc35b0ba212fc134855d0606214c0b0815a874f16141cd819d16fa066c5e8819f1666066461380a1031e0f0431e89d7074e0bfc17a82fb189a32b465286790e16332c42a84bf0bfa21dc3bc867d191232f42e8855b17b921de0ce8b7d03362f440cc8c27031e1b8c37b86f5198a32242e58557258516161cd8a8115060664613819b078218f43cb8d5b19110e9e1cd8be513ae0e9c0ce8b7d03362f440cf8b330332309c050818f078218f41e583b1248e4bec9738bdb121a208c65e8be3189a00fc43b8cc50b0a1de464486770ba2231c0f78ccb034e1a3c11b8c7897c70e6c5f289d7074e2f8a5f2c199184e066c1c2837d10aa1c2c65649d783360e6c5e88199184e0f0431e835306b632944eb8c8897c706745be819f1666063c1d88bdb0cfa32f25edd2e70ab62ea22c2c6e30de632242e8875a874f067c599826504d2313433c8cca873702840cf8199031e066c91583a7023a0d3c58e839b0c2a18942a8855b0aba30ec6188c3f0b0a1c2442a8b9d17763404132826917ea19ec61e4bbb83320bfc33e8bf4973b24943c045858332066c1b98379183615fe3858854873706641d3811d033e2c741a7922b03360e6c5fa803f04ca0bfc2bf88550b0a30f425f92f28b0b067c0cc8b1d031e1adc35c8c37012e30442598cab06ea33e4a34457fa4560bfc0cf8199023a2c741a7818f0f2a0de42bf439b83320e9c08e819f163a48ac050818f03360f0431e8b9d0b0a0e6c17a830305f6306c61f8c170cf230f425f870b10aa1c3461d85f50f02248c4628c4113af1bd43bc4585874e04740cc922b0336275c1ba83791822215435c8c3d177630c40cc85849777067c0cc8b1d17761fac5e2cb3127ed2eee0cf819917522c724ebc3a7023a2e740cf8199163a02840c7819b078218f44eb825b04d2304461e867b0d761ae46188c3710aa1d3c25e85f90eee1e04620918e93af063c1d3811d173a0d3c97d87e92456275c0864bb1821a))) (q (ReplayFast.packedGroup 6 0x47c0834165821a13f491a87e6819715749f540bf833600ec05f865b1322264c32840bf833e066c0528585020e047c57d946f017e00fc0b28ba6817f00ec2c280a5020e047c0cd819f15f602fc5e984bf04d20404a3783030aba1a2c065815f02162f943f541658336264c4c8819f15f601046b28bc68197067c0cd8afb097e09a4053884711c6361205fc19b014a1614083811f0be20404a37855d0f3200ec0c7857f017e2e9c065862b252e067c0cd8afb28de0c0c2ae810d008219ec5e340cb814a1614083811f0336067c57d810128de0c0c3cc803b033212e42598bc917961a945d686b704c221541c28165051502fe01d8585014a047c2bf819f03362bec2f8810128de0c0c2ae87990332063c0b384b909662f245e586a1017e1e7439980ca8f3b047c0cd819f15f6063ca3785f10afe059c25c8bc90d4202fc3528bb5007e0994345828b0eba058448887e9021515fe0cd85c30b8202fc3508bc882cf00fc13281670c561f6c053428b833e066c57d868b031e187c25c8bc90d4a1a845da80bf1a02245c3ae4165878218f439887750515041e01d8199138627049024101814a161401d868b033e06640c7819b033a040408f85c502422c545ac8c2b020e19f433c8c1d02ca30a42ad879b1b0a238c5ed88c505ea17bc2bf8bc2820f02942c28101023e06640908bf10b0a02940808121033a066408f8b59033e2c5401f8265185600ec3458165015206640cf8b1502ca06745ac803f04ca0bfc3ea88470fd2238c3678c290cee215c60e4101814a161401d868b033e066c3d0879d020251bc57d8107134e12fc25e8bd30cee2f1a4d3c19f03362bec5d3803f04ca269c0534107833e066c57d8ba7007e0bfc0cc8b910d16057c36a8bd31b0a238c973810696fb151420c49a7833e066c57d8ba7007e099417f87d5108e1fa447186cf17a619dc5e388578ab60432080c0a50b0a00ec0cc819b0246215c5c481010daa2e7a080c199033a066c2c280a502462cec0cf8af5007e00ec3458d8511b2238c91389a702022154599c73917ad269e97382ff02191e762c280a50f4200ec345879d0cfa2ccc0cf819b28de2bec5e989a7178d2cce052858500761a2c0cf8199033606740918af516762e7c5c989a784d212fc6c2804111c6211c0544857814a16140cc819b0bde17ac42a870917351e860cc819b28e6048c5d0479d83361e7433c8bd48f3b02942c281990336048c33c8ba082cf057c0b392d502151a762ae830310ad185634e8650814b066c05289a5134e2f9a065c6b710a902962c28bf5019633dc19280a48197067c0cc858517ea047458e825b04d230445f086b9033e06642c28bf5023a2c741348be10076066c13086890d4a30cc3518c410f3a0d3c34580cb118e24544018152814b06642c28bf5023a0d3c915818f03360f0431e80a50c2a15442ab855d0ab630ec61c8bd118621c245dd88551a022e7439894150de61dd2052c1990b0a2fd408e922b00761a2c0cd80a505ea0c0c17d8c1b17a2305c38588550f421e746209415118e245459985f50e1a30ea599c19f033216145fa811d163a063c46284bf16662f823d0c3c10c7a1bd43a78774814b067c0cc858517ea047458e834f00761a2c0c7819b0f4a34049238b31122e473460480a51832214c62085cf0f421a845be8be0983316145fa811d0332067c58e834f00761a2c30986cf17c230643ce875d01961adc35c8cab186d30660cc858517ea047401d819b0d461e4c34440a5831e2fd41a7924718121e943de819f0332161408e80a5163930260cf81990b0a2fd408e8b1d069e00ec345819b097212fc3d08be10d42370c3ce4bf595022a0c5f3d20500752f9659886ce910b12e442d888508cd2f860cc819b17c2047461e4bd18b0a2f44666479d8b0a06640cd879c97af0de43c04bc1823a2f025e8c199033651aa5e1c5850332066c6568c19023e2f0a3d9c29d0f6613725e6c199033a03f25dbc6530daa19fa5d8c7850e9d1a9e353865097531b543604b998a7a13aa5bec269097e47244134b338daa00ea48dc1a5240921de24f845a904f09a436748098ba20d6c3af8be7029d1d5e5408a830ca11bee13484bf123518ee0d08d868b0b06640cd81431a5d0f261e480a8807706640cd8143007634ba1f8c04118e100f6033819f033200f21d3c207037d08de402814e80c7018c40441ef8caa1c9433f41d98caa1c94340416991c6200c40840cb81961cdc39a8c428197032c61340a18c760ec2031d1cd029d00f611c80908077067c0cc819b014205a401d812302422bd401e8b9f04d212fc03181d910aa0de41cd41d980c6066c0b4803b0246067c0cc812115ea00f45cf84bf0f3626144c1818f078218f408093f711c623142e185bf174607645cc4101833606640ce8b3b0aa215745cd87091741018e0cd8169007604840918199130a260c1e0863d00c60d441a58ba3171e1de437d865080c700ec0b48123024206640cd85ef10aa17b45cb86bd171a0dd40ce8b3b0bd62e6c3848ba10606067c57a803d173e12fc134818f239500f60b4803b0242048c0cc819b007a17bc2f688550d6e2e5a01ec1690076048c0908101007a06640cd8985130621dc5d185c30f2e067c57a819d167602840c7862b252e07bc5c98041046e2e8433c80631a3e1e143a54237833206740cd8b3b0606) (q (ReplayFast.packedGroup 6 0x4140765403a806501a948c52325214df6015841f26f9523601a8e76a917195c32990c09ab713cc6ad4d9789e6365aa44c5232511521e17581dea90b206c0da490990862422616c7851859520e01a85231981359620f84f31aca0fa25d6c589175952062c49190a8ff10443da886e88a311444324e7f805600d473f547d84de0d1aa3dc3950311136e44d84daa8f318b431b8546a49f0d1c92786430a8d51de30093cca8eb118c0da881b247721a4440923b18e5104ea0481fd03ba077c3868412a8e721a48d3937ba6f60fa2a38c86911024edaa37c46326d551b622d84570bfe17542da546b86ca08baa34c2bd06ce033aa2dc22322f55166187856723d951460a48128a87b00d43d841db83f6076aa17c35d057950862c491e4a83b4db400a841f2359505618780cea81b1d4c39e53e7836a1a6c4618816a7a7199c7f0538f8652210c3da80e7050d4bce9b38284a5e3107c99d52d585ce4b3e12681e0a5970ca41119239057e3472958c3291865329621d805e982f1c3c3a7874706c647fa609c387068d2f060fe81de977f0e1c9584b8f977e2f045c78121182d2f060918bc0977f2efc652811f182510c62188418a58714ac11584e6a5670ca41424df388b651246f952b187120782915c7850e8d486e0fc81dea3f30e5436351c98c0a061a8c9cf8d06523e228c7c39503191a1e0ce819b0199104e2098686a3171ed422e886b07d53ed6194821896db06cc5b6881891fb1f0447e4e398bae1dc2716c23927a5379e3bd87129bbf20744218d369b87162493a84df083a46b26d5c29d1a6d366e17581df0ce61c526cbce1907d136562c483292355362e3c287129b0f16242234d839036210469bcd370365359643391a526d9356e14e801709ba1ecc44a881310c206d434994069a6f078c9da82829a3f0bac67cc78503be19cc3894cd18ce21c52667c2e10519333644f886b09ba100c1f4442d885a105a665cfb509e63eca663c42f0a661062662c5d30bb61162660c7b5113e325a65ec589089132b6217866d07a2180c35f4cab820a0122297c52f09cd329e2419408993b16a46ef8dfd08b5324e2e983d09913204c41c9198985330a41414c718866106262ac589232531460199367189b0a746534c438a7a139a620c587187f4dbc2318c3da71e219261cc32b186530de1949367233130ce111945128ad30b635f866b0e2530ae15f871898530afc38a4c258e4e1c42610c3292331306e420857510d2116460cc45d280d30462418c0984721b1a5fac5b500752fc614e8be497cf324c3774be5865a162c8d54be1a3da47bc5eec56708292f6e36e91d697af1b741294bd5819a47e406a4bd1892e50225e5c57517692f2624b845717874b8422d4bbb806a148c9944bb588ba11625d6c89b09bd22160cb888482cb155c0b2469d832a1a725d3c19117b92e8e2e7940c8fdf06543f748ff8bde23fa080c37302012e760ca8c54972b12bca2c4b938cc6462a5c8c03b19a1056e3cc815a91ef0d6c47b48e9832a23a25bdc3072435269e0d0943c829b173c0a6499386b236aa052c55d0149145e2e8941c89ff19840108517248510de21b84fe91cb196471648c78ba2231a42fc38f10bd22261c8945a90af019ca17485587324f9a423ce2316f5209e2698d828fb7179462847d58aea146c27547a5898e02d23d0c36d0bba1dda3cec3d527e91bee36a86808b770edc1e282ec8b7316ec31685b88d4f091c0f045c3821e4b3c69b80fa8b0b0bac0f0457f85c60a32178c5590e410a2e2eb877482cf09ac129410784ba1b42080c34b05e21e9205fd2050ef102961818720807706640cd803b0d16161405280bf0242048c0b388550516041c30986170bda2e5c0808ba306a21d744898b310336067c0cc8af50d6e209c5cf41018332066c2c280a5017e048c090803b0516041c2c186170c2604040ce8b3b0606260c0cf8af5130a1e64345818f0d4e19445ca86a90d12119c44483250afd0a2e0cc819b0242048c4c18985078218f4398946d27fa1dd2083c585017e0c940cc819b0b0a040405280bf024206740918b3b0aba067c57a879900761a2c14588e50df61a241a68261020e187c2e185c117462e5435086cf173d041e48b868b0332063c0cd862b0eba041c5d146fb8336067c0cc8af5031e1bec31584b9097e2e543528b9e8df706640cd86fa851704042c280a5017e04840cc819d0336048c59d8303033e2bd43cc803b031e15fc344828b0df7170c2e08ba30d562e52145c5850336066405280bf0246063c08087990242067c57a819d16760c0c2bf86890aba00ec345828b17461a8c37d8b9e8aff0d341308d00851704042c280a5017e04840cc819d0336048c59d83030aba067c57a879900761a2c0c783510eba340448a826904c223145cf868909721a945ca41678202161405280bf024206640ce819b02462cec181855d033e2bd43cc803b0d16063c39c85ef06f2059c5d185c306a21d7448a8917118a340425c84bf04c22e545cf86a50d11059e05f8379014a17bc39c81010b0a04840cc819d0336048c59d8303033e2bd43cc803b031e059c2e08b950d421aac5cf868904d20d349c841678076161405280bf0242048c08383790bde1ce40808199033a066c59d855d0f32063c3bf41078336067c0cc8af5097212fc5ca86a1173d02fe0528585017e) (ReplayFast.packedGroup 6 0x92c0f055e7832206540744e1ba1e2386c86555e58446161c23187f09c3338649b755e386525564142959b2209578615d93991dad577e00b87b482c3162c8d384df09e250443fb812b0252057c0b080e519ea347412b835704865466a8c809eabbb0054a8a53939a3a081c9c955db8e4a1bfaaecd03f2baf55648785527aa4e40f2ab8d195120a55c41424e1b9c364d8aaeac0e5282155c6ab8873caba71b5435655d19132227c3f980e30f69573e2c59152ab9b1d8435655cb84f202da63ecc7d112957260148e60ab8f08e41e655c58daa1a0aa8bcedf2a2e3fbaab9c6d52ae5570e9f191a70785551e00b84f32a8e5412ae0c45d04361ac2adfc7470e9a0e3419e55bd8ec21c1aaddc23919e149de2c483291b1249dc8d155b98052005494d55b78b6600eaaadc0332ab5496e00a925aab6b057c0954fbf806600b47df55b389e64cd2ad8c8432539555e0199556aab300ccaac43c3908220cc1e15515804e4dc43d692890fe64654a8a5465aac63aba99ad33528c956be2c3929b8f6a4a24441929aab5b00cc944485388be214a9bdc4f326f54da61959368ab43161c1958e16aacb0a74ab24bf189e62fc2a9cc1d1050d46b6a9c91aca36f00bc19591b69b2f162c6cb51ad89e646b463b4bf5857656821a0c3b90c7a0f041a08bf4ab57162487d53f9883a4fe299ac58709064cd2ad4c1e91d2507260d881c90429569e43494a8a4ab21ac4419254ab4b0a4c8bf40e381c604aaad1c4992379568628a9588a77f15d49df559f805a057cac9d5930f5956761119216ab0300cc1649580aabf088ca4d83291066557c68e559b85265622accc7510e79544e016815f2a261eb2a56c2932959565e25292592ae619ec20b53ed8ea24fb2acad25d01a137066e08bc8ab271f840785585892e5612ac8d1d12b1f05d4ac6c7c112494e7611f87b1273a20840f181d6ab17120c69d55898e4a1c12381c2bb0c76070410d869b0ea219f438155878a2a1c1aac2d46d2379560e3928710ab030cb49b4557f906646e23d0c72503861c143d08700a8df00cca37557d894a5022abdc32b20d54d8e9bb81f303824d8c0df40e1825603841435579804e00cc756557787260bb2abac5e1090155ce252824f274a4a4a92acdd708c64952992c463264955c63a882930e0d55be2d78bb0a9ff1964a7f556d8b1230faab5c54519dd55a611192f7805e4bdaab3c02f28dd55962798d94aac70ca42c4923d0a3646f42418d892542385a63fc29d18fe5412a94c19d0c7a0f040cd83c70c861464a9455618a3650428dbd1b72371557e0ea87b087870ca41e150ad8caa42b2aaec02f0f69556e16492daaab30ca4aabc2c926d15556420935eaaa714f499248738e4221cc211525589064952aa8c78d0e91553eaa194a8aa9b08fcaa5c223042955266eb918326dd551e40e88431b5531f60f18c7c90eb078c43a55458ca64552aa1c4632475550622e8c72aa4b194ca92553f8a36128e24b91bc8927128c24983d0aa7b150c25191bca3b715d48ed53ab88c64eaaa9dc02d0f6154e620e9274aa6f175c2d940e781ce0a0aa5bd4b7050d30f661e83eaa493086c924529d8b124a72a9ac5890f6a4a7644f8883253954ce1e895318a8612848de552f82be0ca4095552d8b5e1162a95c4f32a0d54a615e80d0910b173c4425527859243baa92c65522b5548e329914ea417088c90552f78f624bdaa90c03326a1114622883eaaa3f0db43a4551d88c60f929a1c4632685104e2098c70aa3700b499d5519906e2002a8bccef094a093c94992591b26015c20b55158256039414355138fea04aa9a1cd8724ea21e420e9342aa2349d401384331d61543e15f9374aa1b094c361550b871e094aa84c15f24415406a8083ea858700541614bc390ae2f0aa83c7b52a0b227c435937aaa07501ca80cbcb09bd0b0e0af802d06521ec43d4812510821fcc1438285058604aa477d20302a515e632a915085870b0c2bc88eea9ff195486554fd8cda475aa7dc02d0f694f2e2178531083110c6298843097874f2c24c8bc2a9f346040c451858b124612a7bc653223d53d613e827b00bd53ce23191e2a8831214a4e9440a9e30e2c0c4548b8cb2522aa77c485089153b664b8409089120ee41d8286a9d7148c64b54e98652526441f9198a9cf1b248eb50158cb2195480a54e586560862a6cc65929b1538e32c865520b9538619493b2a9bf23d405254dd89e62eea8f1c58923c631de2798c76a9b7005c79b54d98caa4342a6bc4f3080d53560fe9258a9a7194c7be54d18c1e0622a67c6550cae3d9aa66c6571ec5532e32a86572285532620e8060a98f0bac91c54c589e64db2a53d43d0652529a203c40f080e4f82a61c2790f49530602d8b8700c152fe2ba8458a97b194c7a554bb853a360aa42c29d290952e611c9252a96f04ac3fb8840a96b00ac01a8e82a5e3005c01592f0a96700c4a58c7b11b0552be2d7845aa95b1d449f3548d80565232a55c83310820f0e1e18218a953088c40d88332417482c8c654a79066085a97bc83325ed529611c858498ff0ca463f54a3a10a0ca488854a180621ec2a4fc2c9050d4c562918035251120ee98a883aa43f0cb490f54578652466441f94568fcf22cc3f3549d80621ed2a4dc22329330ca410b549783fa521aa4ac329292707f443ac1df10ea0772a48c2bf291f))))) (q (q (q (ReplayFast.packedGroup 6 0x43cc484c32d121115e639d857897e3005c2798bf10af32eb401990f2844f457cac090f082c3058411385791842306466586590826536474e84f3002a009ca834ccb87aa4fd460ccc211832196479b4c1998420f5466580151b7a38ac27684f31c52576c3b18c19236a37349ac95329b7b0f546de90a69c570ca41ea82c9050e21048d384dd0a3631c46de8e9c9c5343446dec1a10ca1332e6108dbd1836332ca8284ed2b12556415d90a69b7b13cca828843065255643da8285214e55e4149820700360702610c3d5002e30840d192052a8e38a432a8dbc9c531e746104dbda596459a610c0171842195460d8c7f89e631fa610c0171842541427684f318365624aed82930ec2556495890f69843005c4218ccb1842306a665d4fb10864f2c19495590f6a0a146ee8fbb2af20a4ca0495890a2a124a60dd55921f115e60b08227183619642bc952328ae431260dc161044e306c8628ccb21da211c7678015004e0ca43d49179043208e49bb4cf980124d8a665c2c906525564008801527263b3a60dc161044e035c26b80172ab243b460d91512596453c3b0849909da576a60dc0172ab243b419484f3053a466461b88411072009c43488c11d9e0fa437781fd2bd919b63928de4858f227c4359500844f089c163849723ae19b420b4c198a622f0e3938de48f0f0a4c06a42c7844e0f5c3288787058e002c0d086759a6a2f22163c3d70ca219d4005879d002e0b1c27695892bb60a4c3b0832925620a147df9366858f54143fc884306520b1c3da845d297e03823c3c00b034209fc26b83db2a522f2233ac00b1785089e1eb811b01ae09fc26b82270e4a335c00581a30f0a379438985bb0cea1584a2f85470936116a33ac7250f0a1c4c15f8de50a36195413f95892bb60a4c1b48305050647fc5c893bf1081126639286550ec2576ca14829305860afc38987150f0e15842a342c3802e0a0c8cd8841043621a460c86b4844f089c32c8653093213cc1618f3489331264113952529fe567415f8cf88933089c329865909323cd400b94572ab243ba24cc65901ae1262113c78507ae035c32881a10016068c24c84f301ae126479a829d044e0c6c3a787490aea1d4444e4499a196005caec42c787d636f49c7886a8587005c1619457186e00b47f142c380ce0ca4113c29d2356306c8cc4225913e21aca81416182c2126432c86550ca60b0c8a98e271c56434c8b59169002e0a742798ccb103621040da81b3189a0a0c113822505e622fc16392fa8587194c32a86591c52125ca0482c3237a105c33a866d03be1c3c35f4e29a2be4334a2b915c97eb127c26f857508b512660b0849922a638a41ea8fad22d63f94aac90fb03464ff49e593592a6245a41e8921f2a0a13b4ac48bf505264ac4869521fa9f61ed401395169fcb005c00a90d31dbe3f0e15d8fb1840e1f227d6c4f3199621047d690fb06520a1c8cc82bf2762434a7d6c2c926bd332e8d384dd0a3631c492d8ede8933046c26b83d70932335c0d0800b0346561486690f3002e556224ccf73092e50243ce82c3893213cc161449989ae046c24c841b113e0ca4665441b892e137c26e85750a36106c22d4ccb90860a1c1648fc31d660054a7d42c3a20a3bac00a955882c30b0c32c865502c257f490f8fac82c3194c32a865902c2125c6658417237a19d428d93b482c30cb42c581612a4e57fc9f182c909e65494ace94fe85870cb42c582c31f62379e7f2873b8e4a0cb42c593e317ca226444f82931206210ca1482870ea20afc6f3873a9fcb13b44844fb19f623f9490fd5c309e63de27f2c32d1fca13cc87c82c9258e0a1c28d884118e2496c76e4fe5865a162c9f19509113e210c14382c921f23eec2528cef2812105c28d8ead083a00549f44fad865a3eb427990f92b4643427d6c32d27c63eb444f84a519de210c20b851b050e10749f082c9214d3ec619691512bfa13cc9f18be5113e0a4c42182870f920b240f990ec85870cb42c5811b01ae135c1eb82c30ca2002cac283d70ca209fc1a28a810e4a242428885d328be16d4301871085873ec43ce84972812135c08d84991996069c7f284f3243e0b247e082c31d61487e24b938b258d3f9619693e32a12227c8d28843050e0b2472f8015004e1eb2665d40909ae046c24c832d0b163eb4665815f243e04ac28d87f32bf220f4a4f4fad865a4f8ca84889f10860a1c1648fad17e23f027d8c32d0b16580c0b0884703e63ec427995dd1da93ec65f282930f9105860e2832d0b163ec427990cb02c2206c4198841120e19a4142873d1216482c2e44fb1865a4f8ca84889f10860a1c15f92931f622fc47f2552781ae226444f890310860a1c1649527281a43c2b01d60109e63dc2b00c32d27c6227c421828705923d12ad1c0172aad1266033849928da568aafed0c517e24542665c4f309ae332c00b95fcabff42945f890f0aa130cb42c59508abc71eb48ca95e292135624aed82930ea20a14484873cabfb0cb42c595151cd957ee0d192e387ae4b8aabbc7252b121c5438883052aed57e627990f118e2577475855f7a19a211c76b55f58b160cb49f1889f10860a1c0729220a39f00448e753b5a76a4b1aaf9c067178557c619680e0abdf1d8435a53e1802e4f829ccc2bb273157b620e871b0d0957ae3d894a8a38345e48ca91c0abd3158438a424b85ce) (q (ReplayFast.packedGroup 6 0x77c1139376917f48f474e483b81c6148c01a81250e76004400b883b07ae00540d186510cb2391241dd5fb108e2f0415f8ef10652057c41d473b81c61cec32a943d17762104276958905264aca39dc73b01c6520c01a8523117e50f43da8bbb11ca20cc43784f31dba0ca420f8411090608643c28c0891cb520c01a852317764a24279858b22d522fe071812517820afca1e95548e7704940d183d723ba049407188bf0caa194c43b94dd0e762394751473b806a148c39d48e5a5963b9a45fc3d727ea049243bd495024b038c0928011002a199c43b88bf0cb2242410388e492133ab49bf94ea91cb00440e081bf0526086c1948285107a45e4a4c48bf8cce005c29190a729d649bc194889924e642ac8bc84832b76086243bc3d701c60494333849910a706848ee4499802e3cba092c0e3093204923c4c57510ed126639286550dc600d4291943d17764a2442084ed0b16562414995e305060afc6c5412581c60494a6e8499006a148c3338eb10e771ed420f9289267621bc2ba845d0822120c229470385260414069412581c6520c09294dd183504965dd84f30032148c01a92890aea2eec27687ad0fc215e4aac8fc10652057c09280eb02920414067457980ce21da24cd4dd2906199c87c43e38cb24d8a191c3d70346335a18ecd711791058e8be92a282c34dfc63b40e787aa1ff2071c0d702c2038c0b181a3063a039c0088017002a157c39286550b120c8c231918507c6508443c8e9b09da233c38188e481cf0c740b181a301c605842c480d701ce1264191855f87aa335a24cc7250caa009c92d8cc1175a210428d84ed0e2a4ee4ac4432386460f8c76940e78caa162423191851c32315443f84ed232a4694ac48c970526039a1f1c72509ae07f40ee81df03b2338c15f82e704e2157c6f28765249d0c8e32a81a309ae48143b080092bb6157c27682bf0932077c0fe83e2863b058c0d181c502c20c8c0088017002a0c741ea920508261cec68d8ea30af24d8a18ec31d292a0f8e68793631d350c8e0b1816106460f8c013953487c7068c1ea9205082607141f1873ba9e651921f1d3431dcd0c8e0b1816106460f8c39d878929e6432c4238ed48f1343244238ed28e770c740d181c50b1248140048e1b184231da191c58906450f8e0b18161292a559476a42278472543a0b1c0e302c2058c0088017002a089c39d83e307aa36d4a318e948e771cec16490a5117e3aaa39dc6550b12157c3b0873b08c64614a10887f09da465499b95888e77195486493991da5157e32a95db285213b414991a8844f058c00a80170022058411383e30abe196432990ad29e642aa2afc5890abe31dc44c91a710fa4e0c2248ca71d2915e632c94631d45089e0b1801702c20c741138f44863b196432994ff29e64322113c2c9002a005c0088161044e31dc44f884326bd089e8658ed5040e06fc10d921682c7038c0b080d702c6195418e82272796370c27695db0ec21d8c9a1802700663efc6f18eaf09265022113c0d702c2038c0b1831d004e00cc32a8227214a3aac103801b0576070218ec7250caa09fc6608bad0a3613b438887152b121e2418282ec844f058c32a80e302c2035c019822709da5624aed82930ec24ac4877422789ae55b424c90ee82c705840b191ad0b12089c660851b18e20c74191c3292a290c76aac8eb0844f00cca88416382c2575c2798bad00663d12071c16101c6558c0718161044e0c7400a81630646195439d857910a522fe15d92cc90a71cec32a8589192e137c28d84ed18e2562415d8ea48af3226444f917910fa210c2c485788e7719542c48cca82c70584071831d044e1624a798c771132227c8bc887d1086058c2bc86590ca6436a2bcc0150892120ca0491cf1d49058e63b889f10860cb4a4f816286470c8c88283e3859249da191c589065a0c8c1f18d8710fe1fd48ca91a5025657541434323abea4b1c1648f4c863b089c2c491ad063a195419184ed2b122424149955b057642ba18ec5792ab24412113c589002e0c7411386550e4a0c8c276958912120a4caad873b1d66009c92d8c1919811cee63884330a361a1463e8c968647195439d8bad0066009ca318eb2863b005c8d64227802e089c27884ef0af238f471d910500660b24aab955b19821ec4191831d052a146c290881b104231c477581e92546075c12b885318a915e62c4832d2aae54542afd4631d61089e2c484df175a226444f80330fe6210caf8910481c705842c48bf1044e071407180152bee0cb40b194ff1bce3dc20b1c589065a13cc63b91e3238a57d45f29221112a0f7c3cb86e7258e06440b180db0abe22fc23040e3844e16242bc94ff01c630a4276958912120aec8664c298e762eb401395f68af316242798c77175a226444f80270fe6210caf895f6844f16241138011002a15e432a8c2919971cec276890898531954af090cc8af33dc42798c77113e210c2bc8287065a3dca2bcc2c92c0243ca113c5890af2089c2798c77175a226444f80330fe6210caf890f297e305842c4801717e255940718655185213b4ac4829312120ca4a8a82851dae20f40fe8e2d03b9242632a89089853162426f8c218652574491e4c198a36210461440e3a2be0cb4a8a8ed503fa077c15f92c7050e21043fb80e30f612fc600b8bf1044e15e632a85890af213b4ac482932ab6) (ReplayFast.packedGroup 6 0x1415f8bff1a5a049c0878d26824f06445fe8bed1802064c0f5800107be06b4af387df0fe6049c2218dcb1bfe19940df41ad832206545a981ad01762fe20f5d0f1006a105c6a341af83220afc0f5826316ca012c0298055021e02ec05e81bd035e2ff460189b707ea2ffc1ee8d3e936f133491883bf016906be0c889b71a42349c0d78bef035630c20d7c1af186126de0c98197032236746b68d8d005a2da4af349b5936a26dc00749c39382270c0074b65832e06441318b0f03d60c2415f8019021e02ec05e8bfb12322c441078b1506c2192492e8b650bc62c625fdc191032e2c4c587819503262c340de81a91b3a35b46c6802d1862513c5b4c7df23be1fcc916807896cb065c0c88b1b08ba01640fa8b1707ea2d5e1ee8d7b047e3752131c1eb06d6098c1674b51832e0644497892d001d0b3e31083a9074a065c0c8945d24ba02ec05e8b1d0bca2c4c58d8b210dd60b3c58a838706860cf4398827f25321d6a167c6eb0c420ea41d287370eb6244490682a3065234b20f5c195032e064457381eb04c70dac64c863924b907ae0cb8191032a2b9c31483ad07520e7c30d818f00722d4c8d98b59041e2d5448c838f04de094c5a881c5059e0d1c1b7836716ce2d5c0d481eb10464a1c6ce891f11ba0cbc3c0826316ca2da2167c191032a2d4c18282cf17f62d5c0d48d9d065237128d9c38706c20cf414491a8a35b083c5aa51a9a79e0064069519b816a09bc3624e278886389a8bec6530d0911f626685e308f945ae9ca891096cb1ae45b2515d8bca1de2618c02d21e130561ee8fbe97e730545fe8bf31c7a30c28a9c1dd05d93a562698e949c7b06a47dd42af855e38f2882c02f0f6143ce1b5834704e643ca87dc12f06c247fa879c27500b543c697295e6a1db0a2427584e90192050c0a28065230d432628284e8a15f06540c9819703222cec0258af4a0cb0c2483250ad966222da609c3051825429e3b094470e92180c2e985b285a70b4c154828c85cb093417242358032043c11a485387aa214a852c6550a1a562283ec0cd2466034a832c56725bd418e2e9860307a13f967d28fe90b1a3fd27dfcfbf1fca16242c5913e9fcb45142c691389f7f421483f858720f93eee7dd905f20b2161c82b4fbba44616342c590ce9f5b3eb488090670b1a43d27d6cfad0b16161c8324fadab5641aa714ccc51c513b9e2ea844b0b6d3b762a082e302053b5e8d980f09d63416c3a9905c9d570244a6880949d470d2c7514ea58bca4972751c2f91a313a5613e80b49c7b2e4c1474e3b871e09c41a34e2d8ca61b54715c6b10d5a0db42ee87749c5315846f94e1b8ba615842ff83d09c33484c3414ccb9996490a6f3c48d0b61378e265867e9b9b19342618dc3898a19fa552caa9134e1a3c5524dc1800e034a6ded2bf0e09044e08881131b0f1a146b8c67f04f6490268dc345067e0e2c0a04cf98c121d3a665c3fb24a213a263ec4f327c13146183820c9853193418683110d092fd692183f70ac24a325ddc13f0c0a05123f3c1a3001d1eee2c595128ceb03b41eb8675002e00545e88e491c8a06948ee467580661ed444f84970946105c28d841d09c21eec99d40ed81da068420dc3d723b901ee0ae807a81db199c076801701c63cd433a831d80d23c6a163c4f3058d03b633382c901c600cc220831d01da13cc3da87ad2aae4d4444f886b0fc20cac22e84df09ba0fa4af385750b82148428f84b508b2164403488b11b522162076c31d01da069ca7f81a118410c76019831d092e03b40d381a101c600cc1eb8bbb00d2538c328431d89e6226c20d40ed8cce1f9c07680e3063903b6076803317e91f9e076800718a20f5c0198bf50fcd0a56164803305292fd60028bf481db071433380ec974f1e545d34c2187ae194247bc79711ed306e32c8cf898331954a144bf18caa576a37dc6530df506ee00e81ba97cb01a4a9647e380d252ba076c0ed004e1f8c5f883d701c62fd400580690f6a54142798be497eb125c5ddc45b08ae15d422e8bba97e3038c3f1831c97cb335c82e4bdd8ae22f725ddd28926761fbe28d841d08291f9e66b8f708fc703b40f482c9004e496c3c4d55710362084951820f03ad0a563d3955b103e08fc0eb81a925ed089618782bc81db038c0768069044a418c5e88e88844b038c112905517a23a1a112d55b2aae110407182951e460caca9f80330f5a1f843da889f0592038c94492eb09ba03c427884ef0be216443f3810c81db03b41128dc121491c0e18d815d028d089607680e3044a0c7682a955706360cacab790cc81db1e241eb800f01da54fc112831d005a476c9444225aa7e00ccaab9289063615d401d8bc881db3d140198c5101da146c3da822509da09fc06b87ef1ee103b6164803301da13b416480332ab61c0c975478987ae003c06b827f2be61e2428d87e3270e2eec27684f30fde432a5ddc45d07d6219c8d28bf48fc757cc7a295f30c9a1f8a3f7c64d2aed1f8e62880332ab61ed4149822509da56247b840ed844a4f84a0187e3108612d4076828305f61fba3c4d5f31e8a00cc3c49288921313b4acd48e5847e33d245fd5370e911e7632d879c90ef0d7c19e483b8ec21d1a3c3c41d2a811cee033824f093e53e404c4227892e1e145e486c707720f2c129412582921e1a071c73b002a005c09280e30a4620ec43b88bf03e6))) (q (ReplayFast.packedGroup 6 0xa2c07782bf078a0ef418386a900325302354c7e10fbe05dc35447e1803241f23efc12f23511aa635487cf810601f4362c195003207ae0d781bd837a07ac00746a9832a065c5778ae915d6016c0d48011003636fc6c6803321e116960c68631003202d402d442595da2bac1078af087f30a2c0778391031e0dac1fc801921e50fe61e2822d00362dea145c0ef0722063c18480f307f204bc05d82a505160dac1a381f504d62d7a145c0ef07220c2407983f9025e02ec152812d031e0a2c0cb8425126e13fe00c87e6884b03bc05d8391061203cc1fc812f054a063c212836f068e07d41238b5e884b03bc05d8391061203cc1fc812f054a4a1c1fa812d084a0e4418480f304c61ff2212c3d70c960f4c35786b50bc6132c23c43f9831e03bc1458391061203cc1318197111206140c4862d0c0a184400c925d017602f41b5836106de13943a582a507f257ec943808911c2003c499894d127a38f449b43f981de0e4407994f887eb26dc6aa42a5851e0bb2145c0f306120e44029828b030a02ac04183470c920d9c5af428b80a603cc1848391025e05544e380bb16bd098e0d281a305d907ae4b0820f12c906f64b1820f12cd06be4b5896d001d04ce30786c4824f06545bb8b7316ea2dc45b7844307fe3832077c197032206540778ae712ba049c099801b035e2d4c13a81bd29922d6c5c38065188906f61038132835f04cc00d8191032a03bc4ae895b024e06f49368b59035e46b20dec21b0266006c5bd8197032206540778ae712ba256c093818f037a0d9c4e38b55041e49b45ac4133824e055409941af835e2462099c12701de06440ca801912ba256c936812701de06440ca8133026a2d4c00c819715ce25744ad818f16b2083c5aa89c7060e53245ad8b87035f49a4947413586d608b2099c197032206540778ae704ea09bc5a98b55041e2d6400c812703220654077895d12b649b2077c127031e0c2400c815702aa043c05d80bd01de014c4e38135076e2d7c8a98133034a0fe41fa4135824e03bc0aa81eb035a06bc0c78309138e015405e811702ae00640c886490fbe04d41fa8147099a32a404c80b483d7014c05d801903d606f432f8b3881df098c05e80bb0032065c0c88b1316362c84375828b01de4b146ae40ef874a188405d8191032e2c4c1318b21017a2c6c37583a90516069c152920d12221d7c345892f125a049c00c81ff24da4f240778b0e851702ec0c881971626098c59080bd16361bac497892d021e049c0aa8019051649b40778b0f054709cc116428b8c420ea41d2819703222c341458b0f136e06a4167875e85170c2431083a9074a08b411883b704d61a2c3af8911241a0a8c13f915284c702ec087812702aa055c00c8309032e0644131892d125e0a2c587842500b213fc936944d045a0edc5af4425832e0644131828b161e02f458d892f125a02ec087812702aa055c00c86290c4e00e458b84251a5613fc13981f116a249b49e4806511c21aac5888b57163113fe96281c10d521de2212c22d046209dc139868b0d562c7c58686d31632238c1ee885108490a2e0cb819104c624bc4968127003249b4077c21b032e02f40c88b1b01762c4c497892d021e049c00c8195057e2c541078b1111c22c340de81a91b1a2d449348065163a35b401680790f9e1f84077851b09b213946e84263817a049c0aa815700320c240c7819100aa098c0d789c7051604cc09a87de8517063c18489c700aa014c08b810f00320fd426683d10516051c1c39153034a0fe600783d707a626d2145c5a70516169427f89b4826b0644099806907f234fc4da8134938f0e3ca3e43f9a88a13341fc41af80aa014c05e81570c52189c0c88039035e01a40328e9517da2ff46018c07138e109442888e31a61271e1ed83dd17fe26d6266847884c7006459c82750d5207ac11641ad84ea08b209acb5d07ba2d8a093c127035a04d40d7c191003202ec4da8b5106d609d40298b39045a197c0e041ad824e06bc09a830904c6006492e810f017a2d44056805507ea06b41eb95fb001e06941d982ec84c704d409385df0bc6056413183f58322012c02a83f51a7e271c4e883dd1392272c00749d193a2273c00749c7938a271c0074135824e06440ca895d12b61ff2093c1af032a063c0cb8191024e04d457380ab00fe2d541078b5906c2304c8d447df983a083c60541358322049c0d787df00fe0c240558649000a019c0568055035a2d74029821b021e02ec05e81bd07ea2d7c1d98393026a49742f2874b16c634fc1ee934b17e52d8e611820f181d2d7e147915296bb30341078c1e936f088c69947df824e086c0058005032e0644131836106de0d9c58a8b21041e2c4408787df11c2088c0de8d328fbf06440cb8b15041e2c4458983a9074a043c05e88e116362c3437585c903520b3e488920d0549098e313862107520e940cb819124ba02ec05e85e30bca2c4c58d8b1916421a4c37585c91222483445182a509fa06a41ee8b0d00b22c5a093c195032e06440938ae7161e0dac1674127835e019c0028195031e06440558081024e0dac69293c9045a04d492e8b7b0cbe1794324834707261d2c0f58b5f16ba2d8c5b38b590e6e389a0f5c05301760702093c1af010202b40338005032a06445a9805300aa049c0d6c5e308f202f41fc4127832206545a981af00ce) (q (ReplayFast.packedGroup 6 0x238c32891d700121b549cd492b8c6a06640cd863d0fbe16c4494c065028123862ba91f690a3110c94447cf90a200343e748dd867616b401d45a5801a1692428c199033a238442888b385c603ea428c19f033221440489433090608e4459819b11ba18a409f8dc70281238642288e111c624a446e862892530f1c1dc82ed07820f2c3f0924f23b1238e3ef87e11045238671086b291bb0f643e748b39bba2114a134851908a18d432384a90772059c1e083cb19e208ca3efc635078218f41dc87de908b0f543e748238c6a0f0431e83b9067e16c401d46298c6a0f0431e83b90c511f860cc819b07820ee43cf8e108fbf0d0c2db803a8f9f1acc2d2c3c1079616923d2c6350c7a16cc19d85b08ee74f6c10a46d3841a1a0a362c00700121942359c3cb078208b2354c1fd00b518a619e95b682c700a40b146279a7a34a469783292a25188600f82bb0d0d186e1e583c1045a18f432383db08f20f5c2d2d3e5046516460cf819d00b9143ea16933a8913190c0cd863d033a1a1c06782bb0a3111560cf8199049e024204ed1a711020272212c50f0a260f42166c2cd0e41108e1c6834287f3007c32c87c91c6e070a1fac2e10d4d0eb63b987790b2a177427443a98ad6139a1d3c77325ea43243bb43a586c60d0a1cfc5670ada139a0dcc279017106de0db81b90e0d0cc6197832b20a10b5632c83a6854b15842ee83d083db0e4407f8186837b0da43ba418f81fe0622093c333051d03be07790872b9e4532077c08922b2163484440898b12161c847408187ae4ada028c4430b82216c027c8b30b21012e0cb819301de013c184812701020e440798263009624ac0c7805100b2003c57e8089011601940338d93160246f40c48b0507fe18147068da509d62c1c2c48e12831f00640408391009e0c240798263024e065c0778193009624ac03686290c4e18841cf861b001e017c044808b00ca019c6c98b0103122c1431686310c0a18445838b0b23a2247449092351122121c2218aff1ace11e458183db09b213e2025c19300960154042807d001e0f541ec8997133a351c1ff89a30c16159c2a3413987fe108a099c3ff091102060c8819301de049c857819715ea260c4c2813301022e5a099c133123e03bc0c98191009e5184314862707520e7c30d8039027223e43908ba123a21c2c5d24139908a108c1ff91d117361c3c5d241338322064c0778127215e189c1d488f5031e2e5c09c8ba50e1604ca0c7c1930322260c4c2819715ea0206040800e827323d407781930322013c093946100da18a431383a9073e186c8e88921112212241ff8b9b0e1a04ce3908ba0824f013c0778193032e064401c812715ea51840298e9517122e7c0998b9725de2e3409c882311ba34c209cc3ad075207b411f8d20826706440c986290c4e04cc5d28d3111c6214421183ff0e1e2e6a099c629075a0e7c30d86d10f862362093c04f061203bc31083ad07520e941cf861b0326065c01c839101e6461c0c68855030a098c318860502360064093818f15fa24ac5828b0b160e01640078af702722bec39c81bd051604cc138950b038a1e040f68cb112490a2e31483ad073e186c1cd412da7aa1e02093c04f01e60e440c6860f0c622154093841d009e03cc1c8818d0032461c30791bd01de064c0cb8b0516020ffc02f8d7f01de064c0cb891903fa04b457c41bd95f60c248a98b5f04fe030c19884d91605063e02a80b51932265c1378baf001e2ee41078139178d04ce58489ab016a3264007826f176604e45de820f17a504b611f8dd8824f3a548cd404f81de049c0c9819503222cec8c38b4b009e0e444ab819715ca2564007812d167e09d405a87a5170e18c42668b49082a2d140c58b4707fe01a409d8e0d08862d32096c195032603bc4ab895903222cec09391871696013c007819715ca04b42688e95016a09bc5a0820f168635bc3088132825b06540c980ef12ae25640c88b3b024e461c5a5804f001e065c572806104f224645a0820f168635bc31880b4809f064c0ca819715ca18a43138039003601340278e95167a2d140968b3f07ea194c341412d9d2a2d3c13a82310f4a1a2c5a486d307fe238c4288422824f064c0ca80ef032e2b940c88b3b00fa255c4ac87fc81df03bc1c8812706ce063c1828347054a02ac16a812d138e09d40de828b0d890b560c5862d24b90a9600c828b01de0d9c0ca8197037a0e440c78305068e23848798424837b0a2487d4127851603bc0ca819707f2049c0d181bd06c20a9416a89290d650b5615281bd06c21152152c1bd06c20efc1fc812703460a2c0778391032a065c1528919084a02d4026863103d604b40c542a58516530400280090ff906f61fc8127051603bc1c88195031e1f7c3f0812d054a0b540de834685ab0e441e2830705aa1692152c28b0fc203bc3ef81270722063c0bb82a5060e4962152c34703ea09145af4127851603bc1c886a9024e1f3c3ef87e102ee0a923e7c12707f20a2c0778195032e0d8422a8929124e1ace21280890ff911561fc828b0f9e03ba093c3f9051603bc1c88195032e461c49783bf06c20dbca858425016a18c40c5812d0262049c00d81ea824f3a5405a8b870f4a133422a84150d660fd4093492f81de1aa41fc828b072206540c787df0fc20d1c09681bd803206bc0de826f11c309b402d46a987f2) (ReplayFast.packedGroup 6 0xf41e980070ca1186e01e83d327e914864db8035004e343a078c87b01e1143e01e853d261503a6074803d1a6a004c2c88cfc81d300f43328844807b148401e80e9034a25b2244c6d50d5d00f607483d7007a50d4244850f01d200f41e083b9034a0cf420b844b00751226074803d0912143c42b8d4108ba1074219831f2675143e01e86470c7a12046a4850f0c350b5600d82d48a1f00f424489b7006a350422e819f033a1484003850e8c37191c321843f0ca60f1c1e5852124825712290c0e907ae50d401e451f87ae335a244c03d1a82186c0088017002a34d416a8cfc863f2bc44db40e9807a191c31e847881b306640cd899c812f06640cd8140807b00f46a0407987b24f9201ec0790022005c00a803d1a6a33f42d282d4807b01e4574803d0fc201e400b8d3500f200442444079807a025c5778be50d6603642ba807912d6189a06cc03b08b20c6c539895c80f334bc4db802d0f4e1f743e580031026057c67b84410d660f1c1e083cb077215d42d480d90c4e208ca898d5306360c7c147829105260afca2d81b322f6567c07482ff041e147c29088d700f222149a840d99a5e26dc01687a70fba1f2c001881302be1acc2ba86272a260c6c147829105260afc0d9917b01d2083c01f8078812f025c697803d136e066c0ce85a51a9e03640028065019a033c691829309da00b449988dd0b5a34f401d831b25e524ce01e893315f24e7c6ab40d9833600f41e3819907820f2c1dc879f027e24cc18d863b15f248546ab846304460362499c6430332066c31e819d0a3224cc067800525091f3e11c831b2375025e35489b7007a0f1c1e083cb07721f3c2d287a90f62353c8bc8841042e2bdc90a82231aae2be46af80972332348c69e9513034a16246a88afb87b2481204bc11b0f5245e46a782170446355c1e083b9012e15d42c4803b1aa20cf41ec891a95f3196caf74af782360f041dc8af91a462bdc04b4af9823626dc1e083b92a262bde2ba803b1c420cf23e7c6a9063600ec3da888302361f3c2ba83291a9e34f422384631236355a354c9b7006634e457a8455136e009c67e8005033e06743544af5936e00b46914af1804e00b46814aef91c6348a576c58d2a25238e03393868d0f0064971403d807a350204bc19f03321ed48dd888304721124241809681b326dc0cc819d042e2dc45ff80d91065038670a89a31b4d00f634380e1136e2ba44718d2315da352401a8aef007a46ea577caed1a921f7c032845528552bb60cf819910ae1f7c6a780651252024c048857515d7120c11c8e1695d3005c4b548e3936e53ec34380e114e6238a572c21b276529ce4db802d0f6220cc10b83d7034a29cc6ab822323ba34d2539c3d72409238e44180e1034a1f7c4718d631a9e2b94223846314e52b966a7886b110606942c38d51276e29ce9028d568d0f0384343896b9c4234d2343c0e1063600ec3438a7312d626d41478d411346001414985750336067400b8d4f1a460ac40678d5f09da138c61e84631aae2b9422488791026218446081b307d21bbc0f1841d0e3645f2572c483090a46f46a44a738332066c18d813f12d734bc1978d62925f26dc01980351bb5208e016815f274d1a1e01d86350332066c31e85b5125e16c2310c7b5058d036606c87b08257120c8c840e19a7a208c31083c107720cfc1e381990336038409f8967000a1a1c14982bd1a4635046b18ae506560a1467e883d1c4645e48dc8d3881c334f441183d90c420f041dc833f0fbe357c6b18d2f065600ec2ba80e1043208e40958841120e4664a068d351aae007c32f93828c43208c4b58967136e348c69e8d411ac600b453980170c4234d2539c32b136e1ec45394ae7a54248fa572c32b136e496c00a8a7390662104aab8219247e4a8469c496b87820ee419f87df1a7a29cc6978d63136e0f6401d80e1043208e40958841247e0afc16481e11a7104ae2ba89b7033e06643fb95b52862348a070c9b7007615d40ce883310621fdc8ca95b5025648fc0708d2301b61ec4033896b23cd29ce194832b1b7127460d28c2093970f4c8f849b78d6634a24b6c199033601a44b68140934706640cd89a2936b06640cd8065027d268e2d5899d80d205020b6ca7302d9265e01086868f9f18d431e83d707b216ca359c6b30f9e34f2494c199033624a22c8c01d087216424c2c017036525b62d585af10451f861e083b90b5200ec19e895d0fc1259e03287e092bb0f041dc8069067922ce0cd819d0a162dfa359c6b30a822f32359c6b31165256600981e922fd24f68cc801326cd1ace49e865512ce50dc4ac83fd1bc206640ce80fb01fa146c15f895d00161aca4b3c199033a03ec175819d033209fc07e851b01f60afc4ac83c107720cf401d85751166199c8d183291b3d258e2ba928892bb06640cd813f19be05024acd4391a9125360a0833c927b09fc0cd819d12660084067868709da0a4c0cc819d01f603f415f851b234124de2138d609267190c31e851903360674067801f2a51208e1a0819903360f041dc8823067e24be034813e868318d41a048b38332067407d80fd05d615146f048458342194400483d307b212223e7c199033a22ca359c00d0ca1169635987cf108a169422a48e38c6a06640cd863d001a0f642d88140908b211431a864709521f3c35981a10cb207cc0ef82e10b4a)))) (q (q (ReplayFast.packedGroup 6 0x18b42de8515084a141c061815b034606841118f391e663cdc797846314e70f943d9c6671e69056e0d081a50c9a1ad4005829303461ecc4d2899912ae3ddc7a58f651efa3cec7ac8d9508be005c2c085872ab63ca40ad8f85028a26b419a831105791ece32686b505260d5c3d989c78526068c00581a503423ddc7a58f651efa3cec7ac89c71b2a005caad88031e523c5448a814102f20514463835d0e620cfa3d9c357032606940d08aa9159e25fc7bb8d591eca3df479d8f831eb2271c22f85810f6647342a8885a94cb26bc3498998938f06947bb8f7d1eb236540a749b787164eb23f5c3010e411a2605b8689010a021c5fb46899802020c62b43f184ba506a1d5c63f136e0eac01c83f1017229921f8c0390a9218fc0ca85eb0d1218ac40280b910220fc45924689820a1e6c64a856b01a10eae2a481950d1217ac3f5862b0f360eac63d81210f711fae40292971022043417d8c5a8d131524317819518f2319c6418c9105f61e6c3dc810d023604743f592970d121ef45ca818b191e01b40428b2b014f09a405349b78a9206543cc8303136e043497387e911f622bc2f582f1190526de38d851b0a9218bc31f8195007202e44db89c714ca17142f58a730f32216c8e6815b01ae03740a7811b03121a22539cc8700822cba532cc8300822caa4e3c9c7190a12fc59349c7808212ec59649b79902010459449b58042142c42b49a38b5a4a548768dfa933b1c3c3634997a37a514c300819e92db019c77f496b82ee03f24b3cedd0a82036409e84ea92c705041b0833e92bb49fc651853f0782331c300892928a6165c0cf49338c0a182c275471785d615148de841903c2077c33e86bd0e2d07e608780fc83eb07d40fc819c87972f641e5492f898210d41fb492b8c0e0fdc26088349253139ca3b84ea8f571eac10b4455803e115246ed099065641ca3ecc02f047e1f6246bca6314ca003a202c0010809215e42b84e69167130c26791d6910b2a34547865090f70a441468bbf06ba0672157cca30a7e05aa01dc03b055d215e01d8cca908b00ec4e3483580762fd2212c03b08490a9601d82a4904700ec71d47a5807638a23cfc03b1be51ace01d90628d5300ec70d46478076304a1fcc03b07f1190e01d8c1a87c700ec1f144938076124a31ec03b193918d601d8cac8c3700ec5e445a580764b82114c03b0451148601d940089b700ec928445580762e4a1e8c03b1bf90f1e01d8e36811b00ec04643c1807633721dcc03b19a90d1e01d8cbe868300ec65c431f807632ca153c03b17d50a2601d8834844f00ec15341bb807649e20cfc03b07a1067601d8346833713cc61e419989e647920b5c03b237a1804a2984e72586324a074c5411b35038600a8d6481b30b8c148409780ca05fc982403d88ba381a01dc227007a353c03480d9007615d404b40d9878235444db8523006a089c01e8d4f00d203a44b18096807b0f046a880d908ba089c0748441007a019457a8d230f6a0d0444187e11a9100f622089b70782354411380e9007a067c0cc819b033a038401d8d490aea06ec0a18cfd0636009c8dd83410472505a070c9b701b2117411380e90332066c01a87b51106111c2ba814081b30384691828901c22bd4113811b01d226dc35986430c6a067c0cd86471a9233dc18f816b078235442a3852301b21ed42d284a91a9e21bc5798485280a10446468bdf166a12f42ad8ba2863f00f445982891a9203844db86b30c8618d40cc86471aa2151c29180d90952353c2428c3481b30a246a489b70a46038457a80e912c60362144c0e115ea0ff401d857501b20a2418f834181d21ec441981990336089c1fe803b0aea050c18d8d4f0b0e358c8dc8d390346186a18fc03d11663542144c0e11a45036606c822681c3089c032819903360504113803d01c24c3c4b340e18c6a238c2ba803b07fa089c03280e108aa1acc32183c7077224ac3d2854705da4762070c9b5044d025e04b822680771aa407487b50076038444f803d0336067401088b31c2a4c9c06740e1807a146c985403b85121484113811b00760a2426d80e0851300ec01e819f033a06ec42b831f044e268c1a0403b8076089c074819f0332066c14480650f3e18f43da88830126120c94484491c3d18f61138065007a26dc0cf8199033a009c04984830c7a06ec22a892e8c7b345c8fb8d12851300f44db819b033a0f0431e8d811c2a00b401080cf09da0a2231ec03d033e06740dd831f068300f40cd819d00420d0406745918a7a4eba26dc0e9251100ee01d83c1916600f201dc19d007a067c35986350c8600ec2a381bb0c7a16c41138199033605044948005063e2d841a0c4ed1aa20a2607484da807718d431e85b100760f041dc833f033a2e044db81991876036c65a803b05120d02290c03d0b2214823f0c48508891f7e1498dec8c53125c98f4627834a2e0a30dc03d07a60f0431e8651245619841e5c65d0ef1089e01e83d3044e0f2c988450f8b0e111a1e5c6570079089e01e8657044d0d064cb803c844f00f4459850f0d660f1c1dc861b05da0d0401e83d30d660f1c1e083cb077219448ec800b249e215c113450f8c52186c01e86270fbe0fec22e850f07820ee419e803b0aea03a449787b511061f8433384471bb91f862238e0e8fbf0f041dc833d00761f7c35983c70c360bb432291d88c4f) (q (ReplayFast.packedGroup 6 0x2a544c7811d13aa062408780f3041a29a44fb837305e6232a4c7cf2109e63c9a050c1930c7218b42de81a3034a02e4087805305da06244fb8a6913aa097c1b982f3023a0282466c1a50342014400380cf061e0af41ae83b1119a263c5798af115952bce544869314ed2bc60d281a104460cac7984aef8ea62a52565c1a104463cfa54ac1a50eb60cac7ad498f919a24441d880070b2e06940d08051019e0c3c15e8349077e16f45068a1f142a1a3450d809f0ffe23d44c783dd141625fc33b89e1143a15543728c74931f3d9c3a98f6891cf4524195910c919b193448883b10d6a001c02881a50342033c18782bd06ba0ecc0d185e714f63e0c7b28f591e9613cc7be8dc905da3c541648a5e8bcf06947c2832b1eb1165e0d581a50342014400380cf061e0af41ae83b1122219344c489a5133e26442ea8d730d6a299447385e70ec6165c46648e7800e19346b98595119b3e0c7b284f31ef91d8e0d089c720b5179e0d28f85065a3d620d5c1ab0762244432684888397048446684f311b906ae00581a50342014400380cf061e0af41ae8575028a0ec43a685e7077e0ecc488862d0ec6239c0d58a15157e29ec0908737131d06ae18781a503420af41ae83b10aea1d3402884e9122206ac50f8a89024223744c784d90e722b1c3848ae083570c3c0d281a1057a0d741d885750e9a014427483bf0766244431680070346002c54a8a091596047c4e181890316043c079820d14be27ac2bc8fbb1f5a06ac0e381cb23752b2e0d0898f0e663ac4545871d0e121d4c53f84d921292a562ba84e9000e068c09088cd0e6e237483584f3210a24dc2378a6f8cce03ba473c00b0aea05143a684e9000e033c0d181a1131226bc4cf89910e6e263c09189830312043c07a820d1342261c26c910121b207a47724763801606940d08051000e033c18782bd06ba15d40a283b10ec6239c4d689af0dca267a473c05107620d7445b85750e9a13a4488812110221ffc47a88e7143e2b7455f8555131e1ce457088dd09b22b1c3878a6f05ee1c8246ec1a511b9263e0d0909d0446417a473c1a10e6e427482f8223142a1b9450e48b795122a1c3728a7a8ec7002c0d281a100a2001c067830f057a0d742ba814507621d341a483bf076624443168763116e23345448a8714f61e5c2aa88e715161ccc7c348e7801615d422d86390c5a127c35b80b503162a144a089c1097e239a466c1a50242427c1959076916f15d43a689af13221cdc7c34763801615d40a2874d09d2001c06781a11f761dac3b18989135e264439b822322e51d8e003800b023e04844e1818901ea03cc3b1476ba122425c2c3909e8ec72a245438a7b14fe297c26c82f711991c76111909a8763014400381a503420da42f283b1282a0af21d8c5d70016178422c805109d217941b489110b7a001c37186f50ed61d8c15a80cf076222dc38e81410716051238ec3b7000e19341fd81a3034a06841a28fbb1f5a3efc54a89c70e3a26445658123132a260c4bf8391072a261c4c781c713151c761ab8121150e29ec2aa871d013d2a5654a89889597267c1ee8998916f01442eb84e9000e17843b185bd12220da42f286e30dea1dac15a81a50342033c1d8800b08b20cfc0a28fbb033a18b445b89891322271c0918983031203cc07a8714916f22dc54aca15143a28242aa88110e3b1c743ff48b7916e04844e3c2231e511c7647a871c916f0d5c53b8a8714f6155404f87ff100223d463a89eb04f209ec1368941150a28a425c869121590ec650c8acd15722a8c4d283570aaa064c04f87ff1002200c47a88a3166213f41ee8a95116e1e641b883b712fe27dc12f8301076125fe02c9240916f067438f830113ee09e413d826d12962b2c51b84b90d2222da488c1a112fe24443b5823092ff0d940d281a124120f14116491186ca03dc1b281a1045a244413981d892af06841184911834209dc352946a81ef19340d080f7046124062f584d90a964a9c45740f78d5a09dc116405181ee1454028415b8072042a07bc1a10d1608c448040518342069406185d32696177c2ee85db00163314003864d02b61ad43568365241235141da82ef06220c14488895700a225e44bf80f71006245446387310e6e0cfc0d74957834a2b3456e80f71006245446387310e6e0cfc5434051832616f40d287990aba255c5548acf13fe271c39887470e9a0cf408d80510d6e2aca4e3cacf0346002c0d281a1067e05145448fbb1f5a0d3c0f492d292af18b42de800b034a0d6c07b92d30ffe200c3f489150212231c06b8731067e05140c4895714d2036c4ea49578e62068c0d087371f763eb40f489ea922316f40d289a5135e26644ab89ad0f2e06542ae89c715de24443ae835113220cf419f811b0e8e014435b899a80a317b4256805095df157447a8720938f06943988737067e26420adc5df034208c44e3815b1311271e2e9934b15d2177c2ee800b198a13b42de81a10462056c50f835b138d2ba631c862d08492a3e0d281a11ec23d54a6d8c3918663dec18d874c9203177c0ad89890bba287c1ad87970ba628642ed8a0d0016331431c862d034a068428a84250a0e030c4b08a8f12023cda547ca1f0d1a286c50c846308863d9c50887531ed21adc3a349019ef23d847ba8f551ab611942a8890082b7002c2ef85db0ba6177466284ed0c72) (ReplayFast.packedGroup 6 0x27c40088031662245446385870e663df452d85031eca1adc22f86cf14a9072e5298a59001629043a6814502421cdc84e40a3864e08bc0f2864d0146176c2e986b5039611a60d2835f15fa1d1c1c6899283970144193822f03ca028c2e98a5314b20d6c2de8a4102421cdc6d140a3845e07940288327014619343838475149a1b9423495d300a233ac2ea847303951b960288327149a193411781e514b2028c357867914ae1b9447b4469834209cc23446e7834211a61af822c8397294c0058a410e9a05140e58fbe864f0794028864d2b0e0c9c0f284690b07160c311c29d1f05160e0d28f5888d30144003864d151e1ab21a9c64d0cfd0c9e11781e5014609ec1938469062625fc9208a9b00a619e44a88add097a156417e895106a616f40d085830e3e23cc8e681530f262aa450f86a50461160e3cc83530b7a002c0d2829d0dd22afc66285d3159e3d5448785070b023d5a234c05108cf001c06643278f2e028c13d822f03ca014433c867b064e2a64234862312262454443846715722a9a233c80306a6064c2de84b5118a119c0a788290b062af42e98acc8c470d4c2de85c9118e1d7c55e8731053a176c2e98acd0e6e1b9a234c22f06a6079405181e30c7216f4311854d0aa6156c5628abd12fa1aa42ed8313159a2a9c920803900a6253c23488c70ebe1cc439b829d0dcf2a1c57b86a386be2bf2234c913122a1ef44438803015211a40a7826102421eaa193c3530b7a22ec19389150ab215742aa880312de2a4418985db24822a340298153128508be05180510b7a263411781e5135e19e433d89ad132a1564193c2fd11761b9c8b5422f80a22634051864d001606940d081e5135e08bc35686af0bb633ac2ea847304e61c1c4cf89a5045a1bac1af874d028a26443b58737065244ba117c051131a07944d78355135216f457785db0ba6266411789a5096e1b2c46d890d0eba1d7c39b829d13220d7c57b422f80a226340f289af06aa26a405185bd000e069406680d50a2a0c4c2e989a5045e2bf44c88737225a0a748b9422f933212dc4d787310e9a1d1c3ae838d1226067413690ad1315028e02880070146177406a41e786da06843518277045d079600385dd00a20352051c0510b7a193400581a5142a2bc466285db0ba60c9c18d889314b226344f28a4714a60d6c0c981e503ce07a448b834515fa046c0a0835f02ba1ad47bb814f088620043ec8a4b0f7a028c77f80851275245e0288a590f2e16f439887470eba244c48b8b311a0208f451186b90d9a29524c9c33d0236264a449c32715e2174c2ed800b198a28542de864d159607940f381a913ae1ad450f8989141a28640c988931432287c0d28a210e8e1ccc1a2912d02360a74404489386aa1e5c2de8aff14361ae435b8a03142208fc11e85ed095a110c6808893090d2bfe1aa81a5096e1b348e588db047a2434501875f0d7a0a745088443223d2b2e0d289ff130e0d545658af706be2bf439887470eba0e3448a833d1006046c0a74afd8016069468d4af78c9a069435a8f58864f2bc42e98a1500a2002c0d2874d028a0c9c4f289ff130e27ac4fb81210e6e41e4565c29d15950c9e2e9874d0bb6014432681e503ce2bdc35a8afd03520c9c5044afd8bce290257bc5db0c9a0684ae98230864f002c2e981450e9a16f41a58327053a0ca41958515213d0c9e00581450e9a06941938af70f2e2bf44d287370eba37e49dd4afd8f2e064c6d6924695ef06944d78acf032604844088da124052bd62568443090d0c9e192832720f111d6003864d08ea0fea579c43316f92b2e4ff88f7130d2a561db822c932701445238a590e620cd44c980f7140928560288a1515de174c0058cc5152a068c28a850721fe43e42c489a511ee2b3a54ac051000e068c00581a5152a439414e80d50a0e13b466290fd1b2a43da54ac051000e193456586b504362a5406a81a3034a014431c862d0b7a002c66285d321c2109428390dd21c631dc2c48899134a2b3c529917906a6027c3df8d98952b0144194829d13ae290250ac0510346002c0d28a15152a2b2c07b835f15e2174c3a6814520d64184195829d14812bc60288aef800e0352565c0511573001c5474a9580a2001c32681a31e961ad4547c5db01a9285650a8051000e068c881851501a9285602880070c9a068c00580d50a2a176c2e990690d6a05144ebc35f01ed244600581a506ba346a473c1a511cd23364668f5d06523cb2466c32f06563c7a1d8cf3308c63cda050c1a506523d62028c3b100a21934aed80a08b2f068c0d287631eb23d2c7bb8f7d0cce0a14ad88f6e81430ec44888051052616f432681a5034202841b385e30bb2055c05d82bd0d6a0ed41778311067a165c50f8a1912c228545048a1d0e6e155c1a886e513ad165e3a684e90c9a001c1fd88cd001611640d085e71596165c5548acf1f763efc2318a8e8b2f1a4c2cb48cd95e622dc7c145978e6e2a8a050c3b1034a06840288007019e0c3c15e835d014206ae3c287488143165c0d581a50342014400380cf061e0af41ae8349076224442de864d014235cc6258475159e286454087930bce200c565891515dd02862cb81ab034a06840288007019e0c3c15e835d06920efc1d983b11222002c4668ceb0baa2b3c0a28a1915722a043cb862d0b7a068c0d080a1129609843c98803122a))) (q (ReplayFast.packedGroup 6 0xefc2598c6515fe2bdc3fd91cd244e201c0b9806d00e22c8c05b8039160e318c2aa88d110b62dac257805518b92c1e1b6836306d2316c1bb86a9054a2c16633860918da2c0e39c878095ff0da41b684b318ca0dbc5d585cb15fe15846314af786d20db41b18c5b06de2eac578c11d0692053a259c36d06c60da462d837706de2eac08e879903260efc2a78af1100e1f045818b9510b2317425984b1095a2c8c6348c5f01722bdc35085e125792c0e1df836906da0dbc5d5836318b604741bb8af1101622a42a785cb18c62bfc2b6856916d6317406e8b0187fe14a257fc36d06d20dbc5d585c518ce16f40cf836d06c60da462d837706de2eac08e83bf0c0631b48ea8923101e2bc60b9806d00e22bc257ec11d02422fe4633818b8c0a062a57bc5e10d424c642404151896a0542578c0b51645271e4e38f1a8217036c17a810a8bcb15542f24ae989b217ac5e74317862e15cc8f64add87160632567c0f3159718440c44ab9a50649f2551c5db0992067a099c5f302652a8635485d309c6132c2da85b10276115a053c4bf014d2a3e79a8a7384463dba1f7c4c114e6112c23c83ef0d5d2a362b3819e94e713049224a6781ba042a532c53909d529661ae83890339295e8ca91a5120a0a1426f86eb0e7929362528d9319dd286636a86be942b131c0dc4a038ca657124f2c73f04321dec60449af8ade130c0cf48db92c6067a45dc8bb11b6249a4d6c78f0d7d07ae003800b03d526a62a191bc934f00e405c49a586960d54544499f9246203ca0f499b8c9a1b6c34149938db61b0a4c6c17701f5262636d86be92fb182435f4963898a1a0a4a8c4d30d7d245e33b86be922b01044f648db808625ba465ca6914a60a0454048c78cce3a6a45dc03f008a250a449ce851cfa0a7c738482b8c121d1a2abc5570ab62a42401c1a306563aca3b5c327033d037e06f8a6701b6274a06fc0dd01be26fa3b1c99513420ffc4cd475f8c0e182436346e580a2159c36d819e8d4705c4ac687808d2f17dc2fe8ac88bcb1ba417e871e8bbf088c990459784461a5a2c1c00b034a0d141c489628a2b2f5c35f442f885e067a289c50109cd141e13682528a0b15a42b184e688eb12440cf43b18856067a193c537237a18042754297800e002c540811f1385087e32684c91bc507b63268571062635c207bc2732481028e0f6818a81430d8c19f40518c9a002c0d080a100a2176c2ee8cc5014603dc35a8297043e2aa479d847507610a5e02885dd0c9a176c05180f70d6a177c05081a11312299479d421f80a2177432685db014603dc35a800b198a13b405081a303423cbc79b8f3b08ea3ccc1d8821f1e7a14145398f38843f02840d0800b00a2176c05180f70bba193435a8f3b198a11d41d889a7043e069479881a31e5e0c6c1938297119608f41628cf488eb144c02840a380a2141c0514469873215040c440f780a217742ed89d68147002c0288cc50bbe17742e980a1028a1d3405183fb1501014602880070bca014400380f701a90fee0d281a108d103de32680a1000e06842f183fb1e6611d42f1864d014206840ac80f70d6a3cea23ac5d909d2002c2f184590c9a001c1fd80510e0e02840d0847521a2433c27983b1154111d62ec84e90c9a178c0288707064e02840d0846315522a8c55086eb21ae055c2c4905c864f165c0508051001606940d0832708ea178c2ec845914a613a40ab81592b7e3eea23ac051064e2bba234c331034a068485c832920bd0c9e0508051001606842e985df08d2290419381450e9a0ca4195905e88d301442ef898d0bb6174c52c864d08ea11a435a447580a2176c52380a10342255c50286931e75028e00581a1028a1d347dd40a180a20684050868b0b060144003847501460a74028864d0b2e1a8c28a870700a2001c0058f7908b2176406a45158016331428a8f788d470684050868b0462088c4d380a30b2e287c3468a1b05320a7402885bd08c61a8c2e985df14322624221809f1422200c48a85170e661adc51046a3800e19341fd87071ecd165e02880070d45028e02880070b2e028c351c5dd0bcb179406a459781421a2c02881a10b0708c41118a0488eb178c54743f184ee1b0a193ca41131a296400581a514a605143a681210e6e41e214fc58d03cb0cbc54040a381420144003864d0016069405180d502b2178c2ec80f707f611640f293411ea907961118a0c8147028c39885d30bbe176c0058cc5014218e431681a50a2a109428381e50ea62aa4567829f223a088c2c58a1f20e21a8c0a2429f88c6161c88541e5834a443c890912708c6161c55140a3801633140d280a303ca145489041e5834a2ba42e984ed01421454887912f04460792051c2a1053e028a117c01726dd028e05082230ba6177c2ed800b198a13b431c862d0b7a06942128507014644a488e910b03cb1d3400b831b042e20ac9b740a3834a028c915912281470694051922b2221028e111801708c653cc9b78451133221943cd8193029e45e4401821707e20852050c64d0342028c2f185e501421ab435a82770269072e41987f70251028605185df0c9a01442f287070b06028c2f1800b0bb211642ef84e900a206840ab8231140a1d8c05085968147014400380d5014608bc0f28051064e29641ad85bd001633142ed85d3148e294c0e58469140a08747bb84431496) (q (ReplayFast.packedGroup 6 0x2eac0c9836302d2316a17fc36d0d92027c31c87710ca61ac211bc79b013e18e41b4836d140a281c3798237240a1dc211bc09f0c7e1bcc255863906de0db41b48bab032628141b18c5b140e1cc43a0865118da47cc33883790a32317426b84e318ca15342fa8781123e248c45488c50a4a173c1ff8c5f0982318204fc36906da28141b18c5b140e027c309861f046e31b41bc83ab18d60bfc63491d112422cc43688267189219cc32843ab86da0d8c1b4823718da0dbc5d5809f0b8a319c2e58c630c2616f42598bf90c0a067c2b4856d16d60c0c62e8c5b06f20bc43e188f0846f0db41b4836f1756027c2e28c670b9e317c2e58c63140a281c35985690ad615b462e8c6b16d608dc63486a10d3908de181836d06d20dbc5d585c518ce1d042e58c630c3e281450382f111f22cc4365868b194238e2083c727033d027e1b68369013e31742aa8c69097608dc25c81070bae067c1d58b6b0d1219ac30a8c6d18c60a942b58c6518d617d45ce46898e4e2eda30ac36906da027c11b84b90aaa041c2eb819f07562dac2a4861518ba31a425d836f1756064c1b18c5b06920efc1d9866b18da0de4344872b0aca1dc463287310bea1dfa344cc6d06f2317463484bb032631ac18191cb0d8209a45918087016e14fc01c88d0875715241b6836918ba31a425d836f1756064c1b18c5b0ae6159c5db8c650cd631b40b4c37902a317d493341078c2a120c2aa84b9013e0db41b4836306de0d241df83b318ce041c3dc8689075615cc5db410786da0da404f8c5d0aaa31a425d823709720dbc5d5836318b60d240cf85e10bba317c631855302a231b435e8c5302d2041a344c36d06c60da462d836f1756319c09086150906027c62e855518d212ec25c819306920efc1d986370a921ee463183ab0ae6159c33f8c650caa13642f5877110b21cc43b743ab98c6152462d8bab18ce048462e8c690976064c5b583ab1022319440091cd0aca2cc442d8c6b27ee041c2f888d1164600e434447b986da0da404f8c5d0aaa31a425d823706de2eac1b18349077e0ecc15287c08c2b0db41b4809f18ba155463484bb046e12e4502836f17560d8c62d8a0706920efc1d98c61240a1ee463386150bba0a940cf87c198ca15b41d58b6a8f731afc335c5d70e8207bc3b8461598c6154c25d81930f71155625c836d06d2027c62e836f1756064c502836318b6281c3358c6b0ab2155463686b718c212bc30a869d18ce1ee62f6862b100a204234ec5d70e82335c3b8461586da0da45028a070c2905460c981210bde05422aac36d06d2027c62e866b18d6156411b836f1756064c1b18c5b0d3a067c2f085dd0bae155234ec77b0cd608dc04f83690d3a1954ac482a50e211a7631b836d06c60da462d83790ef631ac5db87710e621c443be8567123e537c5b5466b8cd618761b68369140a281c328455598be318c63384b511fd12e61b4836d140a281c3cd879918d231ac17fc66b0ca108de1b4836d06c6316c1b78bab116218bc2f4862d013e31740c9834905fe2c8c11b8bf906ee12e449285550c3a18ac25787b88c3b0da41b6836318b60dbc5d588b10c5e18b462e879518da06ec301860918c2050c63283ff082a36a22aac5e906da0d8c1b48c5b0a9a31942ff8b0489730efc3e0855500da02d211bc8b103261844307860b18da31846328795046e2e5217fc34906de0db41b48bab06c6316c458809f18ba053c25e8c5b175618bc2f4862d03261fec402869d244e18745fc807118c206ec3038c6d18ca1e542a6862a813f0dbc1b6836917560d8c62d834909720bfc591809f033e22c40a78c5b033e17a43fd92270d3a18745fc837700e21ee663081bb0c0231b45818c668c3b17a430e469d8ff6201c9138c5b175622c42f4855517f21876302861118ce2ccc636409f86d20db417f8b2306de2eac1b18c5b06920ecc31785490ade158c2b88c6b18ca2dac181861d013e4b4a30ec53f029e1ffc3f481090fae035c0c68bf88a7f046c57e409f86d20db41b78bab069201b42b88b6b007e312404f88010f7a1c8c33d8c6885ff0dbc1b6836917560d8c62d8349077e0ecc29f8b6b05fe18bc2a4856f18d6269c18187990f72046c08e8afd17f202e4041818900ae314c06b8c4906ea096434e42ff86d20db429f8b6b09720dbc1b18349077e067c5c380b900da00e402b8c4905fe316c5d588b10f72053c2a887fb18ca201c30e48b1823a04845fc860518cd1dbe458858e8c3b17a462d860b0bfe2fe45c7855586ee05ca29fc3bf0a7d12e61b7836d06d22eac1b18c5b077a0d241df86370bc217743b785d718ce04840a788010f7a12e4068853f80aa02e225ccc5f164612e40688c5b1756319c0908c630aaa47bc06a80050042051421f8f2b131e14fc2724555807201640548265189112ce1b6836900c612cc630836318b60ddc1b78bab023a0efc2de861d0b9617146318c670c021aa40cf8c650ada15a45b58c5d01ba0c0c0b8880b0fd2299c01c804101722c8a031c36d06c60da462d837706de2eac08e80630b9e317c26684cb09822c8c6348c6100e205cc5e2880c80c70db41b1836918b60dbc5d5811d0692018c255863918b60ddc08e8799032605cc2aa91cd10b615642a78c5d18ca0a242688c6100e22c8a2aacaf118b512ce1b6836306d2316c1bb836f175604743cc81930692) (ReplayFast.packedGroup 6 0x2c1622986a923790aae32b89b4824f0aac0934b0388c6462422347e7855a1f9c1464aff898613440494afd8cae1064495841695ef183c047918e8f83195c3e04af1883e005401584110892146c2ba83e909da1392532c10f01f51ce62d585788b431684532402380460f8a23ac4a108e910a62148739082d2b76002861a959701a430d4aa18bb6067a533c2b10afd03ae0ca8191006a148c3d387dd01d52936158828c940f475c36382712a1528161649374934f3a3c2318e90931f1514251492f8a56067a490c2b1199d243e19487f52b6923fe392851891e7162444091a729d923be00b933c9147005c451933c91b317fc2db48d194b20e5409f48b1856e0672457c32b26ad228e00883e2909708040df482787b21942408c2010339201631f922e875707f41d548018c0a1ffc2da85b900ce023c2ea84568fff18149e347fb8822136422443f585a6333c17083f5052229640f0414f8a7a05aa08fc11f029d0f2613085d10791149602a85248c8f0d7432345c98c0213040cf42cf8dd60b3c2e447ef8cae007600e8c712632313ca0485610bb6181c497819e8c8719640d086430ca11f9e1c381c303820c1c1e344398ad657a21d5c1dd07a610e400e88df00be13343f3807f07551f0e1d983bf04a51cbe3978511268d1f06985931f084e1ce630387388f7313a427385930a5a067a297c5010a5d1e4e136820d076a094a3bfc4a5149a209c9d2476f9152247a3a0c72905b21c5239cc02107ee490c26084248e47178c06746f990362612368d46901a51b2e0a08add02891a762ba8c3c8d13031c0a24673877e0f1415e461d8b561874275466b8a164f0a31cc53d0a8240e2315c50d278518969e880ce8c3f5164067461d8b5601a43d284e88c3347ac7eb4615815a024a0b5c16b09d5155630084a90c7216c229fc96723d23b72292c26f26c914261cc8aca8a0703cc0c644fd84f60c1c0ce43c987921e4a27cc23327ca08b225cc7850d8104ce257813289670c4c10643af86fa17ec0ba43ab84de02d21cdc5031af90c56333906a85ff1ab4a2686b084b7199c845423789e613743f783e882d3158c0cf414b86c60672060d3f71096029a01dc03b2719027e32586830cfe09b403ec3150339018e2a983dd246d010e1b68369013e030459184d118ba010c63184cd18be0f742698c690f36131c1d9834906c6316c1b78bab00c6172c31884ab0c72064c0a5862b115e2014451814f102213e408d811d0a7e319c26b8bf900fa115c2d9414b86da0da404f80c11646131c63084d118ba134c634836f1756010c63185cb0956064c1b18c5b06920ecc2fc85f30bf631b46328bf90e121c3c6358c5905ee0dcc17891cb11e609748e68c53029e020c29f40c18086027c1b4836d06de2eac1b18c5b06920ecc060861902d2317426484c3099e317c6308c6902a617e42f98269100231b463287bd0e121c8c3878c6b00da316417b853f06e6052a0b4c3b306920dbc1b4836d06c6316c04f80431756318c2e584ab02d214fc0a78801166208dc63482690da108de1a4836f06da0da45d5804318c6172c1b1809f0766316c0b4853f029e200444387ff1146030403184c50996318462f85f90bda0f746368c67105213f43a0868b0dc638e20b4c34906de0da41b6836318b6027c02180c10c3218c425586391756064c036816918c217e42f985ed18da319463387410e121c3c6358c5905ee0dcc11b8c6909961ae44718c530b6e096c08d814a846f09a48e541698982131462f8c690a12054a060cbab00c6318c2e584ab018231a43cd890e81832eac63185cb0956133c2658c5d18be0f74487931d1a85018e631855318ba132426884cf18be2c8c6348153178a2002021c09f06de0db41b48bab03260d8c62d834900c631a426784d3099631745918c5f008618942ac854d18d63194386867918b231241b9826505e623ba021c36f06da0da45d5809f00c631a42658c5f0b9e131463084d31646133c62e86310956064c1a48153100220143de80430c562e542fc85ed0bf631946368c6717f21d04550404386da0da404f806318d2134c59184cf18ba12ac3cc83af18d602a433c80431891018e1b6836306d2316c1b78bab02d2319c09085c5013e12ac1a483b300c617ac2f685f118ca31845fc84c709862c8c62e8269029e18cc400806d0f7a2fa4054804116d5018e1b6836906c6316c1b78bab02d2319c3cd809f0c6212ac1d9823718d6018c5fc85c5032628145038811239a216c2a7855d18ca2dac07a80c117d2363c007423786da0da411b8c6d06c6316c1b78bab02d2319c2e2879b013e18fc255863903261bcc3848c651022473442d854d18ba10d42758518846f0db41b1836918b60dbc5d5816918ce0de439c85ef0f0224748e6881082d31e6c04f863f0c720dbc1b6836917560d8c62d823718d60bfc39887650e8231b41bc839b18be173c0b48c6509c614641d585f918c2130c32b940e87570db41b1836918b60de404f836f17560d243c085cf0956064c48e8923239a23140a985591646134462e439b895613342608b2318c209a42fc839a85ff0db41b4823718d6027c31884ab0c720bfc26684c909822c8c62e8c6104d215641d587710d1611b436785b111b2135c27191bf18ca0ffc2f9852485ff0bfc1d5c6f90c3905a62a7879b013e12ac1b7836d06d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68c398826301ae04740b88697114a2a2c4d8836f23ae079c4118a21041e28fa0b8c1a503421c4414b86f50e521c64003800b0e62270c4e989df130626ec1bc85f506de1e040ce922702e226cc27e91d682e309543ca83791d46065c145892d04fa276208ec7190e221ca413180fd01ae0a5c3a181a503421bd4003800b0e6205240c982cf023a1e542e885f50682270c1bc8781244e05c406a434183461cc44524171818619f433b89bb136627641338ea2823b0a5c3a187190e221ca413180d70e620b3c07e857313be2ad43a18a8b023a0ddc1a787190e221ca413180d7159217dc0b8880d16620d0455585cf28490d0638887290682067412a958300a21de433b868b0d9e2b621a0c76911710b3e1678ac913be2a2c55a8a9d0bee0ddc08e83ff0a9a05c429488a910150b3e2fc85d1059e29d41a089c48ba3274c53f8341823a1a8a167c0070016153416789c3139a0de41ff8b1b0f010b3e2a686a31716047448f8a7911522c0214bc7110e521c6402887310e921d1c1c3826301ae03f42b982970b920b3c30983410bf2185c2e88a9b158e2774559854d07fe2c6c5c54617930626842fc8763132a2e2c2a68b1a8c27069409b87828bf3184c2fc45d1859e01443a387110e321ca43a4838704c603f42b982970b921cc42e883410d1e17e630b85f50bf21b34549468f8e221d243a38719070e1ca413180fd0ae60a5c02885c9068217440c982cf0f2a035c0d187310d1e22961c28b8b1246203c0ba806d140d1a3e4e989cd114a27121a0c0510b9219dc8eb42cf80a21d1c38887190e521d241c3826301fa15cc14b85c901ae069456489df15c22ad42fb81910f2e240419e8877077e0d241ae83611442296c4d885d1114a2a74264897f0682280417c81a90d1e0b3c56083ed2b061462347c68f0cee2b62452c54d07fe12bc45249018f2e01442e48ab50b4e04dc153819f13622a7425585d10a9a0ffc452c8a510b122164e48aab0d471a5c1c286a28d271a443498ad49093131c02f46cd955a273455a854d174d0a5e38887290e921d1c38c838704c603f42b981a5052e16b41a0833d084b0efc1acc6db12010a5e39887110e921c641c3872904c6035c4eb8849052e03f4ac187290e921d1c4eb857300a2109428b8359077e240436d8677033e2a445058a9b148618041b089950d261bac3664517834a0684a17442580a2001c326851907ee10d421286770c0226b21acc729000e06940d082bd12250a5e394864d034a068444289c9141a2aa434b83590a2e1b8c33e942f052d244e19e813701a92126003864d083a0fdc38887290e921d1c38c838704c603f42b995831092191c48086db068219242b980510a322bba480c051034612e48eb82530c02221e24a819e9093193436e868304da12e228bc1a515562aa41c28be3123a248c486880f0a2e05c44cc811b0f070d8419e429793922aac4f78a47141a064434b838505f2097c4434121852e048408e89d487932aa450683c913311d663cd879915a506de36a81b68d9b064c47b8abf15362acc5548b1515c112261cb83890e910c463c18fbc836f1d8432d86ad0dfe1cac0db87590d9a2c1c244921306221a0c264819f1012023467848098e9a180c3a446cf89621b3a3acc05124091b3626085c9037620ea046c389011916f62df8900887f057428d80df01ca25a21b2c5fd2b1e1df2179c795059717f403141b78daa1d84583865b0dfe0c4424483d307ae1ab416581b704521a0c26484790baa48741c6883a85971d8432d86ff0e5610fc2448b070ec2196c35683d307aa0f5c1b281ad24262c8c01c87610cb61ab4004800d06ca1a2c3718731045a484c1db825504d61a0c02d86c119e2130c3c593ef037601b40488eab0b7a48744a98acf01ae21dc3ac827f1216244c4248b310d9a29ac4fd8a3b05e6071c1bd82ca887f0f4c1ea83d7160e12241b2865b0ec21bfc188868b0dc61cc408d8b3d0d5a2cfc5a08b4324264e1454a872b0d06067421f8479035a095401c85bd0c5a178c67893ef00da254c3ac8809122626ac56bcb310d99254e56b80c112a52d0e1cb808c96830f4c1eb91f510752cfe3b0865b0dfe2c1c188848906ca2cf435684c91c312cf63b08277063e55440ce4b3b8baa17fc0cf44898cb61d8424447839f3e3edc7c580e31f711dbe3b78782967302942ae8109a5d2042234acbf10d2a07ba20ac53d08291fee44187b710f2204c111926485cf1ed443788830ff6333216bc2e705ae067230fc61f09cd2cd600c93a896673c8c7b88f531ede515c79a4b2f935e1062596c869234e4dea595c4f31653101c593c7b519992c9615d919c964711ec50186fb099215bc21f4afd884e2bf256dc76115b5293e0878a4e9643024ca3d8094963f347c3284b1d80264b7258dc91f115214a252ec62f0c6e4f5a527c00500b9292619a8748948b29bc7d649bd832e23122a9ca45149e292452e89bd0aa612d42e38ba696331bcc2ee8518962f00345dd46f586d21bd258ac4af0f2a17e441448bd87ba171c0b24063896a171c03148878f2a4e42414c5c70aa622f444388288f070dfc3c1476f8ede149a589cf7704463cda0a8c79502a11bd618886f5057922e615385a311712c462b18565176d2c3e318863f0a8d2c360d08659104d2c2e265819e961311ac0cf4b078cb656f23f3c7e7109d) (q (ReplayFast.packedGroup 6 0x1cac0cf40a9914e02a46c540af9e76188c7ac40a9823a182c02880a90ace067c07a800b015e380424a8b20871724ec9ef8a54815f06940d0811d015203d450e85670e1202bc37a8007062e017c39480510c9a25a406a86f304120c7c3a785ad28be10a428c40af8c820474305850929e21d22054c11d0c1601440d281a101520e2c1b3895f0e52159450f86f5033e261c3a4839925fa02bc0ce495f943a001c02e838b08cf19346148d86871702a41c5878512d10e2e054838b06de3a92130c95f04c227f21c5c0a9143a001c02e811d0c16014432681a3034222e46e08561033e119c380872907161d2497e80af041a266a1c5c38b0b7d119e08e860b00a215840cf88b9000e193423387470e9a0e642df44678ac2279a130c55d021102a650e811d0c160144003864d0152119c4c389b70c4a15840cf82610e9a279e27186450a3211ac1fb4261800e02a40d281a108ce287402e82610c9a279a4dbc0a908ce2874003805d04c219340d281a1136e279e37a8684936f047430580a908ce261c50e800700ba0984326800b0e921d3497e88b5136e1bfc3548645098a132c22b49b780a215940cf86b90e55261e0d289b68da719340d181a10e521b4a37bc19f0b9b1594342435b80ba0d5e3268d86858b0474028864d0ec206dc57c86af0ac22c2a130c051000e068c0d281a1061a25fc10686730dee1892054c0070152287c06641e781ee1a0a054c11b143a001c02e88a70e62288451d80a9240e25fa054c00700ba27740d089fd13ce27b44af8931130e1e641818041097a02a44f081e7046102a60d181a506ae09840548e47058a39220f3c68b03ce1a944ff89ef0b9a0d6c6d14a3b943a1934a114a21943a0d4a50fc1a503421bd408e87090c81287608e860b00a2286a453c11d0c1601444538a1b8ac62806459819e914f047407c81a503460e4417683070bd71c344cb45bf800e069419e836106ba033227dcacd157a16fc56285eb09b213ea084c3030212032a27dc52709f648d4453497f8c9a35c20c7c3990ae61c2c0c7411d823a25fc0288bc3033d27ee32689de93bb065c4ee49df8d6e19fa4eec195124d27664d5819c93af001c2b580ce937b1d9452449b1947a2a1c1078a1c9357002c1249388922b16fc574411d936204740d181a50c0a18444d5874707160d8c19e817b05da1c6245dc8bb126224544af49b3893e1f8a4d8c7291bc926ae30286110e9d268600380ce93331ca44cbc64d0d0926562b4868492ff25fc26289838f0a2622112c1a5034208924bfc78512aa04724b4c131025e1d3a4aac64d03461b0435f8495072a130c129826d0d05254e1818b38928b3d2c496c6671edd244e1118f38917304c445c48b58c9a1a0a349c693116924060d181a11e963cec0f48e5287930f244a240538346068413c8053041904e62a681388d231a449ef48b9825e1d3245aca1b0d1a287a454c31306951e0e2698782914b06844a48935128e250c1ff8a8e84d709ac13989930986266a442c6db0c9a1a0433f826d0986264a3c1c4c70ec6020c36147638346131c2e886c2858b0b14a33475595ea1704986472b892a002c04a84d30d8502be24a800b049202bc04a46cf8db619340d181a10d0219fc21d820c8c2b068c00581a104da083430a82528d9b1b344dc807312591b3603b807112711a8e80f84851f151a5e00384d3099e017a347c00b0122131c04c467d89961b0a30bc5c50b8226622fcc64d0982131435645d184de094a2c7c78b033d10fe3948379800e06940d083778ad61cac3684359887e037c4ad434f937203744b241ed83da1a121a5c64d0d0a133c68a42fb8cce3992167c00b059d04763c2811c859f02b404842978c9a06940d08367254a0af20a9c4190ade054a145c30d0a2d064e0d181a507121f0c19e415380a2265a08ec00700161cc438c87110e520a5c08e819313a6277c2fa879502a6273c2a5828b0e86270c1bc878112461c9c30080510b92067c4e484ab098e171c4de892c8517152c4ef85f5034a1cc43a789d506c60e1c19e85bf09b2098c08d858f01ae1d5445a41538326277c4e985f5023a0a5c38887290e32002c0d281530e9e0d8c1c3833d04c6050405e80fc82a715ac3ca81a503421bd44dd8051000e002c39887430c0217244e1819f13920de41a584c5098e1e044ec892d123a24941348197239a34040a982fb130602f44ad4193823a1c44394871900a20a2c1c7826301fa15cc0c98601135e067c26287290c9a1a0c0fc826d2481064e38c87110e520a5c08e828b071e098c07e8573069e0b3c06b800b034a1cc43a78363067a046c0a086a303250d3e1c7826301ae01440d287310956067c300874f06c60cf4422882302361a8c56c84bf12a90b3e38c87110e520a2c1c7826301ae064414b81a50e620b3c3a78363067a208c08d86a315922b4456c83418a9616fc3cd8ae8859f13b427387110e321ca4145838f04c603f42b980d70d2e064408e829700a21cc43a186010b92067c262848d0b66046c351888515922a2c56c85c70a960ddc3cd940a8517047438882970e521c64028828b07660efc1b182630e9e03f4300857306b2067a145c2970e22014425c872504fb1b543bc4193817a2b0208ec711052e1ca438c811d0e9e0d8c363882323ad047638c811d02e30e3c363411d852e1d0c38887290e32) (ReplayFast.packedGroup 6 0x5c1f443518c023b9a1a6c6552b110cf62ea85c8858b15a455142b9885618d213dc7250caa1bfc1b4958884d70ae43b68c1883f707ec396868080af134402b95ca84af0f4c6744193802e088c40d8833231a06d410b821505f2096414e82a106ea21320b2c01708c6088c61e936f0aee219443591791186207410b82150d3646340da837504b20d443ad82f92775047638c871328f22c3c305810d8aca067a027c395071e03ea022c04504f6047402785650ac602a632686bb0cfd01160c9811d009e1934135862f058a158c003863f106a01440548045090228b2022c11d009e15840548a310b8e158c51583dd0ace25942b28a3d0606064c371864d0e5e059401c804512fe278a054c27b0326047402785650c9a158437f87650152159c0d5870504d618bc1628563000e18fc41a85490dc60144398833d061a25fc01c805d04f219fc0ce86b706e21204165810d070e0fbc50689c9154e2aac53b825717c61e641a643ef87de2a7456f847d15810fbe3ca83ef138a282c54c8a7517c6095c1a6c303069a48a21f7c3ef13b6273c23ec30311790fbe3ca85fd17c6018c48f8abd11ea4faa165c1ab12b625bc4ba8b8513020b2c4b8410d87de04343f292e7244e23ec3be871f15bd0fbe17a830314d90cf608e804f0ac6173213dc11d009e064c31785650c9a158438286ff0eca0cf42b180070c7e014433f8685185209ec0ce878d0d8e094432041cb8652072c10c433d8ac6001c2b3856503730174233404f83721b6c0dc804f00da0474028819f0d4a1d7c13ec1a304f906e68eb81b9023a01441448607033e0a2e3268962809f06e408e80510c9a013c144860711b5013e0c980a9023a01440d1800b009e0a2c265819f1676182435283ef0ebe1e7c41d838908fa09c41b682528517013c0dc811d00a21934309819f09921a0a027c1b901520474028864d00160a2c1b6804f0c261aac341404f801602a4145809904a201441b689ab023a069439884d30d72067c2f485ff0d4a24ec19e819d02361ca4027428b823a01440d18983033e1a94309875f04fb0e245eb42759de2088c77f41b9823a01440dc8607033e131414481ef0325089619491ba83731e14054805100161b1c1368989033e1a9449d8425071206741b6820b037106ae0c8819512b5064e0c9878504ea06ac054811d00a20a2c112850709f209f43094275876609d2145c11d00a2188c08e85670ac21e140c981ab00a21d1c3a48137051656522aec8a7033d141e028800b033e12b44b4842583461092256c49512a20db2212c3890a0d0fbe08e8607127620ac3734193835610941458007019a1e14005800704d606ac189805300a202a408e83a106da12b432681930bfe1d0c27186a90dca146445991d707de0fda0c9c0a900a2002c3a3814106c6064c5d48778895b001c06780d5061e145a212c11d000e1e1411283a18ace158406743198c820172112c74f0d4a01440cf86d7076610920d5c1a1034a0c6411282bd06d2145c0d54225863208940d281a10ce602a408e80510346002c1da8c290512158c355819f0126133ca8642258342069433980a9023a01440d187310bd2181c2ff860909f21a9449d86130d8e4d7437a8a59044a0e2412986a10b7e01b408d804f809e2724555899f17c50c6608e805106320a243b1860909f224ec50c8778809f013c1d08173101a203c44889230f022ad457a8ad0809f27344ea85c115ea110c027888c874306441d0838506fa2ad456f8ad114e212b43aa83090aba2602057c1a5034202ba3b1c051023a286c18cc05106320efc4cd88b50db21de427c819f0b9a047218cc11d0632159c45c893b12991a5e003805f0d2e02b605687629173047418c856700a226640ce878d12fa067c30388b892fb1e3436b838912d31b044afc4c50d8d1b5e13580510c9a1d243bc86d70d7e130435846e78152047400581a50bfe1b9a45cc6a510570e243634319917220ac18c819d023a24ec2e6894d80a2266c0cf493b89f20d8c352427586de09d218cc729063122e645c800700c21b4c68a48b98f1a0ecc415811d00a21c4c2b286db1406067c3bc84f8905717ac08e4809898a0d4a373c94d0d491b362fe81748a43017c29084c715191aae2b184d1033d1a9608e85ff19f1193e16488e48c27181c4be45cd8c9a1732244c01725ed0db604984a7110d09d63a386130e9109ae05480510346002c0d0823104d61a9435584f904ea0db40cf85f901261b0c244816684eb0db413a45318a62067a27cc11d0bfe20aa13ac1a1046209ac355805104ea13343738809033d0db60d0823104d61a941b6811c84d7068411886d5034208c408e864d05fe09ac30386c280df1b344e6894700de28ba135c11d00a209ac0cf836d8aca158c1a9426b834208c4327864d0d5a0db413584f8885327044a0806f145102a645c80a908523a548eb48b9800e014408e860b015210a42638641833e159c05a80b304f214822e8c1a30ba1188e58887788853047421485610aca193431186ff000e159c0d281a10c820ef43684641823a10a42b08623000e159c067805111724972311c64101520214311839912760da44ec493b823a10a40038567114f1584069464181520474214860b000e18fc02885670ac20f1405c8521061a034a311c0a9010a020c36344298152020c08e860b00a2))) (q (ReplayFast.packedGroup 6 0x5644cc89c90b461d2c4e785752be621ec7c08f571efe11847be49d985220d74146487ba16e4364195887a939f005c79c49c98c36002c28f49c1a026546c7d946cd8b3a1b324cfc47308da067a2d1c5a30e9714f42514723a9460cbc195906c8dcb0cac32745a38c523d8a2ccc19f090217fc2294159892e056422985a30b32105c25185630761178e9968f3287db005c00a8e9e861f0c3c5f04159931e2f440ac84970fc62b7425183ed28b21c8c31245db8dca3ad22d2c1e91309084640b91790421163e79e84f31e65056656e84970bc6267c06980d517ba0d841b781590bb6105c2d284c90b1e1d2a2edc49717ba114c2d18a01082d0fb620b83ed0bb5178e56e899f0bc526de1118f328bb7105c9e284c90b4a0b142ed85370c12120441d8518933f125c314899926b22c142ed84808bc7125c3f180d524ba51742f184529333194c1eb861b001619421f8d25707e208ca4c4c72904161bea213c42724992606111801708c64f9c4578293257623524b7c34d295a2fc2457c4630d35225681f84f3207521961f5929f10ca0a4c8bc92b9051d2236a6b8b268ecb159433f42738eca1c0203ec27300f9006e00d81be838300440df81c1105f086c14988ae8fe7019c4718579093e17544508099030616d23ead0b520ae433c07190108f7733142b4819e8c97567c3ea951287d33cf478b8f011e56005c3dd4373844620ba1aac4f317ce465a168c75127410abe1b9826f8ca609bc1aa864b0ca625c44b7801707d23ddc5e88e5305a23c54af98eff005a09bc1aa82af03d2534c30e8f2926e245fc3f98293051e0c6c4468b9887d3194c4b7898112e222541f449818ca626024c3d3330339260613783550c970fd47a542d192de09bc1aa80d705a2192ca5e496f8ca625ba4b8c90d07ea09bc1aa46878c9a1a1a4b6c7c30d8524b60258cfa921b52f4329892c90eb09e402e426f8ca609ba1e5c6671ebd0b7eab98efc84df0dcc4868e5312e209bc7a582df053a07a45b682c912d909be16f8373053a52c44c08f15121a394c43a831b05be00940158eff1ede09bc19483cb1efa3ca47bb8ced0aea25bc377c4f30ddd26061b9890d1ca6009c4b882df053a260415f81df03c645fa4c0c2df053a4b6c4b8c90d1ca6004c1b9490d921a26047a5490d86e6195c7b28017121a556c4b8498186e6195c7b28017121a25c42098bc11ede0afc01a92da92fb00b477f497192e2525c78a49719e9625b6325896e90eb21d41b9801712dd01fe0ee81df292201fa43ac87526ce25b243ac96f10ea3d2c019864a90eb25b441c881306e6243443a898492df195c7b2496d85be46641b943cb8c9a0c6c194832b1e523e140348be50b5e51243a6814506de17841e58480921b0dcc14e895a87d30abca69864b00660dcc00b87b5110621ac1f4841d0cce3dbc20a8ce517310abe325803306e6005c1578f830f6a227c43594c526f63dba325c90d1efa192c4b78029005e00dc7298eff12da3dbc21980651eee49d4794496f855e3e0c4868f7d09e60dcc00b86671ede25bc1578f83121a3df42798373002e107497c836892df106428d93288c971934325896f12e21ff47294971855e3e0c4868f7d09e63c541b981e90cce3dbc20c841d180a0a4c14e857f1eb125be78a86670a8a3dba486c66704dd22561578f8309da13cc6218f7c855f1b8c4ad426f9e2a0abc7b7407f800a018402d807f04de2e1a42dc22f08c648423aec02f006e3be21d6c3d919ad0cce5d8922b06660eb2062c005067637ec2d780c48de301a431e46ef89be22549fc92608ddb01143284461853a1d7a1d1c64d0c9649f21b9c6590ca63cea1aac6531eb10b36377837305ee0b3217ec96f08be118442d88f5121a0d5439083a305fa1d7437843558dde1bb41aa875c92df1e5c3cc86ec92d30b9c1ee8ccc92c71ec48dd881b063632dc0d9495b8ca60b7e32a8f8285a30b7c1684951802e25363d487b510fa24ee43593b68313182c07a8188922b159c59d414b8712052a0a8c54d02a123461ea926291870c3452c48bf80ca026245ec32b1f9900f6678803d1173194c67348b383ea0772453cf1d00ca3bca446c5752b6921ee80990592a263eca168c6a710f6504c14642a9824e067415482d10519127624e819e910b161c04e883310822b9ca72484d8936067a3e8d54b0fa200b49f9476f802639223b6c76f00661db23b7c76f1f1600a472c476f805e00b43b74835806600bc7c948119c02061c30791bc8fcb0c4c9a647818f0244a42c6911c8f0316242c591228efb0094a58476f804a39d23b6c02d004e397a3b1c36f22b91d7e11188ae8eab54f492688b31762166c0cf4743802639e2397d1fb2a9519c63388de48e5b0c6c373c57517611b9676594571d911b5e22e94208d9f54c43c288bf1761187e30f80d48d9b164c0cf469588c64dbc1f384ed083a1a52359c04507aa4812352c5451a7607e408786358c1e028a317c6dd0d0109ae13582051021188e2b486b28b9b181c712412d825a36122e4c01f0cb21f9a2e3c0210a1635822e2c3b711a1152e2a58914817f175c05f45bfa14e06da283c5111b790d961c283648a0717d43b740978c62025a27cc8850d9d047e2e2811e88d3184423441fb8caa07ea23ec3850d9911562b58b18867b297419e43ef8722140a1bac391159d0dc615d845486d3) (q (ReplayFast.packedGroup 6 0x2c0d0888f00ea0ea422b846b0aca10041e6446b83ca01d400583b10752115c235821f167511ae0f2807500a201142ff852d0b690ea602281a5068a223c0f2807500a217fc2da84e314f6193400388570762068c1a88289091a29dc53a819f07ba14ac86e8667220d01d602281e50762014449d80750c0212342da82c58752067a03ac2c51276245c03a43cd8462282479881a502a7088c7ac4075911e01140d2834514f2002c1d8845714fe0b1454585f50f2a079449d815314521e94003864d0346068453a854d07fe12bc6f4906f21be42cc1e6883310d2469c235924309ce29ec8838801222a0f8427889c323760e1403a8033104911ae22e84ed0ad64f8ca039115220e11ac36642c583ca24ec0a98045034a0d144478a7f14520ec4028800b0342180c35e85b508ae29e427382c50ad629d44cf83ff151e26661188a08927701140d28345111e28a40f283b100a2193400587110c061af435c85b508ae139c162867e9267132c35f48cd945a28c41ee8a2a8f77002c26187ba911f01140d288cc83cb0ec400581e50c3624ca0f2c3b103161e9402281a5068a068c44781e5034606942c5866721c524ce1d8818b0f4a01140d2834520de166488a858b1501062e005818a87631e9402281a5068a0ec449d8999138224cc49489e3053e41ba4f1c4e90ac2014423a4933876227044cc893b0f4a01140d2834512662a042cc8491034a1e944cc89330762270402889e3127601141a28a81092e16624f1c93b034a01141a283b113822a042cc89e302c701440b149e3876227044cc893b0f4a01140d283450c0e13ac4998a81139312842cc49c1808a014430085b6933324ec0228051034a444c4cc83270b6e279a49dc1a3034a278c1d88051008a24ec49486070b6e272249dc0450b7227244cc43b1808a0ec42dc899913fa199c49d4999808a16e40d2834520e227043c08a8092771e9402281a5068a01444998a810b32105c8de842b092d0ec63d28045034a0d1449d84e91332279c1d88a7915021634221906f14ee0c9c1628416876313ac2748561008a01440d28599064e0ec420b49fd8f4a01140d2834503460a7c83049e7834a2e6488949e38cce43824ccc93b133227044e4c7a5008a06941a281a3053e223a4e0c7a5034a0cbc8384999927601140d283451502199c3d281a3034a43842c690609277011402885b70c0617fc193893a931f199c889493b8f4a01140d2834512762b2453f8735158e560c4c7493b8f4a01140d283452b06263c4cc89c112762a224e0c045034a0d143d28999081244643a98a19222d266653c8ab50e6a2aca4c7c04500a228643b8493b88121662499c5870b1a41ca489c6670b31223e33390608f4b01140d28f5c831713a43d284ea82770e4409d818a90f7068c9fe487190e20cac194909c90e344b41979074909b1214a3f47ed926e1174276844723c249ea3dcc51b09064a023cfc93327991d2e267819e8e8b1ee42ce84e888a7114c24ec48d1099123e247849c8d3f134c04a469d88ae116424686cc8ceb01144134629833e15941d4404d84f2133402680b88b4721c444745998b320ca4197911a8b3341bc195908e89cb142c2724543810a0172299c9131ef914c624887450d7e133c20b44978a8614c223fc15f0fb111cea2880d4885f011466b441b88de2c22200c47308da2cec3cf43ed808a2bea1f4c533033d0f9e45c8cf10daa341411482fe861f37242a084ed0d3a13aa156c88310d6111420083e683e3220c49d411d90aa04720b1d453085e10620acc01302c500ee4c783e3092e056401d81f108b601a4251851b0c523da41f48f2083e3125ca04815915960f8c26b84a30bfe16d42e985d915ba125c06a830f019d01fe00a8e3e80772b2c03f83e3094600ec28d95f303e24a24777802d1e0907c624b857508a6125c0ac83e309ae128ca36845d00fe00ec005851b07ae1fb466b8f2a80ff00ec0ac849707c6135c251946d0a362b740008017002a0c747828e4300fe465c27084dd1e5615d4276863b0576114c69280d480ff125c1f1815909ae128ca36851b112e1f7433a8f1d03e201fa01dc49702b20f8c251851b00760ab41f4c58b07d90ab600a94091cad00ee1f1849702b2128c20b841d0a362b74af983e9055a15d42c5845308ba1fb401d841b07ae36d201dcf9b1ff6038c01d8fd0855b0fa424b815907c6128c20b841d0a362b74af983ed055a3e6c0718fd127d200ec7fd441baa364132156c3e302b2125c1eb8417083a4fa46da904d01c6567c89782bf055a0a321f4c3e302b2125caf983e90946114c2ba851b07da138444f87b51e0600b478c43ed865e504465d88990ef645e4ae386c687d30f8c0ac84972be60f5c22e83ed00a2105c20e8cd70836365c19783e888373c0ca8d8f1887db125c1f684170ac6128a1f6c61b07b6125c1eb800b082e128c2648599033e184c34f865087c70f8c24b887b0836116a1f1c5a30e96125c43d89cf131e0f8c2298417083a1174af994090eda4cea1f1c98f092e21ec20b841d08a611742d1874b15ba57cc4cc940907c60fb44e08c7310d252a47be43f1837e11fc1f8487b90f6186c20dc00b083521ee0ac861b00d21d2c25184971392266443d89e30d921afc3878791052227641a149e39e723e047bf8f7d1e4e1d4c111919f0f7d21ee4c7861b00d2) (ReplayFast.packedGroup 6 0x144003864d001606844e18a8115162a140c885f1070a0c9c22e85c1096e04840a88941025a1ccc54482ff0eed0c9e02281a5068a013c4e08a8114ee13040f2927109420c56537844a82a31af454584c70a4a079453a860702a229fa090c04500a21a2c3468777151101ce0278075008a06941a280070c9a0ca418a80731382079454084c3098229d41fb8a77064e04844c880bd09d2305453d4327809e0c5403981e5098a4bf49e386c080e70c54027805100e60e7c246819e80e70c5403a8329008a06941a28051000e19340d185b501862a040cf85490ace15b42b8857314fe29ec53a9243150e13641938121132202ec03987050dd23fcc8b8914321fe0f848db4327862a01d41948045034a0d1497e818707de2a2c06b8502862b013c24d8045034a0d1403a8329009e180454092710c1a181c2258315053e162c7f48c2b11c90c5602792710896002c02281a5068a01d419480070c1e270c3008a810c0e11ac08182bf11ca3fbc2c48fe483cb01440cf84a90ace15c420c41858c020792061c04500a2002c31885b5289101ce52089bb0246294a038c59900ea068c1958314809f223c0278045034a0d1400581a114f2030c22b845b00e228a40c2832703ca11b40398998864f030c005845b00e2047a0f2c04500a216d41cf819e80e7086c8de800b08ae0684266846d099201cc45241858016068448a8567080213341188941141201ce039827480e3002c061845b08ae01140d2834514f2013c0d181a10f86512c50480710d7e0794265891480e3002c02281a5068a001c3ff89c300a2068430183970b6a17441cf8941133e01c413a40c3808a014406185b70d46180c0c281e5864e1c620c2c0c300a201142db811f8c061b1a061c185009e01440f28567018618240cf811f00a2159c4c9819e823f45dc1cb87090c2a0d2a061c04f008a06941a28a8114f2002c0038185138617ec02881a315161b1c1c287c30d7e474448e8923239a203c28a850109d20f3c06180bd0eea29044c889a5023d145606b9177008a06941a2847d00e225042928c6f00a64c0a0f2c18509d61404081844309d6061428081030c9a068c38581e52a16246431741e5809e01140d2834514f229fc2758a81237a03bc1ff8a750ae20144361878f0e950616027851503ca16744088185072204722cec04f25fa03d4079871883cb167407a84ea809f07943a2804f0d8d145602280510c0a16da027c1a3009e14523a2d2fd0a2703f438780fa88871b1c193c1a30f8645dc41186be83cb079402281a5068a0144003800b0a26135c2ce8327035e270c2218a810b6e1a8c3018a7f151603742a886c70d3a140e2818a5e888701140d2834514f2002c2ce80071386110c51480770aea13ac3b587a514be036c3a28801853e3e4a3d2c99d09d51dae53c8a2900ee01147cd80db133a297a221c575001601140d283450b3a001c4e180750c9a068c0d082390d3a297c06d87450886405c8128f9b005e26d41128017206d1d168018f89090a2e64800444380ea01140d283450c9a068c0d0829f203e20d48088225136a005c81843278a2616740f283270c9e1d1434e857509d613a42b08075008a01440d181a506520cac8498fab20d60b2453189bf088612140388a610b3224fc266876a8d3b068c0d2869c8e8b15d403a804503460694194832b21263eac835823f145e2e6424285988c9f01d41948075008a0cac80543278a2616740f281a5064e464c32786a3155e2754038894b0e8a01dc51b47458e8a33cc2e84745a2ee068c3e18075008a06941a281a11046232c1e782bc8d47011402888d88c9f069428984d703ca011402881a309d646f42db85990c061b1c3e191770d7e208c32786670d45193e003800b155a235c55a89730aa2140a193c51303ca011402881a50c9e16dc19385ff0e8a16621a7c34f14691d16289859d03ca01d402281a3034a0ca419590931f5641ac11f8485054e28bc34ec5bb2a15193e289859d03460694275897913aa036c53485bb0e1e0ec22ced1c91c0213aa289c1e50a024bf48fc81848a03112c02285b900ea06941a280070016007454089c308ce11ac2c6858b20861b947f4446b88d616247fa815f209111ae7f7815f208d119e02281a5068a16e4540844b00ea119c805864f1f55119e2338fa50dca4012233c5872006193c7d1401d889601d4022864d034a0ca419583fb20163eac14a801700261c8c749801d1225112e02285b900ea06941a281a31f5a2a04194957a83cb0114028800b08b607942da946d0c061c64022800b03ca51b422d80510b6a181407e8603034606942dd83b1aa161b1a153c0df05920d645bc41e58016116c22b859d03ca0a9c0288007033e133402e81a10996068c45a879313250ea645d8e5883cb014400385010c4901d6022805100160ec40f2807504720ea422584570d861b1c2658603033e144c2da444b875207941d8804500a2002c30083510b6a144c34e43cd8a26067a1d4c3b103ca0ea4225807500a201142ff85b509c608e436184cb0e890ea61d881e500a201142ff85b500ea0f340cf839f0016115c14483a909c6001c235846701a511ae02283b103ca01442ff85b5079a067c471800b08ae0a24003839f06310f36005848d08ad0ea600585650d3a01442ff8565033e08e4225867c80eb0ec402281a5068a)))) (q (q (ReplayFast.packedGroup 6 0x2a2c387870b14fe2a1c06e83750a1206bc16c812d0606065428480d70f32153c3c8878f003a01b402281a5068a0144514872b033e041453c89ab0be606741a4811914ea14142b485b50fe629ec540844b09b2149c11e8d01115904662f983ff026622ac2944105832a142406b8799003a01140d28345093e1adc04289c1150a250454084bf030e152c53a856914f5037602281a5068a032c545870b150e1c3c53f854f003a1e4400580dd04c603f4082809901221adc0298d14820b007402281a5068a002c35e86b914f2024c5428053096227ac08c87ea81bb002c02281a5068a001c4e180cb15161c2c543870f14fe007403682ef061206bc06e8105070228a4096c6bd0d7229e454284b1077504162fb817510161fa43eb40cb803a01b403a8045034a0d1400381a300161dec3ca80a5145209440618a870e2222244e181910bfa0e148e8891f1246489c47a880f08fa035c17682ef06120c1468c81af14820a6c06540c3803a01140d28345014a28a4128806d000e002c394870d04c629fc06b85f50186060c4e183852b21030e3bd801d008a014400580c309d6139c2db856b091e115c49986cc818700746778045034a0d1402881a30b6a2a042bc8a44814b1dec00e8045034a0d14028823907061cac363849f094e27040cf8a810bde474448f88f50e4e01140d28345003a0144253819f000e002c54387110ace02940d740a3808a06941a28a5f14520e0400e806d00ea001c00581a102ea202c40687e9106e090c16081c713d6014c912815b035d01c60d181a50a120e44388872905d9013e028800b01321a3c303819e803b01140d283450186028c02780510512181c00e848d033e159403880a9145101c602281a5068a030c0518051009e181c00e848d033e15941448007001601c40d7810514ea2a1c38986b7150a09740c3410580e201140d28345000e002c06181af009e0144051828914ea156c0968e011386181c00e870f0d3a1c345458a29150e0e0c2fe8303091a47440cf891f0ac223d453d871f0bca1b8c45b81bd1481030e00e8075008a002c0d2832902a2199c30d859881470074027849b025a0074038804f00ea01140d28345000e19340d1800b014606ac0b180c309ae062c273857506a21eec1fb8105035e29fc4e18a7701ba29d42a885f7096a0a7c7ff901b1f1e364411f822b03950a7e096807507be01140d184031f2241048db901c8457173c5e7410580e2028c096864f01be1a741a78075008a0ca408240dd800e002c06e81ae818704b4027807100a20074061819f030a19340d181a5087e1c4435b879105da07961838680830f12ec1dd41858e4e1c5206fc0df06b225da0b1c4a3003904b6038804f030e00740968541018504b6027860700a214d40cf40738a6a03f200ec071009e00740398631278e04b40b180fc825b013c4e0807100e6130c00384c700ba00740d081a30f2622ec0968045034a0d140d18eb31d120a7c756416381f61c346e6412d809e007403984910986131c4e0807100ea01140d283450d3a0614164891314bd01ce00e804f0d76014432680730512181c090c765033d01ce027801d0d7a01c4039860f01fa1a7438c4073809e007435e8162803b01c4027805100e60484225801d025a061e31a80fc825b181c1f484a88243013c022805124e224a449784a8803b0484039804f00e201140d2834500a204b40c381e50c0e12a40cf852b0039079602281a5068a013c0388073024204b40c389290039061e003800b035e058c303860f01bb29fc06e89c282c701442548497165e1c42096c04f138201140d283450c9e28a4540823f1f263e242c68f9a824301cc02789c100e201140d2834500a2001c00581bb25fa1d14402822b09d2112c090864f138628a4540846708d608fc4004121809e270402880730376201411584e9089601c43a28075008a06941a282c902421c3c00e8a5e8243013c306816280e7013c4e0807100ea011426384c300e604843a2812d0e1606143848929054e112a0c2c00700ba01140d283450016193c44981af14ea01044a0412d9b9a013a090c04f098a1b02082c12102a101ce02784c525fa1b02038c07125fa013c307818701ea0fbc38c407180e601c402780510c9a123435d849b033e15c42b9867e80e701c4039804f025a223c02281a5068a01440d18a29085208fc26381850936062c540819f20ce159c2b68104825b01cc0278075008a06941a280511f560cac24d848d030a067c0c58a810ace15b47d2810594fe136453d407180e6013c02281a5068a0144003800b138201c408289c3150228a40c885f107020c847d18fab02e635a42c3857b100e3f949388929025a07941448fa10956131c2628a7510b22504542842101810c860388045034a0d140828a29009e10a411f84c7089649c40f24105809e01140398071064e079426184c1073e24a428d84d7034a193400383f70e4605444e0810500ea0cac1fd832102423eac00b8a37137228b401785c126aa0b24975439f834a0114326800707ee1c8c0a8807511ba0cac1fd81211f56005c5158a2d005e199c3da83dd2a0a1662193c04f008a069419389c882430cac11f8faa80e301cc0278045034a04840968070864f199c0a8c075008a068cabd412d894212440f241218346013c35d80450d7a1f0c4e081a5068a) (q (ReplayFast.packedGroup 6 0x32c263864d01ba1a12080c05124e20b1206ec0510e321c9c0dd40cb80e2193400586850d06032c35d809081971314394801d00a2001c0d281a102fe036a038c00700c201c445d8041083219340d188b5098a032c34280dd01be39ec3338e7481bb1ca40288007034a068430780db86ee067a065c8b5098a010402880b9009e067c35b8c2481871c6442a80de816f02e438c40718082011402881a3034a131c05b83b7077e16ec19f804f030a067a027c01d00161804307814680830144326860700821bdc1458041808219343038051009e159c0cf84c500e219fc047c31323da00e426084c5003a068404781550546011432680a78d621f6c043c0870147193435886931549021e02281a3034a021a047c4c1098a12ac1898053008a001c0d181a50342035437a92130bf20f2434980879f0a3d6477f8f4b0dca3c52038c0510c0e159c0cf801d008a002c05e86cb09c6151c24585b0809f013c020864d000e24ac303801d008a01440d1800b034a0684038819f098a131c02e87930cfe1ca491283b7077e063419f8147010e138c47f40878c9a19fc3948007034a068439286d080e301043038051000e18fc2b2856101a61904186805d12fd013e020864d000e181c02881a3034a06842dd870d060e083433f84c5033e159c18c4041803a011400381a3034a0684020823900e216ec387870d0172030c0438307041a00e40258543009e4a3c2a485610a5a0cf436886e3059623a456f89db15322af41798aa6810f17ac038c60700a2001c0388521010e19e408040878c0e01443268495024101c6303805100e21594443407186ae1ca4326868501461ca402082390c0e0144003864d061a19fc038855c808319340438a2b011e029c05189650196036c020872901b9040635b871281b7181c028864d132e159446d4041808a068c0d281a1244a0edc1df8279067e24e4514804110063a9a065c1a3034a06842dd870d18a2265a05cc105070e098a053c087145601b400e811b000e068c0d28039014e150c03089651372156c05c8a2501960e1c18382ec81730df406d816d0215029e01c808700da181c00e811b00a2159c09e819f1452032c26284c1098e289451c8a2d12721e6c13480a7032e1f4c3de91cd0202053451180bb1315023e33380b8810f02e4333808f0aea021c24180450346069409680a3015222ec75388031c2e127c75640a98346068413680a90e520832072c52b0925023e047801d01ca4a3a051c60700a2028a082c045034a041209ec06d0c0e007408d804500a206942b3819f009e131426084c702fa04f40978a3912720cfc51b898b0c2e0d24319412d80a2001c005808f010e01742b3836c8173125405c4105876a0ef419f40e5808a023c2c140b980a2181c0cf85650c9a02e406ec9df0e2502e602281a50e1a373405c8387067e0ef413140b98196068c0d285bb0e1a030c3038051033e152405c80a9145628f44b28939060612f402088728197069438680c30e1e01b400e811b000e150c030805d251e217c26386a9147a259451f89b90aae0c0ca0f88fd0e41030e30380510c9a159c052cdc3033d028e2b3888681371934393867e803b223c00e40998ae21a12041c4d1133501d61b389a080e3002c262869e803b007402281a5068a01440058071014a1e3c041872b033e01d454286b70132142429a818f0e2901d602281a5068a01c402880a50f1e0074041872b033e10e453d854914be28a41bd806d00ea001c00586c904ba1b0c24f89c1150213a422582c9038e27ac04d8941010a09e44e185f102ea028c4058729061a23d454385e51481026e02281a5068a01c452f8075003a020c36486c3093e0144052878f0e56067c21c89c109d2112c1648a810f3629ec3c8800b0136065c25f8eab0a9614d453f4083808a06941a2801d014a1ae454280c30106250403693dd27ed030e02281a5068a029435e8a79018629fc2f9878f00e21c5452f801d00da0144003800b13860df40728175101a22440998a750ade2bfc0cf40c3808a06941a280a50d7a29e435c8a8509621e6c3c7807114be00740368051000e002c3848a8705ee030c4e18093032217ec1be86ab14ea0bc42ac88f111f6222c40388c5090e05cc220857d0b6e2a02061c045034a0d1405286bd0f1e0074028800b0a1211a4ab585b528da0c5454040a5808a06941a2807114be0074003800b15161c643898795014a0dfc3948a29049209440ce83490186020c0c4808f128206bc53c86bf23aa19e44f589dd05ea24941328d00818701140d283451516029451480710e261c642b28a5f06fe0074036807500a2001c00589c306da12b42fe8087033e474453c8539124651b4407844b05920eba038c01d00da01140d28345000e068c00580cb073a030c54380710e1e222454589c3014a17f451491d104a2247c491880f08fa035c176830929be06ba061c045034a0d1438580c3151501c60658045034a0d1438d871100e21af435b8a2904ba2a12038c71b0e221e44065801d008a06941a281a30016037403882ed01320c1c35c89eb04ce2a1206ec045034a0d1453c871b0e221e3c53f854f0196007403680510016035c08c8a75020a037407e8aff0ae2067a082ca290d86096433d89ea81bb007402281a5068a1ae40418a8504d22502065c045034a0d14003800b0196) (ReplayFast.packedGroup 6 0x2c09f836f0eea03ec0cf8711054a1c1438983050a6a098a07dc0a5014e013c061c5ff0e21028602281a50141029e00e8045001606940a0814706de0cfa052c04f00820074028800b076a0edc05380a5033e0374061871081bb00740058603071a051a061c5ff028e052c36340a5814a014402283b30a221dd2052c0a500a201141d98775076e013c003864d0e0a030c06e80b50371037600e80a70082032e12888be8187158c38883930e29029e020839923f1029602883b5009e00740528181033e15c408b897f0185029602780a5076e0ed4020801d001602f409f814b01350296028804507661dd41da8041003a193400587050176171409f809b871a1b1a042c01d001602ec09f81410c8e17fc081405f808226b2027c725009d015e020801d001605fc049404f80820074022805100161dd43b8836f06c604fc0a28605033e15bc2b2856b09ce16c422b86a101350106027805f000e021402b81a50342010437a80cc80830214084805700a201044ab85f9020d010605285f900810296042810900ae01440834041809e017c02b80410906007402281a3098a130405185e71e96032c07e870d01f5021602880850c0e015c2b2819f0c9a013c003892b0082011405280c9014e1f6c60c85410a310296027805f000e0144042860700ae15940cf84c50e5206940d081ef0da10216027805f00ae010400e8051001603f40bd8131010a5124083408580ae013c02f8041003a03f407f870b02f625ac20c84a9098a2552027c05700a20a2402789ae80bf015c020805f00a215cc303819f098a193408786d30e120294341404f809e02141b0810880bf0104087841900ae15cc02881a3034a068406e805f0dea02ec084819f098a13042fc823101462512084c041003a002c08440dd80ae15cc020801d00a2002c05e80dd033e04260bd86010281037602b804500a2068426284c1014e08c406e80a30de61dc206ec1a31289032e0ae81770fb23bfa053c4c1098a015c022864d0bf21bcc715405f80ae15cc00e8051000e03540aa808500be067a042c041003a01140d2817b009e040c1c3833e80bf014402b801d000e03540aa80450c9a017c38387770e52131426081e70d6101ce4fb89f3126227e44fa81970681017e02b801d000e03540aa84e70ae6010402280510016069402f810305d20cfc02781471bce067a02fc05700a2007400380d502aa01143ba8573008206840bb817b01e604bc0cf8719098a13042fc86bd0462028c039805f03463d2a039c0070c9a490c0228a29119a239a02fc23f1dfd015e0658041010a001c02b806101ba007402f81772985017e020807300bd021606e80a700ae0104637808501f6265c07bc30712fd037602f8057000e03742b3856100ba03dc4bf81019852034a07bc057132d037605386b70e21032e02f80570082193408940a780ae0d4a052c26d0d81017e02b805100be04140278809033d017e02b80510c9a017c30380a4811f0edc1df833e80bf014438884f90375015e02882890986015c0dd871080af0144144804101ae00742a485710ad235e44b580fd00be0c1c02b87110d6e01d63ac89dd003a001c0d281a1019e1b4409886e3011e04244bb897b12f225d403a8926811f1d645628abd15a62b344a78075897e152a02fc041003a0144144857101fa05e46bc85690a92035c02280070c9a06940d0805f060a1c4435b8075033a0af412a80cf0dc64ad409882610fb61a2c27d83010e3e042447c8ad712f501c602281a506ba0cfa02fc5690ae23702020c05100be010414480b9009e26bc388839304c6193435b81e480bf014402082890e321c5430689ae8083023c020871900be023c02081a510be1c4433c86c080bf265c03880c300a2001c326831700be1a0c26394f5033e129c05a408f80e2023c05380c38ae6265a053c04100e2183404780a7076a0144003819f109247b2053c0a70e2a02a61848262814f01442b983170d2e067a047c07100a2023c0dd857313f5023e05480710626011435e801d0c9a002c0d0863f098a13048f6808f076e0e64167813f026a029a047c071062618fc05486bd0c1a010400e81a30016069417687150e56063404780bd027d02a60388313008a1af4306804100a219340d280b9071a0f1c38a86b7067e15cc1b1819f0d5e1304395808680e3010407b80a9098e01c4061838d01b9030e03880b900821c62038c1a301ee01c40d080a904f2083406180cb298503760d181a505da037438a40a981ee030c03880410832007402280070346002c0d2805d015249044bf83b7077e16ec19f804f01ba1cac246818d0aaa051a07bc07100821ca418387148197013c00e804500a2001c00585430241030e32680c31b86010493880510799030e0618071008210640228051000e19340d187290cf2040426084c700ba490407b83bf0d621ddc0518eaf0cce3b4a061c04100e2106402280510c9a068c0d280390152032c39486790202490407b84c1077e16ec358877701461cac061903d0cce408a065c04124e20144326867f098a0f32038c10b019601c4020864d025a1a14394810104c60e3c347412d8196068c0d28071003a1934096410b819602e40d181a500e20074326810b251e04b60be82ed0e521a12085c071019602e4027804500a2042a090c1470217127c2d840cb8082))) (q (ReplayFast.packedGroup 6 0x1ddc05180571ff209d445e8a0880af1934358800b0082115c00e91bd008a015c0a285751eee3dbc2f384851c2d015e32686b1003a013c25580bd026224040394055808200740bc8177009e068c1298992800f013c058800704123292027c057009e017402080510346045408b819f00e21f0c02a8611072a1afc138819c80ab068c02780710f86014402b805d022e067c02f805500de1c62038c05100ae017408b819f00820074005807100ea047c0a0407580a2015c02e81172302067a038c05100ae017408b819f022a00740aa80a700821b1c037c01d008a002c0d280dd0c064a2a02fc04f0082110c02e830900ae007402881a3001606941c982ed022203cc0cf8603028e0504030864880af015402e8057062e1c4438a83930151015e0208055009e0074028800b0e82015c02f819f014e040c0a386030885017e02e864d0ae615c40f6405780ba014432681a3034201842598057033e15cc04c405780c2015c02a874100ba001c0538103010a192406a405780aa1d04020804f00ba007402881a3001615b40cf80bd014e02840a0810300c2180c1d8405580ba010400e804500a2002c2b3819f0c1617fc30481470b061b1a027c05d0082007402280510016013c2b3819f0c1617fc45f80538b06051a027c05d00820074028804f0ae2067c02b8055012d013e02e804f003a0144005807500e21ca42b9819f0bd202840bf8057028e014c3018041003a22fc04d806d0346069438c838f108a0bb41a4836701ae01bc3cb808f0166017c4e28a9d14ea1cd41b2407180ea0174020801d00a2068c0d287150e220c241c982ed19da05dc66d8603033e0444038407580ea02d405c8714816b01d4082804100ba007432688a119b61c4402986b90d0501d6030810500da01740278041003a046c0228051034a15cc0cf85e9018605fc33c88bf07121ae452c833f06920d7c38c80b901ae01bc3cb808f0166017c52189c5153a27b403a8a0a8167010400e811b156a273452589f100ea2842047c01d0236274c5648a51142e27d403ac19102de0e1417c825f262501be0208ab315362b1c02fc54d023101760288007034a068402e87290166017c33c806f0186036a037c05d00be02cc0208679084a1b0a030c045034a023a02fc05d00a2041c059805d0e52010400e804500a2029c02f88bf0186160c35c80bb01fa02da02fc05d0e52029c00380b500c202cc03a804100be09f463788bb00de1c9473640b581660174028856f033e19dc05a80c380820074022800b02fe024c45f85830c06373a05ac05d016619dc02080450346069405a896d067d02d60598041071a20aa059c01d001602cc0a3805d0e52014405a80a7033d02d621f805c81670074059813100ba014430289d7033d02ce028805d01761ca407e80b304c602d43018718816b014402e872906f2067a059c01d0082032c1db805100ba02ec07e8041000e02cc3018393072e067c06f856f0d8619e405a806100de0ea2059c05100ba02ec059838f0e3102ee2ff810c8167010436340a5a7fe227a03ac05d0e520144052856b033e1b8c053801d000e02ec06681550082011400581a5016601d40a340b380a20174052856b033e1ca4053804103460694354860301fa1c640b882ec814f02cc02089a9014e007205dc0c90a2e0282059c5a10039029e0bd818102fe098c08e40a58dc601743948007034a0684368409b83420dac0d6405d809e0144003864d034a068404d805d014a1bfc06986d1060a1c542ff8168814b017404d86a90c461c4202ec64d00ba1a12038c041003a02cc9e088be80bb0074038809b0262013c02080070c9a06940d0805d04f202d445f80a50d521bfc069830d0da102960d280fd10be1c5202ec09b000e017407b897f061a034c35487148137026c00e807102aa013c02880070c9a002c0d281a1028e02943088399033e029c0c68535256a03fc3a0819d0da215a405d887501ed02ee00e809b0016051c05283990c22029c0c68051033e14d4038864d0e820554317819c814f029400e809b0016051c308839900a2067c020807102aa001c4d5819d014e1c5421c85630201029e00e807102aa0104052809b0016051c308839913560674028819f000e19341838305132a034a052c01d0136002c0a38051014a1c44389860b0216067c1838563132d029600e8071009e014400383b5076e06040be8297033e02d4069856906b5026e00e807102aa010402281a5025e04dc03ac33f0b06026a038c04500a2001c0668075033e02840388911071a030a050c01d00162eea03ac007019e03341d08511034a0684339801d0346002c38884390726191c182813f05da0af490480d702ee1f0c0f589531361013e00e804500a2001c005804f014a028407d80a7033e01d409f80bb019a1bf406740bb834606942b38715061203cc176407580a2029407d80a7033e013c022864d06de1dd403a856d01761c1203ac04f00a2029407d80a7033e01143ed8109009e014405280fb014e067c022836f0eea1f6c2a4864d0e0a2c44020801d0346069438a830505da067406b896b01fa1b6436185d100e904262b48bb6814f184430180a681f703ec027871281f703ec052804f02160424388860b0549042e13180f90e21042602280510c9a0ef418287050ee903ee05280a1009e007402280510c9a) (q (ReplayFast.packedGroup 6 0xcc3d8819282ff05ec00b810502fe0604019919124d61ed4241871d113e21ac11b4181a00e40243a9898082ff427484f817d88c6066a0b9c1172139042e79284d70b72042c0b98667011105ce00b81050162199c84684f303362aec22e8e2c81f7226c93d40dd89ae3c947dd80dd20be03ec82883d5016205b682d846303324174a718331088e21fc8d293272ae103ee1ea80b120b6118c0cc810520b9030e07b80c320fe05b406f40c39e4a03dc06180fb20b242640b9909482f70b8c2a28b7d19a2189a0b9c22301ea425c2308753130241ca07dc0c301ee3c9407d814f02e605e63338175a11e422c837822308c203d484641739e4a199c05d908a81f703ec79241718cce423a061c16f0ca6058c061416f87aa02c20b6c53d125250ea085c3d51235041659b82b1149a306416e83a481ef3c8407b8f1b1e4a042c08287310cce36a46d2908b044603d4846816989e60462003c00704ad058e003882682b7001c58f4151800e2cd20a6c007170502fe00380be8297001c55c413d800e49a2040c0070101039e00380e68273001c9714137800e308209ac0070ff904ce00393fc825f001c93e412d800e3282090c00723f9003e003800e823b001c328410582163c9400383d5002e1cc40608651020a047c279811d2a92118c111848329ce114208fc017213651bc804411d89e636cc80380330dde548400187b50b0215dc43088c1113e0bf4617854d09b9046605b822e822f088c07a410b800e005c79286531706199c3c2810b20de0434846829d022b0444089c1cf03aa2db2088c01722fe073496d410d836e20ec32295828217001c3298b830cce1e1450c848317521b549028017021200bc0e781d501fa3e842bf80d904924fc452c4109a4d6570496b410189da13cc0db905c81fb00cc01b900080eb150403a40f781ee03f483f9059212e030c0038f2507aa48140809094820b15143388b7c8207118c0c98869110208bc6398dd7088e13d427b84af0bda470a080cdb11b5e1cc407fd543032503f600380f71e4a2bec07e814f04b63c9406f87310cce005c6d48da5211a51c40c940fda0a6001c57d80fba0b60374231853d18e2554c00a8e8681ef020c04580c281eb118c00b896f09da216c94f875101e70a4c60c40e58446056206fc66720f50376333905481b700c442640d7800e47ca06ac0071395034e0f1821b019f280c3c388b8819b118c3f040cba9ca085c11c821b0079030e33390888177088c2318017017503060038cd681771fec9ad886480c3018420c40b98446327c0f840b790d2064a05ac4ed036d02ce07f81e3195502c60039204815f001c32d8b82815b13b4a8240a98daa0762053c2bf247d028e10d88b8814313cc00b829d28e61be204dc78f175102660038bd8811f178423c408b800e157a043c00707b203a43284085803e1f9a041c007075901d627584e705c63b748ec879e80e7107c1b440718bb216da037c6dd03390186072841680bf004c0f482c916d901762a28d3b0d4a022c0fc40578566080a02ac0070a3d014e029841320a9014e00383ab178207f41758ffd24b2014c82d8f9d20a6494c1fe80550caa1c9461081d90d0a415c26786b90d7612142318cd72b062a7c1ec947908ed01560fe83ab17820bac7fe925900a6414c7ce802d05c241449298239057e417467a831b0662417c3c28bb127461d242ba876300aa41642d49057090a271c3b940558a465314944889700221f74a4780cc80a7001c829865314061b5437d8827087a10cc0ec870b0e1a416482a905d14321944279852327de2adc316851880a300d401580371ffa3a1ca4b904e809f1b8ca714045833e11d4216404188b25124aba403f80224a6a00ec4c11541002e14783870519001e020804f0956002c01c801d0992001a00ec01d0082014c36186bf072e002c056804e803b0104029800b009e10ec26a40078996133410f800700da1afc384803f0182250c4a3801d129100fe005804f087600e42558041152e2ac4561801d8266168c09c4007809e132c00580070082068c00e80410cfa013a00eccf304a5002e02786db0082068c0d086c300161e4c136806d24820ef4394830d009e193433f84d1043e011402881a1045a0bfc3bb80a3183202bc1c5400b809e020c00e803f00aa0104361800b009e1afc1cb804503461f0c0b380510c9a22ec26486b10eee021a02ac1a300821afc3618397007e059c3e1800b009e0114028864d034a22d426486b10eee028c7358ebd1d023ba43728eae807f00fc02788b50992011402080510c9a06840ec86810e520f9c11887710146240201fc06d00821b0c4fc8931018224c44fc804f0c9a068445d84c913de1a4401f82ff12ad0076005804f0c7e47b418b88a88017013c36d800b009e010400e81a30d7e1b0c1cb805502ee094c136805701fe1c241a5403f92c224d401f89e080af013c385834a80ab144c005c00b00a71b6c027400b80ae0154027863100820074022805100161b0c2a0805d19b6133422b85b100a5017602086bf0d86013c384917709f1015e02a810300ae0104027800b0dbe134c04981a32a16013c020899280af01540818309009e010435f870b09f1015606b804f003a05dc0bc80f5021e01541df80610dbe013c020804500a219340d181a503421e0c36182390f26059c45a84c90d62) (ReplayFast.packedGroup 6 0xbc3da888303d6461413786ec83d700bc3d888332a9a3dda0f3c68b04de06861ea86ec80bb017407341758eba04047b687ad0f6a220c8d28f6b18ee46147b88f6f036e13b45d641018cce04040f341738cce431a080c101136605cc0ba81010b5e1f8c5f283d107ae533408e41758cce05cc0808be50b5e1f8c1e881a10fc616bc2418069002e05d2080c10102e6199c1f18f2283430f8c7f041738cce05cc0f34175847e00bc8dd8703045505ce0ba89b302e505d60b981eb2be6199c79141738cce05ca062c069018905ce01d817303d6080c0ba801300d206820bacbe508e200ec54792f71df105ce0b9803b1ebd05ce0f5820d043e0f5c1088be508ba04d430d801704fe39343ae935102b205d4276817314e508ae017823f0f9908460f58210843f07ac10681eb0422031430d8f528423186c79140c587ae0314007420d80d2080e01d8f2283db4414194957e83d7199c08081e780763cd20f2cc370182450a0e6c4ed09b211ca0e3c2dd066e0a420d5c223035506f61eb80b0837306e481941bb85260372080c667020106e609a82e30b8603620d5c57f01b20a4c18d82112361040601d810083430f5c09a8e4c83231e1450341018202004c00b811b1ebe393404c930f11be11c4599418b853a03720bec0291cc905e664481b482eb00a406e87b5053a0b1c883416da22e088c0ba40e5a2b6039476a410187ae10bc08080d701622a3c0c5817d02f205b4883418b951e046c599875d24d505f61eb842f13a24c3c0ac81790d0e3b0a0bcc15900ce05e4163881d0f6a073c8c6417980ce0f5c09a8ed482eb4bdc7e34173836e3dc20b6d55f22690406080803b02da3f842bc88e30baa127c1eb811d0cae194c4c1848082db04dc32b95452266088c244410187ae10bc1f6803b0b52046c1998b32819730dc88b40c38656068203bc81b10661cba027c0d7009d014e1958013031501460609082809f3c8403b8053002e013c02880c307ea040400b9455049e032c929803502e90406080817d0197338c99980cb05ae4b3c0ce4101a90e161499c82e504da07f40ce80cb005600c472d40cb8f6a333427684f304f641dc0c7909e815f161c8c8407780a6013c02880c300ee0fd40578017019605f43d887b5199a13b427988411036005c0808d3705260d34a54909a820352a483a40cb9e4a01dc3c28017290e0bac2c281fd0e2608e433c91d7090606ac74889a70bbd02be1fe84d704961e149499455049e496425c86c70cf213f42538de528f216cc3a383631761022623182ac80ef0fd43c2865317521b5496a824719c606743b4874910ee1aba029c04f00a2135c0618f2500a616e47dd83f500ee417c828834506622a0c099905d14ae21fc41880ca80a7013c0618f2500a601de0b9905a80a7014408080c3009e07dc26b817920ba014c446404f80a2030c792804f002e01dc057816d21160224231819b211a248484785992bc905b679280af018605b402740af8186014403b804f09ae16e479280af01120fd41a2906f0b322a0c0c08133211902be1fa8f1f2a8e02bc7954077809e030c792807707ea05b4837908b08c6088c00b94a92472220415f84470e5a34720c2c31b176105b600b87170322565c0c2802d26d6118c79440778d663c8a027c05109ae030c79290550e2e013c2dc905f1f760fd4828816d07ea414482f83d5068a0cc4ab98f9d1022309c099905d09e6295c968883100ee0862027c0511e4a1acc82d846307aa0f94279905d009e1bb20d7c245266106b601882e6835700ac0d2c41f05cd068e012929a834300940098188832f0a74009877c8323553c8034185aa9e3e9a028c0511e4d05e632987250b7e1d843808bbf275901460bc8051210a414c1ec818520da02c4840875f08c20a4c85290828317009c0c44175805639c2028c17901863c94043805102ea061400b83d91e0a00d44a6818b016242744388188831f0cac0c4418b816241d20bac14f1e4a0f641fa80b102e906269b48187a54246ea028c0c3029e3c9482f905500a206148288331030e524c451418787b22534058905a830b0fd4061417982f23c820c1c29d296105f601a80311f1105e679280c302f23c940a7808703ee005c0b783d90162005c83a817d103621040608dab213505fe33784b882fb422ca1e900682f30f64058817920b5014e02988a282f3053c82a817388c6014c9be8e8682e316549a5416fa8e252a208fc29d2965042e3b4819c820b117445c40cb8662032a07bc3d910f5037e0cf842b00c1030e0618f1c80e3008428591c71b92139c30f853900e1037601489588187035c07b80c31e4a0374829908501be0f5405890810446056474580fda8121ee463840dd818603dc07e80dd1e4a04140b78179002e05cc2c3817f023e05f4085416f82de05c42c3866720de16648468181853a13cc8d5417f802e34ec5be8483083a55ac224887911062184617955d1f5105ce00b9079213e0a74aad900b0a8a31c4ad480a0820b037426b85b91e4a04140458178821721c483a9557200d04161a281050b0e02bc3338599150602c2082c66702de423a07ec0dd002e3c940858173020a05c42c3817f09e6060c62080fd0302522484541838afe0364171829306ba108c38c87130a361c6c1aa417f8cce42320b9c01702f605fc2c38db71b7642748058173213e))))) (q (q (q (ReplayFast.packedGroup 6 0x3dba0dcc6670d6603d40198f0f039e074c17181b881eb16243d8919118aa20cc241845d04cd02d611180f5112902ae014805b02f63b4ca798ed3022e3b52005c667001602d410482610155082605580332afa40e205ac05b015600a40bd8ece81571ed4983889f10d6453c9bd808b22cd016e00c805a8017049c35986530daa02c436280ab207200cc3da886b016a107450181e322fe0a4c005809f097102ae02d8ecf01ba0a4c2bf405b821e0b6c15482090156016a133ccf1249222e2132d30704c90986014826084af1acc12b426581ae44ea131c03324d509860198e7c84bb146c20e8c7c84ab005c7b1407d80fa095400980171dee38fc3f786671df101f633380d704aa005c03e825d002e178c32a8f5f08662df4786826f1ece313441f954c84bb1bb41ea8f5e84ab035c333825504ba3bda12fc2c9262e07a43c4425d80fa095477c83d504ba00a40198e3f046e3bb212ec111053a0304780425ba29a0fb48a742558cce095403e41a9847e00bc88292f7237620840d4811084ab08fc017910525ee46ec4108223035204447af86b31ec906a60d4828103ad08de07394090866293ca61930280fb01f411b823d0ede1fbc3338f52847b005c7a84237820201ec0278237038a08f211bc07d01aa1acc0e5c017079505b63c28d6b176104ae3c28bb1140e15d409541678f0a547c0e5407d8cce01f40b38237020201ec027873102da35d46bb8fc71f9a0f540608fcf0b22035c7e581691f8905b603e8167020201ec027825502da55a42c8912484ab01f40b3823702da55a41ea80c1005e44ac11f80d7221a46ec39686ee80fb199c0b38255020201ec027823702ce1b5432981c5023a1e1406b84b923ae053488382390f86120c0f7911909e6096c22e88b9043601f43b983390dcd096e222918307d507be32987612b0620ec0f784db0d590956329814d07da445211ec33b252a37ec06c87851762281c9d185a70182022cac1880511a1059e03d8101009e37ec94a833b02ce2cdc11e4167838a1acc36a82dd1762475c25c8167188e22e211bc667046d01f60b3807d175233c43c593ee848b107404f4237820201ec02782371f923f7c6fd833b07aa1acc060823c846f08dc080807b009e0914ab494f6848b19543298dfb067608f63c293a2846f040403d804f046e06848894237805e37ec19d8293046e035c313913129f645ec8bf886b0436088c0f180cf229d08de31380d9207108ae095940882d73adc88381e72229052606091368247120c3b9407b8cce01ec080812302d605c411580130052035c1f6895d029208dc11e87b5262e206c42082451f8a31340418fda848b004c0f885a51f9a0a740418ff6847b3e3c4a68f96846f040403d812302d608ac0b881491f92037414e80831fd905264ae83ed01ae004c0148237047a4c5c0a4881b0b4a0a4c147853d17323794298859f0c5108f67c780bb1f2d08ae7ef801300520f64115894d01623f8a0b5c1231c7e048c03d8ef902e205aa115c2ab1fa505261f6895d1fb23e3c01993068247199c091814900f605c4080801700260aac761895d1cf20fb4764823f0fa2120c33a8b99057210520dcc28d05220a4c18d81b3235e0862091c1ed00f6052408081b9045607a401787a7103e08fc09181d709060afc616867484570aac0dc802f04563ad41f6894d1d7908ae01783d9024e0fb4060823f23760c6c0e541b9805e1ea48bc81b907da553488f41b9805e1ea48bc81b903d21e9c40f80dd05260a3415f823f03ad06e61f6954d1db505d63c2895f09710526080807b023605220b5d2c302d614dc0224123805e08fc11591bb024646420a4c3d900d604d203dc175002601ec0a48e69002e3f5c3f793d2829301ec0ba80130202052473382fb002e004c11e8e628293199c0ba807b0202005c0a481e70fde3f7a0a4cfd528c63f4a03dc14902ea004c00b81b900f63b1c11f8329043220c48ca919901323b8a03dc10102ea05240dc801700f60f4c11f8329043220c48ca919929961bb203dc0010236071489c934906522814472821920660afc41686a514ca1f2c30c807a8373199c0a48175002604040dc8245261e3aea122c7ef261e44520dcc013002e046c899910b1d8e0f540dc86cf02be0c6c65387d88293199c0a4423d802209520f3c8df03ce4c620e5c78517621d242eb8778829308f41228175002204040a481cb04ab4d4c0f3893683970f5421785890026005c08d80b1047e09742ed4149802e004406b8589220e08fc19481cb237205248bc943e847b09140ba8013002e040412b83d5085e09540098017221244f4a2b80b10479095e06b913084ab3dac3f78e4e848b04040ba8017002609142c480d70236095412d817b047e09747648e79024e0b4c0e382570fa10976a0486cf0906353212dc0d7002e44d411f8223024e0b4c0e3877304af06742418bda84ab035c00b86b31ebd091606b811b22623b140bd94090d9e40c4241831b08fd08f68a78edb0fde44ea0bac66702e908de9838fea845b1624a20421f896a20a2108c805024108360609166816b30bc1b480b522a105d606b817484074e8c14741eb8cae1bb20f3c4ed0dad05d608081751ec63d847af8ef7005e54d203eca0300fa2eda0bac1750202079c0f58efd1eea559c7be41eb820207ac77d8eff29e6022c78041eb87aa) (q (ReplayFast.packedGroup 6 0x4ebc2b08171009218ac0a88e4d002600a412f803c809704bc063814a808f040403e801d00164ebc4d193c30ac20544335862b008e05c4024811b0cce135c3989107223237a46f5810307da445a023c1710092263c0b880490cce3b3c8a8829d008d012629b80de808f017c31c403d831640fa00ec07d00160194003801d002e178c00e801700fa002c03280e70795007600e803d0096011c333818b1ebe0f540608f66808f040402d804701ca05643598532808f07a4014800b00fa01b408a815900061ed4333829d043a088c3e2895b00c20f54a82812f26d613bc278803f08be0f742c08049008e065496c86b31ab101867b8806f151d016e7ba866703d23dac1ea80a101823de2025ce4b0cce045414e8e4d0116395201ec01d0096002c02d803d1ea1016e75a80dd0cce3b0a025c01d001601f4080804b0cce034c0308f5703d200a46fd929506760a4c15f85a5102a206c40f888103ae08e40b6404b8096199c005805b0052000c3da8861113e3d4c1ea842f01ff4dec7ad405b83d200a4ad28dfa80970424333800b023603fc025805b09e63af408b8ebe81ff046c3988dfb252a0ac40868113125a33fc72980ff1ca9044e6868ed51a2205a4769410d8d663932085c4f3253d04260808e4e80c3453488e833b00c1034e76c8ed11d761acc6fd8ee10526088ca3a40b5894a4934a7e86ec80c34f2c3aa404b8e623424683805b00963af202dc68b0169012e08c8164807b06ec6fd401d8cce01f4005801d00ca039c7af401d80b600f403e800b00ca04d4073804b0202199c00e8a8f1ede118c069401d8cce002c03e801907460194073801d1e1e00ccaad829d00de3dc200ec019074605dc08781f9003a299202dc04b0cce097200ecb110daa184c25c878523ae0b6417f81ef003a1b42025c667007a002c94a804b1bf60a4c03e806502361cc4073805b05623d7c7b68f0f1a963dc401984f30232032c7b7403d801601f4080866700ca039c7b5400b807a002c08482ab00fa002c01e8109002e199c2f18f5f086605c403041098022095457e80e58cce3db201ec0d70cce00f2069c47b0462283a037c6d500dd032e3da886b22f6034c8bf406f836e1d84276918b0d5900f6065814f01960f5401e8101009e01bc00580e51d8e00a408481e52215042635993072281039603e83d50016040402780dd01820394014924d083a1ed40ac933b24aa086c22e88b91ef9039675d81131dc503760dc807c819700f4080804f00de03741ec80cb1d86039488381130291039601483d901624c1c89a40cb87b20304058810b021200a44a880cb01c904260848eb682170f6405880c101763b4c01481e90f0a0ccc2ba91911822258a084c1131da9037601e806f001644cc0058ed103d20404027810b222a1e1406e915513024fb41b940dd80163b44080804f0216445436a80b10ca600a403e81c524d603743da810904360a4c4358483019e0a349fd8c50807b01f4abe8f5f00fa01bc01e957d0202013c005810b02260fb454794990f6e07c4041915a82171e140899157022e04348aa403d80fa55f4037800b00fa00f40bc83ed151e042c0f88f6e82f300f4019911500b640ea085c81d0f6e072201ec1c5007a19d44a6890c807b1ed44358883222a4c1c935954522aa086c36a803d019e1abc12882490416042a037c00b020201bc0bc81812272053c89841818202002c027818104120f5461b87b10d6620cca4d820c83033b3c0f4832906e6096a037c06f020206048848ec522621acc014930722750606080800b00de06040f38209805200cc76c83c11cf9079e03e8101001601bc0c09359249a107435987b510d60da42768347223a4c1c8b04181a2263b3c8a680290cea4c1ca91406f8016040403e957d2226453412d80750446098c81c400b8202013c005806f0302199c0088afd0026079c72641818cce0404027806f0016005c2f194631ebd01be00580170202199c03740f586521ec411288412a71002e06b86670412002c080804f00fa557c13081810226451c89b80f52afa00a47654113986e0a740894181aabe0ca42c4818104ca33bc94e851b0f6a07548d14265a2b61b548eb8aeb0971098619485890cda146c3c287251916468a12bc21b0f550826333800b0202013c03e95592abe05e410483d519de4934060851b083a095c61b8c7d00523b1212bd56b20890826767914f0052056436a8c3704362b6c8a84179820201f4abe8f6a82d70a740bc400b8202013c26b8209002e002c0098f550022095c333816a84af2bf47a842098cce035c080807d009e002c104825d04ae0f54677924d0182146c20e8f510b122c0c9f48e49225600a407a42578b12441c75b82570052118c07a911684bb01f4abe8f5284af387497684ed223206dc08b91168413442488983d5018233bc926825d224102d675b86b31d79002e0058667002e0404027806f016a1f04a3185e2816b035c99740ab84920672037cf6b0f823d82005c101009e01f400580ab01ae01bc01b8029006602d40dcc627094a53f4926406f8b12049c8c8848305a6071c03791d6816b3b0c02d902e8157035c0558265005200cc762805b206102ae333825680170404027807d0016162433381b9041200a401980ab016a022ca3186ef1d0502d626b903d016a55b2104c7b5260e227c63b895b0c4e) (ReplayFast.packedGroup 6 0x53540264097a28a02461959492809b01347ab804d00ca001c048805b1f023db473f818e812305dc1278090809b565c0264095a186403406f8e98809b53540328007009a3d4c0ca824f01220574a2a948d25260afc78585232b250136a6a81410aea0194003809728aa093c949925901220afc0f1815d026201341498283108220e4409809501a226147af40d1a1763a6c92d900e812b016c04a8b6d02890136127934517aa01342d886370ba607940684145a02e07b49b4414180ca001c0a0805b02aa09c4127929324b24d1415f81e316da0a4c14e8f71049601940d78c19033a0d8c1b7814484e3433474d80df201d055613880650496001c0a0805b035e338c0ce8155028a0c6c1ae836318324a4c92c82bf03c60a1c5b68841053a52d43d8427180ca001c0a0805b03da4a4c15f9367050e0c6c0a2815503bb4ccc16b40978c02025a048c065117e024450a81dc84df092c0d78ce304f60672072c32b247e210441e888122f2240c072844884d33cc41348f0684db42e4869901704d3148c91e426591e60f0a0a0c17700ca050467642638b0e48fc0c792c91082102c5714261831e00ac720425f805600d4742425dabf60136033849f049e01344714095806a148c76b404d812a01340ee41a98cbe08a4358414182820d840d44147828e19240a0425b807a433a11bc029253508ae3da822590de220c4358af0803b0f6400e420d80561e9ca3f820b8f8e146c059c2eb0166521a104c54109d5067e28580610c3a00841d5819f086e079431241ff8cc226d20cfc0210b8e10dc21a8061033e1b3429d84e483db00ac01a8e7283532efc19f418b82aa04fa047c6d5011e22e201ec14f1e7206a401e81ed0416062c0a783d502663dfa0f6c14f0a66053c0ac8f4883531f0401e81a9029e0b7c0a781970f3a3dfa0d4c14f0352553c7b141a9829e3df201ec44104fe00f40abc14f1ca1017602e8f5500f7214c02e807b01ea31c4a04851b09063cc400592811eb903d60a78f5680f701742098f4080bb214c00cc7ef007a3cdc01e805d1e4a01ec07a801702ae0f5400c812f1df5055e00591b71ef503d603d803d00ba3c94005913f07aa00640b2812f236e3f5203dc03d08263d1a022cb2d290900f63f7885302ae0174022807b01ea07fc0d483d518e2502428d8483250200f478141a9847e06a479f8ca72b4106a600b81a882af011407a800b02ae55f4778415798e2146ca04848323ee15d411f806d001608dc78382c9030a33d207ac85300f6011407a814f139e3e04195955715e63c4a07ac14f00163ce203dc853008a082403d8f6907aa006409780f5046e3c3207ac32b0dca0604aab407b808a002c4298f32808b01ec20981ed0412082c0d08f4f0b0e0cac02281f91e961fc40cc821b04463d3431d80f4808b082c0d08f4f0656161c21883d5003254c4022813302ae3d34a1f84f322f2240c07292d08417053c7a4420980ba07fe429804e83db104c7a140f5803210c479f8587065654c40228157287e45e443e890329ca112439f823909061dec36340f192fa3c5203dc07b08260abc9848f4307ca13cc27880f501e104562cd8bb081eb0ff400b923b269e206c46982232362085c457829906561d6c334890a81e33cbc3318f4c80f7053c2098f4880bb1fbc03d805d1ea901ee03d80f110a6017408d814f15e61f52078c07b00ba03c203dc11500f6005c19480f5014b07540e98cf480f70454005807b00ba046c89f872318e2146c0459411014a44f208ac07b022a07b400b8c7e83db0174045841321f1045602e841321cd03c642990bc80f71fbc0a7805d223a44e420990f500f6214c867407b829e005c00591652b022bcc821405d8fde55f4429814f00f6045402e87810826518c0a790b721c63f2c00b81fe80bb045403d841328c6046c0a781ed21523ecc86c80f100ba404a0f6c01703da163419682091a7615142419325089221fc3fa9195120a04a48cc88f70e7908261968017029e08247de95571f2908262c68017029e2bb481081ff805e08aa0f6c017029e3fd40f69100822b01ec20994630236053c8a28fd7221643a4078805d206503c6164811480f7518c0a783d518e25024058851b0a8a120c20981ff00f642dc7d990d5202642a4231815f005a0b24078844480f7053c0ff811b00f6005c87e902127560c420ffd0e9001642fa0fcd3091e95003e008800e83d316b434493c2803707fc00d41e784463af20f2c7e523d9023e04786ae839300547274165a9b63d820a1c1651ea102f69e185ad063e02f40a141bb8e864aaa0dcc1491e8506560ca8017002a3a5a0cad0b100263ad208cd301023101fe03f8ef683033bc400b8ef682f305e472e80171cc505e600980151f5d05a677880131c7d059600a8e4882a33a9c00a90dc8297395c00a8f68829300544518e46826b52540274119a6e6428a08ac15f065a1634a5b411385661f22086c65302c504260ce82471165040e45881c281cb120c4f240df804e063a06ec6650ce9034e42088330656085c142821b0fbd031e23193228143120c6694077844601da03ec3fd12e10006000840680eb259c03a406188de0e6a02fc68b055d016e47785e28097130c2e6404984da230a005c1a70015011e32c87a0807b0064097401d8b5a012c9e1400b801601f400e80470cce0f642d693c30096))) (q (ReplayFast.packedGroup 6 0x4260a28131021205a2098c1450026390a084c145002e006408483290312061c0ff8131079e12142ba8e170f5e08e40af8585037506260098017030e06247659457021a3b220c4c2ab030f07dc132826882130c8c00981870026016c72983d70211061ea2b8e54828b061c77781870032051471f4187803206240c3804e83eb4df45e59314832f13cc03941898032061c191803129620a747954187a9420f0a0a0cee3083e450a061c1412975014e76f841f227d00b62428cd28033006479a80191e62053c00c802d007603444428f36805b00640168f3e809b0cac0c3923e803300647a980191df20134048804d0032030c726404d803200b47b9401980323bd401d8019029e00b47ab81f5004a3d7402e876f2b5e3d5200cc04d031200ec00c8e3f00a61c5c7764189809a00b4781404d829e00b401d8019009a062401e80c31db10626016803b009a030c016803b009a0cac00c8189002e52ac38b953b1c81062644287c11d89013600c814f009a062400b95471cae009458e87b510362104a828d3709da0a4c0bc418987aa06240098b1d032e1f048a58077026645220c4c0190f823b320bcc34d1f0d03fe03480e6811701a4003402d805a3cc40168f53011600b40c480ff0f823f14aa786b31f9903fe0c48441029e00b407f817904da553c359912481ff062401687c1088201740ca81fb004a1ed444f886b01fe3d420fdc44103eb0174724418987aa00b401d805d1f923ae4012818929ee4fd20c4c03b03121f04884418980ba3ae400995ea814306dc276865b0daa4ccc0fd95cd077211742ba91e4808b1b549008785097205fc12380a0805b00b40228f34821319749fa402d808a00b477c40f3a40221da077c95112b501c60bf81f519c20422037c335021100b6022806f01ae3db41f6802c80df01c402280d7265e03bc7b58f5f0caa045c7b781b70ec213b40378e4d17820afc07982c280df1954012806e805b3d7c9978a731ede48e4af582eb005a3c3a077d32f1ee23d7c14e84f32496088c54782af032e39345e08ddf057e23b416882c280e3011477c80451e6a0c8c077804503ca01c45e08f6d0b521bc460b925e80e301c40c483ed1ed90626539818904be3dc4012829d22f5097e76886f11d19079632b813681df0c8c02281e50756097c99780ee84bf2f0415f83d72b3a0976157811c81df097414e8ddf1ebe03bc791425da11a07ae03483d709fd0796022932b037a29cc0f28f7083130ca40c4816b22b50626a2b949b1daa2c7441940ef80d20b1a022c14f01de00ec022803d1fd101160228ef082f30f540f5404587aa035c060801902f20f5405882751dee011478040ef829e1f0401d8019031200f413680d11db204c401280ef0f3a57ac8b040ef829e00f400c8ed901de03420c4c7c1007600640c4825d0f3a097c79b802500b63ccc9b5826188c63cea12fce991d3a3a84451846326d61c5c0168e7284bb00ec00c825d00b6009479987b50b1e541212ec0191c8906263e0803b0116006402d8189032e2c741ea807701bd062672595471ca903be0cb91628173117417f4071802e004c76140658042019403880ef031249640f1823d1ea202e4127c2af02c506260328f3081df0aac0104095a9ee058a038c06504ba3d52032c02100ca0f640774065849e494c04a825d0656019401a807100b60622032c021010e019402d826080cb008404380651e210256127925300420254043825f04de01c402d825b00fa058a137d293057e3a1400987b1108201dc97f904b01ee41320f6c0171ed10196010844100c90256127925328aa00841ec81ed00e2016c04a826f016209c2137d45503da09bc4a6802084e3063c86d407184ba0084032c06500e109be12e8f3684db44e401e910a84d3004c72741f780263942072c2230d35008601081f701c9096ea1e80768497005c11194a9247250f4175904280cb0194003421da9520874aa5424382a648e2110c7b100ed0876a52902683cb0a7492541af866a0c7c16b921a82ff1da452440e58042093c9499259268a515425c87850d8e494c0728679094e00246f2906511a2158413786d082ef00ac0aeccc102ab1024a40414180260502098c01700263b12077c24f24b203960bf93f481bf256c9fa40a199c60672036c4ed00e501368b2803d22510086026802104ba013c1fa92931f020afc1978f751eae163414383c3107a22048bc890301422792010d59707ea013412e85b9049e4a4c1a2804f057e037c01080ef0b32326c7b9806d1ea5008601080df04ba01340279293057e0d1412785b901ca51542c58017262a3c2c196806d1935039601080df04ba0134027945501ca04c400b94831e150396098912281bf09740269293057e3eec07290cd01be4312072c25d009a3eec94982bf009e0554a2a80e482ab515413641458786050601587b080430fd4acb8141009a008412e85b904ba013c2c59293057e093c1a2832f193601b47aa8f531ea25154785948307561dba036c32f0b1601b40e283c3296e34743fb91a70702088410e812927c6090c2e595188283013412e804f1eba04c67bd82651ee50086acb804d0042092c94994550e760afc7dd80e5809e039413480de81cb431485a92912021037e07290b28043433482f90c300424a4cafd82eb04d901361fa804c81a3096c85b404dab2e) (q (ReplayFast.packedGroup 6 0x1ce2428031018e442c03991110b0e112498a888311021edc10e40738446531c81393150e5a4eca031ceb51d7a3aec23187e110f22184467822f0d2a13cc75f402b8056020c01580090002006401880631d72442488f911d0446531c81486550e4a5074956917a80c70154015c0010006022400c800300020024724808b1eaa00ac7ab806322560384039902a80c701a403180b705d61e8a05bc06900621884816406381c2018a015c06922224434887910b0ea6088c01594c7204d022e08d80190e62022c8908def1be2442488f80b7033d022e39880190062046c1eb87e317ca120c22e808b083e31cc431886910da104406185231bea37dc89381932249030e061815b2055030ead38c7281171f8c24d85af00d2443411194c724561d8c36540898c3a3d52039c2eb0485018e018912f044600ac9d987372629013616b81db033900aea7d931511aa15d45da80e480130f4c32b93f48003018c004800100060064044802b0c560f6432a80b1009900ae0398e3f1dfa00ac04c80cb1fb901ce039808b1fae045c3c28ff101431b540f7408b80561ec404c80a101150266015841f05ce4df42048850811701dc7ec40739cd2398c05081171cd5018e0008063000618ac07b8655009b143402640638012000400c808900aa399c7f48fd500c613b41a6827b25aa0ad44c34063883e00aca0e836927c23e4c1058862801300040418008809b1c9437f827b074d002600c8001009a01cc031848500620ff4a5092d710661174907808b088204cc3928267001a00241088bb6811700c40c78ee522de031c8a24073803200040268063090a00c437187b529424b5c8c8886b08ba15d4061809900ee3b847188e2f2282107c22f80730b7a036a031c08b00621ed424291910b0e160496b845d113e1b8c4b4920f1c163824766806d206e0834201806309b9022e018848525ae11748c885750116030ea238af906362b92045c0310132121496b87b512d246442c088d5113e5284371805300da022c8c8858125ae01dc7019035041a087c20184dc811701dc764406d8a4603ac9b6806301b5014e3cd87970b2e3812026c0190002000c044804d06463dd2026d4a1108200c43da886b011601b4061865b009a014c89f8369121252c2061cf7b06562c4c9d9406d81165284419881b00620f5c43d86e30312256c0c7806c811700c43da889f01161d840db84ed09be15d4915408ba94220cc40d80310f6a022c0c48f768117235437185af17ca117409b895b0446039442e93b281130264000406d826e45a2016c9bd03ba1c4a000c02d00da000400180190112030c14e83d90116492a06fd22b0bba4d82061c3d91cda00ac0588ff7129a0aac7ed40899fda0a740448fef08c204347f540898b5a0fb47f58185186500b600c811f0032000c036802d006212148c88575238e00c424287b501123d9c112818f1dd50226018866b0cea03bc7b3406d803200040368efb0112030c71f40899cda3fcc01587b501963fec3c280d71fb6022420f8ff705ce120c50c40cb8f5a46942c393d908124642036c0d7003200b40188485030646443da8883088a21ac7b3845f12d2050471a8e3301b616f41b4402d80320004a508841103636ac7bc4001800618740168003003201b400081c51e023bdc77e84f3020a39bc195919910863332000cbe508ba01a40658ef700024bc4734400189e60b1c00095de81972f9422e8e6d26fa3f6a036c02d003201b406580de8167161405982ff16221002065c29d006245eca508223108246641958f691656032c8b74105883e0a740cb84f301c231f443588670a3a210c4649199059a4bfa06fc019005a000c0348f671caa3dfc9be845d083e07d422b8f1709060832036c01900da0a7401883d722f6022e11182af27e901b603683d701bd01b6001802d0b5e01a43458041245500b6045800382121dbc0848f1f02120064001806d1cc200b47e481051f9602647e2937d08c603dc7e6410582ee3982036c003010600640018109005a5274435809900da06ec0a9865b020a01cc27681b7068a16e43c0944122460cbc3ab4105a21208b4885406d82be3ae2016c0550007042400c806d005a3f24730802b02ba3f2c0e287b510d6000c9cb8fc5255e04347e640038f5245e400188131f9e35d46bb816901aa3f32016c06d0212006406b802d030d031e242841f018d00b6a4e94a110de220c43581e503f61214016810515e24442082c48510d6220c437821715e2041210bc8331106088caa5821704720c6c0b641fb83ca5284419881b293a235443580311bde4484884937d00e607ec04a41e5a93a220c75c8eb5090a00b46eb8ec107da3af2079c0f31761067e890911d032e44220c3c06d021200647aa822d1ead054e88f822d224901b60848ef5030e042400c819f03ca01b4724410587da4432036d4a110665274435806d020a1efc7ae41058436054c7a8810526f901b61f6910d00da342a0f2c1bb0031067e0cf8187821200640f281871cc23f3c7e593971f8a00ac09841878212079400c81871ead07ee111945b2a9611940d882f905421bac11d824123a5061e0c3949d10d63d6c0cb8f5083ef107c09841bb806208820c4c2230e5d061e75f8b2b1d6905a6111945b042e08540d882f905420c9412c917482bf08b475d4145890a32f2098d2f9185d) (ReplayFast.packedGroup 6 0x3cd401d8f36809b08fca724043803200b60a78f3480570f642d48d0b005a04b491540198002199c797400f80023cba004c0bb04b9000e146829105260c6c619400187ea000c0008f308007000477880090002000c06b800f1146024400080031e7d0026000800300120062007d0c30656010a001c0190002000c015804d00a2228c999800f009a006400080030056014409a88a280a3020c1f68051009e014e2d6802c80a3020c1f6867500621ed43d688830fea03a4016857529de54bc808404d80560064000800301060fb433a80d7217a1214074900d005a15d42d68449009e243c43f402d8f0a037c274402b80320004001867501ae00c4378863d005600b44519495063900b692f8d0b0ac213b42d4803126a2117422985dd245500aea459053136e0ca402194e08007000406b802b217e273c00c800101ae000c01590cf090a42fc018802d008a435423192d6805b006400080d70006433c24290bf00621ed444180cd21aa194c36a9405232211742ba80f30d6100ae00c800101ae000c015804d11464ccc0288785008a00b40d7874f0aea059479e8261033101465e082bf003200040278f37090a3622026c02b0032000406b8003009a013c0288bc124a64ccc1268785292e0b5c0d780530e9215d42d3836f031a04fc006811d16564c5480a40518062010474e841f0f6a00b44358c2f21a1013601580190002035c001803101c61ed444f878500a20134a4b80412021014639295830e26146c1758c972021013601880411d3a07dc868402b8032000406b8003217a1214015805b2926525c18d900d1762148c470402d8f0a1c94016402ba17a121401887b10f6a20cc4208883028a013c8c8857500a62ec418d833904320a1c11c82bf0d4e0132001c02b1e72000c02888a3292a3c6a028c32300a22cac82e405181c60f5c08e815b16564052015c02b20a6000e2d7806907ae000a015c02b0652010ea49805a805700c40de90c1136e5382008c32902520494142400f8b5a06bc5d840098062063c79f4001800200ac0048180800300ac000800904790006000802b00a2010c00483d9001e018c00881710cea017c32a878503fa2f049998ce326c201aca60813b0179010e028802b002e000400c80430012025c00b806d090a3da42c3844910fe46540538bc080db005c048913e80870064000802b00a200240b2825500861e1496a826500e2013a021c165090a005c7b2823104ca088c027804327ea003496a8a1324a6338ca4b933300de067457b818a80871e145e08ce32666533c03782d7053a010c3a44063812207b2028c3d70056005c008800127ea020415783ab1e42515ca67402b80563bd4028802b001200640318ef707b23bec0b7807d0239018e02883d9016200ac13a924b053a0222028c02b0002006403180511f9601dc7e881eb1f92161c98a807280a3018c036802b0002006403b805101223fd2028c1eb17820afc77d826316563fec02881171ff101de031800100da00ac00c807717824ccc3c2949705ae3e540bf825b1fe101de5e093330f0a525c0d782d70e9e26f42ba8b2b262a3e62037c33900dd018e01580631de901cea4b8f8c80c701b40158001003201cc03b8ff500c63e9203bc13500ee022602a8f0080ef0a742798ddf1b06227c43587b1080a465a039c019000200ac036813500e652547d240739dde0f5c0718b2b0646056c7cc406d8056002477b4063865a524a015c02b07b201b2029c335176100ae000805300c600aa029c05300560064004800100e6013c01887b500ee07f492986530daa280c20e80b9267501de4419109028a442a039c3d700db02c40154063978207f437d830b14064ccc92980b1290e1c2c0068a1915ee4fbc300814680a700ac00480010032014c01894a10f6a20cc43581fd24a649240674041890a0102029d4a1103621046d58f6700a307f4054404180621ed44b49404805701440208019001200ac02980312942206c4208dab12b619d40318485232215d41e7818f22e5018e0c7916880a7014c0dd8031031e4524157867480830104028c009000200640288f5900a700c4af54051a21a088ca50883329720852020c01900120004015804100a200c4a5087b5103621044418dab29621f84149805308c645b44ad818f0e4a338c0fe8bc124a645bc34082731045014e03b914080a344e41259160808300c43da88830082014424289690fc10146af58f76808300c4a508841103636ac3da8883113e234c4198041090a1f848c8858100ee014c03681fd290e40d2020d13b2972552a015c00103d600641eb80092942206c41988411b5600ac1e1920b1e5100ae1e1805080130eac000c0d700b60002001d22b01620102000c0011dea00ac08680011eae0064000800300c63924242841f0359000e00c8063090a00ac00480310002000c8858073015e4442039c01908820ff43c2817f0ca61b540588a1917521b14900809f001a0842031c02b0d16000400180630c3a0252031c00100c601547aa406380320004004802b00c63d447aa80190006000401580691eae107c3458031055e3d6c36a819701c2218c78587c70165018e75a8eb907ae04cc75d8b2b1d7d00ae004801900620004015848500c63924039822b221901ce0048001003200ac72480c71ea1018e242803100c601cc88681a52249)))) (q (q (ReplayFast.packedGroup 6 0x33bc213956b0a360654ad68e768033006402480090096005c01d80750076002c1ea817b0162027c0788f852b5e3dda04fc223260e4bdc0198eec80eb053c1ea8efd1eea00bc9b5809b0239012e02583d502b2088c12e404b809600ec00583d50162035c7258f611eca3da477b94090b0e088c11f81228033002401d8075001201241ea8cef0a36006405880130052002c006815925124c1c58985871f0900660a783d5001a00640ac4075801200ec024800900ea55f404f800b07aa493420e8e4f1cae161c58180b11ca5027eabe84271c9501d6004957d02ad012e0a78e51029e1fbc7b14049801a3cc4004803b001a003cabe804b001a003c4778075005201245268b370f9e1dfa024c00d1e6e053c006804907b60f542c7951d013d01d60068e448097003400784271e6501260068f388013199c7a98009014e199c0258017009200a43ae8e4d0d0e2742024c9d1260e0aba004c6671ed6012c33380a7001201d400b8117014600cc0ea81cf03a63c3c054857f01b20b8c4f48049144d028e0058f7300ee3dba004c04b0cce029c0048f6c80eb002c03a802900661d747268f0f05c6036408789d9014502a678781ab04b901d603a801700163db47b88f731ed613cc07d400987b2002203ac07507b2005c7878033260e0972053c667001a3cd2052c00d009d01de05787b50f62120c441883300ee099a051c2db131a0d0a04fc0b11e75025e3b88e39269501fe01795c880ef11742874069805200cc742401b8cbe0674114801a80c70944055405585aa20bc7d8404d809a18ec1e7806306d65172006cb0d001901361ec801f079e04f40314037805e00a4737400d8b9200dc006866700763db201bc00d006e00ec025c66701ae3d7a01bc00d006e00ec3338f530cce03b4787801f0272029a01bc00d00aa199c006803700763d4a01bc00d0096007c06b866702721964026803b006d013601d8139009a01dc14981c304364ecc00a8e4c809b0cac2cc8069009901de1428841107a45e48dc807f0f6101368af814b0c41011e3d687a906564702006c04d270a0aec331804b003e3ec460c8725069a011c1358507025a2edc682800d0241013632c808500ee3d6c3338077009a3d5c02580d709e63d547ae8f5300ba050c724802901f501de026866700ee3dfc0258f791f0e3dc42c3805d2b72395203bc04d0cce012c03b8f6d1f02017404f807b86560294195936903a246ea03bc04b003e035c0e284f300f6058403b8f731e5a025c02e806d1e32052c3b68f0305924e7204bc4f300ee3dccab584f300ee3c0c017809680ef0cac2c3927b14ae227c418884300ee539204bcf7300ba052ca83407b80963dac7bd805d06560724aab91b71e2255ac77d404d8096035c333804d220e4444884910b00ba161c75a8143046d0136333804d0096007c06b8f5f1ec63da40368f2126fe01ea026c0d71ece012c06b8f611ec63da40268ef68097196433a804a812b15d410440638a1a2c92025c5c90cb2018c025866703424452031c09700c5024602e8eb8810303fc02e406d87aa04ba031c0a30096199c2e48659026e1e14889806301162ea450c823900da120c04a874e80c7018c32c801f222e0204046911900da53cc25c809120dd028e04b804b01ae199c2e49106813f0054728409b88c60aba008d29d270216243fc88430021012e02580978cb20682025c04b01034e1410082bb00c619641a687250a2237941398785033a1c4c174837128be2e42025c04b0116018c32c827f003e1e14046831b010201b425c86dd063e025a025c659026e199c13f804b1fc2453411f8785013628645d4848300da2ec404ac575188e028c3b9404b80c6196400f81c50152025411c806d013e34143c68395071e201413f873101ae1bb45d891d90e261d242ba8c470a36012ca2f8455117213845018a650436225c44c81e31a8a00dc40f91790aa6075c1408212815309fc04d40a785aa081c11a409f8cb208a442582528137018c32c801f0f0a0234040806d097205d436386dd09520c7c30391ff23b1022e0318659003e022c3c68229037e070c10088b0812f47fc38986792779025636a8ba9013633c43c684a9098206a2048c6dd063d022e0458ba8811b1e149d18167038501b60318659003e0e240368049011a06fa045c0630cb2007c12882490452040a044c2931f6102061d982b700d901f633289b4806f00bc01b404d8656161c52b8831009900de01b817c80f75584677407783a248fa039c3db03f1001600281e880e3053c068406f89323d0a036c06307f10196032800080d7110403d4063840a044a028c1a70001008601080008087005c432401189da0042007cef10086003c79c4019923614ca007c00f00323cd41ea80c100323cd4028810100c61f0485e90d102ca00bca95406380a20404031805d0f82016c1ea802f220a1ed4419888300d60c6c8dc406b8f0a00045d8874902da1f0c05f406380a20404000806301ce01ac19d9295022a0644218847480c71f04028810100da018c027406d80a24a5419d87c100b600bc000812a80c700bc09381c705a606740bd87850b121acc36e82030972475c18d8239090652041f992aa80a3006479a80510f823cfc03180fd00b5018e2c3802f220a1ed405788331106120c223845d04ce0984799405f8b0e1fb49a940518032) (q (ReplayFast.packedGroup 6 0x1a47f3846101060122001c001000e093c111805325ed000600080031e8e004c77982ab000e04340a7800521de43ac0188485002e007405590e4800b00040018f4700263bcc08680070556008c00b846303e20c3c00294fb0165008e00082ab1e85000e1558007000204340418f4d00563d3c02a8461000602bc86e4003800e0004086802b1e9e020c7a6805508c218740098ef3002e018c011832f000614fc15f864b1e11007600280952321001e009800f001a0004086801f0066199428594431a5600747a3861d00c2001c03c8625089e11342b884e507e2106c02c853b23d900760008013001e003401980dd1e9e510c22e8665010a3bcc0a7801d005a3d12019c00d00aa1724000800d009a3d34086814f006600146e48541041214bc2e9803f1e8e00ac30e849d00c63d3c1a28329012e1d4c6648cc308123d1201fc00d00023d0c00282090aea3724276800d000230fc00a8046806700340114013802600340a780430016035c0198f5f007e014602f8f728087004c006814f0f6500ce333801380aa0aac009802300022c34037810d029e3d0c7a28f2f015601dc7a3857911c6019c24f859308ba12042668003008601442768f0909ce03e4049401380022c34037810d00263cbc03b816b0065004e002800106520cac009806380023c7202ac001021a3d2a011cf4100030fd4000925900aa07cc032400180460004043800507ea3d42000c087000a04341fa8f5900aa0004043800507ea3bd432c8847026e392403d8f548047008c0004055810e00141fa814f1ea5014601a93068067020c7a6402d8fc22204069401d80fa4282009c01d1e9d001613f8013000a190c0324005800a190c0094005805a001414e814f01063dc2002c083029e3dc4019801300aa0afc0ef81e103c608e40a7805107b24cbc0d98817103245e48ca8fb523323c8c18d832b025e00147b940558066004c0d3814f265e486411182af014500ce009805503c600ca02ac1ff029e015414e8f7080ab004c05c814f07564caca0c8e4c8067496402840138172004c019805500c6014c0a7808f01323c8c39c8ef880c700340a7800f0af216ac82a8053011d01563338033802602e40198b0d021a3cbc03b80551e9e1bc478e94e9294e3d340ff806e80ab01dc7a584611e9a07fc1e7806f0b56529c78e4033829e3d12009c14f00263d1405c803305920034009814f00a61ec4420923f00aa313479a4055801a053c02a800b0106432a02ac14f0106457a029c00d029e00fc06b932f016d004e33380b90106004c1558f4700a601bc7a6803525e60a7405840538652014a009c013008f196433a8f4f00aa391a009c0830172018c58680128073011c7a740138cce00e401a801301620aac08c40b187b202c485587b503e20aac85140138cce3d3401a8013127a30dc029c32b009e3d3c00d80528173058c32c80b90cce09fc05c80651e1102e60a78f0e816f053c06b90ba8167002480c901b0176408a057c27f00123d0a055c27f001202ec7a54069829e01a47e340a98b1202a4939840d251102a620781548143005c2c481a31c8d01fe060807e81330a54004408faab20022045c01501310226329808e80f30f141de82332581018e3338f4680af00ec7a34045888209fc02e8e468083110413f805d26024c2411180452a86010475440459036234c0d881b50d32078c14e86c903b23d32020c881262e1114ac58f088037194c0208045026e006a020c00d00160404050804100e2194c33a81728083194c0a6802f0016003446380370daa1e1425c898902fe018a017c02f01aa194c005800d0cce053485d402f802a00a401b800b001a194c333814d005e047436a8785219612e40bf813104a2091200dc0ab003601e47a4401b815602a406a8f430cbe3d1c02081b900ae03547a1878502fe006c19c874917621d443b085751e9a13cc044889c808301040458ef2815702a406a868b00de3d0c1278f49165600bc7a640a98d6601147a240a380420f649fa40a181aa09fc00489a30676213c0108f430146268c19d884f00424aa47a680c51e8e02a40938dfb252a0c14149809b1e923cbc27980a10ea24e8447680ab103a03248d8821b023a1ac453e8823041e28ca050c74d0e920284356839304ee089a055c9a30676213c01092a91e9a03147a380a31e923cbc04d806f015237ec14988eb11da21a440e8c2f130a46c420e81e30436047435a86b1162e45f43b386e1020d028e4d1833b109e008495480a28153268c19d884f00424aa413f845d0012028e7a68f43004201bc0628f471bf60a4c19d80a30aea1d343a88f4909e632bc9d040a3804201bc7a4819b1e85028635a86af099647d204fc463267e4de458140918e0e0c6cacc407f96563d3203dc015018d01de1118f4a80eb196410393bc80d30fd40258ef28093035c7ed80491f8200340078017006e3fec02fc07b001101263218000806f0034005800e805f1e140504019805e00a40e280492afa0062017c02f007600dc02e803302f63e6a025c27f0011012601d805d2ad601a200cc27f00323aca01fc0171e690026004801900763d540048049003200fc07a80130052002c94d85871eb900fe00c800900760174024800b1d82053c75d80910b0e0034025807f1cc200fc02f819500ee079c97b404b829e00ec02e8ebb001a) (ReplayFast.packedGroup 4 0x4c00a8011003e0f540228c4526d60f9401284f3114e3d346e9929d06520aec3fc81cc802b01ac00a804502a10046002802300d63cbc00f8007002201cc0368e471e82026c00d80271de50046002800700463cbc009801f1e82026c0088f1c804f009401c40238b923cbc00280070b92004c00e80231e8e035c037809f013a241c7a586b31e9e4cd4ad984ed1e9a0ac459b865b0121008e7a385890b0e013c7a792a91bf6006c7a6829300ee01cc085401d80760012009c0011e91001e06b8f4301ae0014003803b1ec1001e0048005088209fc02e800d07aa035c02d805f000e003c05a90c2800f002c7b44005800a029c00280d70396002c3338050800b035c7a180051e8200047a480071e8a004c5958f4d05760d342768b288027001c32c801f02923f0c103807503820c6c1948f4f011a006c78e4007800a3d040008f4501ae001c7a38f491e863cbc0378b2b011602a47a68e471e3a045c3928f4b0df62edc00d81e308763d3c044832b04ad001e0008f4907ae3d1406b8f4300de01fa002c04b1e8a00040028b37149a0dc453382b10096035c7a18f2f002e3d24784834d006a148c98d400581ae012c7a1800100963d147a48f4d01ae17240378b2a800756bc01280271de655ac78440018002199c1278013000200dc003814f0006))) (q (ReplayFast.packedGroup 2 0x5c0058009001a004402f81110f6a0a4c14e80ad02f10046000803d1ee9000e0118f410002000c0038011004600147a48f1d01c63c24ab58ef300763d1c02e80a0800700040038011002e008c00280d71e9202047238f4100763d1c0208f4b0d66000c7a74011800a015c0118f4101ae001400380231e5e) (q (ReplayFast.packedGroup 1 0x3c0388cef249a016c79b8e450a36107402f802919824cec79f80a5005e0982004c00300120014005801103aa074c66c80188023001c00e8003000a) (ReplayFast.packedGroup 0 0x10006190c0104003800a000c025801d00ba003400380d70012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40626 : (runProg 6 (evenMask 217) (s40626,get4 s40626 0) p40626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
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
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h116 h117 h119 h121 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s40626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,Z7298,(R u1 Z3 1)⟩,⟨(R u116 Z1028 116),Z4310,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u51 Z1771 51),Z5214,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2429 112),Z6540,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z330,Z3668,Z7448,Z330⟩,⟨Z1255,Z4534,Z1255,Z1255⟩,⟨(R Z1976 u70 70),Z5467,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6774,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R Z563 u67 67),Z3868,Z7617,(R Z563 u67 67)⟩,⟨(R u32 Z1431 32),Z4760,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2166 74),(R (R Z5956 u6 6) u70 70),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2994 u121 121),(R (R Z6898 u6 6) u70 70),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z766,Z4118,Z766,Z766⟩,⟨(R u32 Z1580 32),Z5042,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2306,Z6134,Z2306,Z2306⟩,⟨(R Z3235 u55 55),(R (R Z7021 u6 6) u70 70),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3505,Z7325,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1100 21),Z4366,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1827,Z5260,Z1827,Z1827⟩,⟨(R u48 Z2464 48),Z6604,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z372,Z3708,Z7490,Z372⟩,⟨Z1325,Z4594,Z1325,Z1325⟩,⟨(R u119 Z2020 119),Z5586,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2774,Z6801,Z2774,Z2774⟩⟩,⟨⟨Z628,Z3884,Z7709,Z628⟩,⟨(R u21 Z1477 21),Z4782,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2202,(R (R Z6029 u6 6) u70 70),Z2202,Z2202⟩,⟨(R (R Z3077 u52 52) u59 59),(R (R Z6936 u6 6) u70 70),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4166,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1631 32),Z5070,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2334,Z6307,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7073,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3560,Z7369,Z159⟩,⟨(R u21 Z1162 21),Z4426,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1871,Z5305,Z1871,Z1871⟩,⟨(R u112 Z2482 112),(R (R Z6715 u6 6) u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u74 Z500 74),Z3760,Z7526,(R u74 Z500 74)⟩,⟨Z1362,Z4670,Z1362,Z1362⟩,⟨(R u112 Z2058 112),Z5727,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6838,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z666 u73 73),Z4006,Z7749,(R Z666 u73 73)⟩,⟨Z1515,Z4907,Z1515,Z1515⟩,⟨(R u123 Z2231 123),(R (R Z6062 u6 6) u70 70),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3134,(R (R Z6960 u6 6) u70 70),Z3134,Z3134⟩⟩,⟨⟨Z933,Z4210,Z933,Z933⟩,⟨(R u96 Z1650 96),Z5122,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2350 48),Z6350,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,Z7104,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3632,Z7412,(R Z191 u67 67)⟩,⟨(R u32 Z1215 32),Z4478,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1929,Z5435,Z1929,Z1929⟩,⟨(R u113 Z2556 113),Z6737,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z529,Z3830,Z7580,Z529⟩,⟨(R u123 Z1401 123),Z4730,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5834,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z2878 116),Z6864,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z736,Z4062,Z7798,Z736⟩,⟨(R u96 Z1548 96),Z4931,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),(R (R Z6092 u6 6) u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3189,(R (R Z6993 u6 6) u70 70),Z3189,Z3189⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4254,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1727,Z5183,Z1727,Z1727⟩,⟨(R u112 Z2388 112),Z6422,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3427,Z7138,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z7304,(R u65 Z23 65)⟩,⟨(R u116 Z1034 116),Z4326,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u51 Z1782 51),Z5224,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2433 112),Z6565,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z340,Z3679,Z7454,Z340⟩,⟨Z1281,Z4546,Z1281,Z1281⟩,⟨(R Z2002 u55 55),Z5479,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u116 Z2680 116),Z6780,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z588 u10 10),Z3872,Z7689,(R Z588 u10 10)⟩,⟨(R u96 Z1445 96),Z4764,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2170,Z5987,Z2170,Z2170⟩,⟨(R u123 Z3031 123),(R (R Z6919 u6 6) u70 70),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z773,Z4130,Z773,Z773⟩,⟨(R u96 Z1600 96),Z5057,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2313,Z6160,Z2313,Z2313⟩,⟨(R u123 Z3250 123),Z7053,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3515,Z7345,(R u1 Z91 1)⟩,⟨Z1134,Z4378,Z1134,Z1134⟩,⟨Z1848,Z5264,Z1848,Z1848⟩,⟨(R u48 Z2469 48),Z6626,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z379 u6 6),Z3719,Z7494,(R Z379 u6 6)⟩,⟨(R u74 Z1336 74),Z4614,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2025,Z5649,Z2025,Z2025⟩,⟨Z2778,Z6808,Z2778,Z2778⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3976,Z7717,(R (R Z643 u5 5) u9 9)⟩,⟨(R u21 Z1483 21),Z4807,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2214 u59 59),(R (R Z6038 u6 6) u70 70),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u123 (R u116 Z3087 116) 123),(R (R Z6941 u6 6) u70 70),(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z894,Z4174,Z894,Z894⟩,⟨(R u32 Z1637 32),Z5083,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2338,Z6315,Z2338,Z2338⟩,⟨Z3321,Z7079,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z165,Z3572,Z7382,Z165⟩,⟨(R u119 Z1184 119),Z4436,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5314,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R (R Z6720 u6 6) u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u74 Z504 74),Z3764,Z7534,(R u74 Z504 74)⟩,⟨Z1374,Z4690,Z1374,Z1374⟩,⟨(R u112 Z2067 112),Z5741,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,Z6843,Z2840,Z2840⟩⟩,⟨⟨Z671,Z4026,Z7762,Z671⟩,⟨Z1519,Z4913,Z1519,Z1519⟩,⟨Z2242,(R (R Z6066 u6 6) u70 70),Z2242,Z2242⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z6964 u6 6) u70 70),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z942,Z4218,Z942,Z942⟩,⟨(R u96 Z1654 96),Z5139,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2360 48),Z6368,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3359,Z7120,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3639,Z7420,(R u65 Z238 65)⟩,⟨(R u32 Z1221 32),Z4494,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1950 u6 6),Z5439,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59),Z6741,(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59),(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59)⟩⟩,⟨⟨(R Z533 u9 9),Z3847,Z7590,(R Z533 u9 9)⟩,⟨(R u123 Z1405 123),Z4735,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5859,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2962,Z6877,Z2962,Z2962⟩⟩,⟨⟨Z740,Z4074,Z7811,Z740⟩,⟨(R u96 Z1558 96),Z4936,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),Z6111,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3193,(R (R Z7000 u6 6) u70 70),Z3193,Z3193⟩⟩,⟨⟨Z992,Z4268,Z992,Z992⟩,⟨(R (R Z1736 u33 33) u50 50),Z5189,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2401,Z6497,Z2401,Z2401⟩,⟨Z3434,Z7145,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3467,Z7312,Z35⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4338,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1787 u33 33),Z5230,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2437 112),Z6572,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3684,Z7465,(R Z347 u67 67)⟩,⟨(R (R Z1306 u73 73) u121 121),Z4562,(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,⟨(R u119 Z2009 119),Z5499,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2750,Z6788,Z2750,Z2750⟩⟩,⟨⟨Z600,Z3876,Z7696,Z600⟩,⟨(R u96 Z1452 96),Z4770,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2178 74),Z5995,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R (R Z6924 u6 6) u70 70),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4146,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z5062,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2319,Z6255,Z2319,Z2319⟩,⟨(R u123 (R u119 Z3255 119) 123),Z7059,(R u123 (R u119 Z3255 119) 123),(R u123 (R u119 Z3255 119) 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3522,Z7354,(R u1 Z101 1)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4394,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1853,Z5272,Z1853,Z1853⟩,⟨(R u112 Z2474 112),Z6635,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z398,Z3733,Z7512,Z398⟩,⟨(R u74 Z1343 74),Z4634,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2038 48),Z5679,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2783 u117 117),Z6815,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z648,Z3986,Z7733,Z648⟩,⟨Z1489,Z4848,Z1489,Z1489⟩,⟨(R u123 Z2223 123),(R (R Z6044 u6 6) u70 70),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3105,(R (R Z6948 u6 6) u70 70),Z3105,Z3105⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4186,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5097,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2342,Z6323,Z2342,Z2342⟩,⟨Z3325,Z7086,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z181,Z3613,Z7400,Z181⟩,⟨(R u119 Z1194 119),Z4446,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1912,Z5417,Z1912,Z1912⟩,⟨(R (R (R (R u113 Z2521 113) u115 115) u117 117) u121 121),(R (R Z6724 u6 6) u70 70),(R (R (R (R u113 Z2521 113) u115 115) u117 117) u121 121),(R (R (R (R u113 Z2521 113) u115 115) u117 117) u121 121)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3813,Z7543,(R u74 (R Z508 u73 73) 74)⟩,⟨Z1389,Z4706,Z1389,Z1389⟩,⟨(R u112 Z2074 112),Z5746,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2865 u52 52) u55 55),Z6849,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R Z695 u6 6),Z4042,Z7773,(R Z695 u6 6)⟩,⟨(R u32 Z1523 32),Z4921,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),(R (R Z6074 u6 6) u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R (R Z6982 u6 6) u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u51 Z954 51),Z4228,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1658 96),Z5143,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2364 48),Z6373,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3388,Z7127,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z309,Z3654,Z7436,Z309⟩,⟨(R u96 Z1236 96),Z4510,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1956,Z5454,Z1956,Z1956⟩,⟨(R u116 Z2668 116),Z6764,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R Z538 u9 9),Z3858,Z7602,(R Z538 u9 9)⟩,⟨(R u32 Z1414 32),Z4740,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2141,Z5870,Z2141,Z2141⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6887 u6 6) u70 70),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z747,Z4086,Z7831,Z747⟩,⟨Z1572,Z4957,Z1572,Z1572⟩,⟨(R u112 Z2286 112),Z6118,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3205,(R (R Z7006 u6 6) u70 70),Z3205,Z3205⟩⟩,⟨⟨Z1018,Z4282,Z1018,Z1018⟩,⟨Z1756,Z5197,Z1756,Z1756⟩,⟨(R u48 Z2405 48),Z6503,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3443,Z7153,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3493,Z7321,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4350,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5247,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2459 48),Z6584,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3701,Z7473,(R Z352 u67 67)⟩,⟨Z1312,Z4578,Z1312,Z1312⟩,⟨Z2016,Z5508,Z2016,Z2016⟩,⟨(R (R Z2757 u50 50) u53 53),Z6796,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z616,Z3880,Z7702,Z616⟩,⟨Z1463,Z4775,Z1463,Z1463⟩,⟨Z2183,Z6004,Z2183,Z2183⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R (R Z6931 u6 6) u70 70),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4154,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z5066,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2329,Z6284,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7065,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3553,Z7362,Z141⟩,⟨Z1148,Z4406,Z1148,Z1148⟩,⟨(R u116 Z1860 116),Z5293,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2478 112),Z6686,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z405 u70 70),Z3741,Z7521,(R Z405 u70 70)⟩,⟨Z1351,Z4654,Z1351,Z1351⟩,⟨(R u48 Z2045 48),Z5706,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2822 119),Z6831,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z658,Z3994,Z7741,Z658⟩,⟨Z1508,Z4903,Z1508,Z1508⟩,⟨(R u123 Z2227 123),(R (R Z6050 u6 6) u70 70),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3121,(R (R Z6952 u6 6) u70 70),Z3121,Z3121⟩⟩,⟨⟨Z922,Z4198,Z922,Z922⟩,⟨(R u96 Z1646 96),Z5105,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2346,Z6346,Z2346,Z2346⟩,⟨Z3331,Z7097,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z187,Z3617,Z7404,Z187⟩,⟨(R u32 Z1206 32),Z4462,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1922 u117 117),Z5431,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6732,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z517,Z3826,Z7551,Z517⟩,⟨(R u123 Z1396 123),Z4718,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2084,Z5788,Z2084,Z2084⟩,⟨(R u119 Z2870 119),Z6856,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u74 Z716 74),Z4052,Z7781,(R u74 Z716 74)⟩,⟨(R u32 Z1534 32),Z4926,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),(R (R Z6083 u6 6) u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3179,(R (R Z6987 u6 6) u70 70),Z3179,Z3179⟩⟩,⟨⟨Z967,Z4238,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2378 112),Z6413,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,Z7132,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z321 u5 5),Z3661,Z7443,(R Z321 u5 5)⟩,⟨(R u96 Z1244 96),Z4522,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z1972 u70 70),Z5459,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u116 Z2672 116),Z6769,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z557,Z3862,Z7609,Z557⟩,⟨(R u32 Z1424 32),Z4754,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2158 u10 10),Z5883,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2989,(R (R Z6892 u6 6) u70 70),Z2989,Z2989⟩⟩,⟨⟨Z762,Z4102,Z762,Z762⟩,⟨(R u32 Z1576 32),Z4996,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2302,Z6128,Z2302,Z2302⟩,⟨Z3210,(R (R Z7013 u6 6) u70 70),Z3210,Z3210⟩⟩,⟨⟨Z1023,Z4298,Z1023,Z1023⟩,⟨Z1762,Z5209,Z1762,Z1762⟩,⟨(R u48 Z2409 48),Z6529,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3449,Z7166,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3456,Z7299,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1029,Z4314,Z1029,Z1029⟩,⟨(R u51 Z1773 51),Z5215,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2430 112),Z6549,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z334,Z3670,Z7450,Z334⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4536,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1977,Z5468,Z1977,Z1977⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6776,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3869,Z7624,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z4761,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2167,Z5958,Z2167,Z2167⟩,⟨(R Z2995 u121 121),(R (R Z6900 u6 6) u70 70),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z768,Z4122,Z768,Z768⟩,⟨(R u32 Z1581 32),Z5053,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,Z6140,Z2310,Z2310⟩,⟨(R (R Z3236 u55 55) u59 59),(R (R Z7028 u6 6) u70 70),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,Z7327,(R u65 Z71 65)⟩,⟨(R u21 Z1102 21),Z4370,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1843 u52 52),Z5261,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2465 48),Z6612,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z374 u6 6),Z3710,Z7491,(R Z374 u6 6)⟩,⟨(R Z1330 u10 10),Z4602,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2021,Z5597,Z2021,Z2021⟩,⟨Z2775,Z6803,Z2775,Z2775⟩⟩,⟨⟨Z634,Z3885,Z7711,Z634⟩,⟨Z1478,Z4800,Z1478,Z1478⟩,⟨Z2204,(R (R Z6030 u6 6) u70 70),Z2204,Z2204⟩,⟨(R Z3078 u52 52),(R (R Z6937 u6 6) u70 70),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4168,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1632 32),Z5071,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2335,Z6308,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7074,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3561,Z7370,Z160⟩,⟨(R Z1173 u55 55),Z4430,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1873,Z5306,Z1873,Z1873⟩,⟨(R u112 Z2483 112),(R (R Z6716 u6 6) u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u74 Z501 74),Z3761,Z7530,(R u74 Z501 74)⟩,⟨Z1363,Z4678,Z1363,Z1363⟩,⟨(R u112 Z2061 112),Z5730,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6839,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z667 u73 73),Z4010,Z7751,(R Z667 u73 73)⟩,⟨(R Z1516 u85 85),Z4910,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u123 Z2232 123),(R (R Z6063 u6 6) u70 70),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3141,(R (R Z6961 u6 6) u70 70),Z3141,Z3141⟩⟩,⟨⟨Z934,Z4212,Z934,Z934⟩,⟨(R u96 Z1651 96),Z5127,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2351 48),Z6352,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,Z7106,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3633,Z7414,(R Z192 u67 67)⟩,⟨(R u32 Z1216 32),Z4482,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1930,Z5436,Z1930,Z1930⟩,⟨(R u113 Z2557 113),Z6738,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z530,Z3831,Z7581,Z530⟩,⟨(R u123 Z1402 123),Z4732,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2110,Z5837,Z2110,Z2110⟩,⟨Z2946,Z6866,Z2946,Z2946⟩⟩,⟨⟨Z737,Z4064,Z7800,Z737⟩,⟨(R u96 Z1549 96),Z4932,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),(R (R Z6098 u6 6) u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3190,(R (R Z6994 u6 6) u70 70),Z3190,Z3190⟩⟩,⟨⟨Z989,Z4258,Z989,Z989⟩,⟨Z1730,Z5184,Z1730,Z1730⟩,⟨(R u112 Z2389 112),Z6430,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3430,Z7140,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,Z7306,(R u65 Z29 65)⟩,⟨(R u116 Z1035 116),Z4330,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1783,Z5225,Z1783,Z1783⟩,⟨(R u112 Z2434 112),Z6567,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z341,Z3680,Z7456,Z341⟩,⟨(R Z1301 u73 73),Z4550,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨Z2004,Z5480,Z2004,Z2004⟩,⟨Z2734,Z6783,Z2734,Z2734⟩⟩,⟨⟨Z590,Z3873,Z7690,Z590⟩,⟨(R u96 Z1446 96),Z4767,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2171 74),Z5992,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u123 Z3032 123),(R (R Z6921 u6 6) u70 70),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z774,Z4134,Z774,Z774⟩,⟨(R u96 Z1601 96),Z5058,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,Z6166,Z2314,Z2314⟩,⟨(R u119 Z3251 119),Z7055,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3517,Z7348,(R u1 Z92 1)⟩,⟨Z1139,Z4382,Z1139,Z1139⟩,⟨(R u116 Z1850 116),Z5265,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2471 48),Z6627,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z385,Z3721,Z7496,Z385⟩,⟨(R u74 Z1339 74),Z4618,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2030,Z5652,Z2030,Z2030⟩,⟨Z2780,Z6809,Z2780,Z2780⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3980,Z7724,(R (R Z644 u5 5) u9 9)⟩,⟨(R u21 Z1484 21),Z4808,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2217,(R (R Z6040 u6 6) u70 70),Z2217,Z2217⟩,⟨(R u116 Z3092 116),(R (R Z6943 u6 6) u70 70),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z895,Z4176,Z895,Z895⟩,⟨(R u32 Z1638 32),Z5089,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2339,Z6316,Z2339,Z2339⟩,⟨Z3322,Z7081,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z178,Z3579,Z7391,Z178⟩,⟨Z1191,Z4438,Z1191,Z1191⟩,⟨Z1899,Z5362,Z1899,Z1899⟩,⟨(R u113 Z2509 113),(R (R Z6721 u6 6) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u74 Z505 74),Z3784,Z7536,(R u74 Z505 74)⟩,⟨Z1381,Z4694,Z1381,Z1381⟩,⟨(R u112 Z2070 112),Z5743,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2861 u52 52) u55 55),Z6845,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4030,Z7767,(R (R Z692 u6 6) u10 10)⟩,⟨(R u32 Z1520 32),Z4915,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),(R (R Z6067 u6 6) u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3155 u117 117),(R (R Z6966 u6 6) u70 70),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z944,Z4220,Z944,Z944⟩,⟨(R u96 Z1655 96),Z5140,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),Z6369,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3384,Z7121,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3641,Z7422,(R (R Z244 u70 70) u85 85)⟩,⟨(R u96 Z1229 96),Z4500,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1951,Z5440,Z1951,Z1951⟩,⟨(R u116 Z2665 116),Z6743,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨(R Z534 u9 9),Z3848,Z7592,(R Z534 u9 9)⟩,⟨(R u123 Z1406 123),Z4736,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5862,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2965,Z6882,Z2965,Z2965⟩⟩,⟨⟨Z742,Z4078,Z7816,Z742⟩,⟨(R u96 Z1559 96),Z4953,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),Z6112,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3201,(R (R Z7001 u6 6) u70 70),Z3201,Z3201⟩⟩,⟨⟨Z1010,Z4270,Z1010,Z1010⟩,⟨(R (R Z1737 u33 33) u50 50),Z5192,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z6499,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3436,Z7147,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3488,Z7313,(R u1 Z38 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4340,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1796,Z5236,Z1796,Z1796⟩,⟨(R u48 Z2456 48),Z6573,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3688,Z7467,(R Z348 u67 67)⟩,⟨Z1307,Z4566,Z1307,Z1307⟩,⟨Z2010,Z5501,Z2010,Z2010⟩,⟨Z2754,Z6792,Z2754,Z2754⟩⟩,⟨⟨Z601,Z3877,Z7697,Z601⟩,⟨(R u96 Z1456 96),Z4771,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2180 74),Z5998,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),(R (R Z6925 u6 6) u70 70),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4148,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z5063,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2326,Z6264,Z2326,Z2326⟩,⟨Z3264,Z7060,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,Z7355,(R u1 Z102 1)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4396,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u116 Z1854 116),Z5280,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2475 112),Z6641,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z401 u70 70),Z3735,Z7513,(R Z401 u70 70)⟩,⟨(R u74 Z1347 74),Z4642,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2039 48),Z5692,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2784 u117 117),Z6817,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z652,Z3988,Z7734,Z652⟩,⟨Z1499,Z4854,Z1499,Z1499⟩,⟨Z2224,(R (R Z6045 u6 6) u70 70),Z2224,Z2224⟩,⟨Z3108,(R (R Z6949 u6 6) u70 70),Z3108,Z3108⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4190,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5098,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2343,Z6329,Z2343,Z2343⟩,⟨Z3326,Z7088,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z184,Z3614,Z7401,Z184⟩,⟨(R Z1195 u85 85),Z4450,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1918 u117 117),Z5418,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z6726 u6 6) u70 70),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3816,Z7545,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u123 Z1390 123),Z4710,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u112 Z2076 112),Z5749,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2866 u52 52),Z6851,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4044,Z7775,(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1531 32),Z4922,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),(R (R Z6076 u6 6) u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3163,(R (R Z6983 u6 6) u70 70),Z3163,Z3163⟩⟩,⟨⟨(R u51 Z955 51),Z4230,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5144,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2375 112),Z6392,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,Z7128,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z310,Z3656,Z7437,Z310⟩,⟨(R u96 Z1238 96),Z4512,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1958,Z5455,Z1958,Z1958⟩,⟨(R u116 Z2669 116),Z6765,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z544,Z3859,Z7604,Z544⟩,⟨(R u32 Z1418 32),Z4745,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2144,Z5871,Z2144,Z2144⟩,⟨Z2984,(R (R Z6888 u6 6) u70 70),Z2984,Z2984⟩⟩,⟨⟨Z748,Z4090,Z7847,Z748⟩,⟨(R u32 Z1573 32),Z4958,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6120,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3206,(R (R Z7008 u6 6) u70 70),Z3206,Z3206⟩⟩,⟨⟨(R u116 Z1019 116),Z4286,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1758,Z5198,Z1758,Z1758⟩,⟨(R u48 Z2406 48),Z6504,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3445,Z7155,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3495,Z7322,(R u65 Z64 65)⟩,⟨Z1095,Z4354,Z1095,Z1095⟩,⟨(R (R Z1817 u67 67) u115 115),Z5253,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),Z6590,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z353,Z3703,Z7480,Z353⟩,⟨Z1314,Z4582,Z1314,Z1314⟩,⟨(R u119 Z2017 119),Z5537,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6797,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z618,Z3881,Z7704,Z618⟩,⟨Z1466,Z4777,Z1466,Z1466⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨Z3052,(R (R Z6932 u6 6) u70 70),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4158,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5067,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2331,Z6290,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7067,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z146,Z3555,Z7363,Z146⟩,⟨(R u21 Z1151 21),Z4408,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u116 Z1863 116),Z5298,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2479 112),Z6705,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u74 Z497 74),Z3756,Z7522,(R u74 Z497 74)⟩,⟨(R u74 Z1353 74),Z4656,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2047 48),Z5707,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2823 119),Z6832,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z659,Z3998,Z7743,Z659⟩,⟨Z1511,Z4904,Z1511,Z1511⟩,⟨Z2228,(R (R Z6052 u6 6) u70 70),Z2228,Z2228⟩,⟨(R Z3128 u57 57),(R (R Z6954 u6 6) u70 70),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z927,Z4202,Z927,Z927⟩,⟨(R u96 Z1647 96),Z5110,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2347,Z6347,Z2347,Z2347⟩,⟨Z3333,Z7099,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3618,Z7406,(R Z188 u67 67)⟩,⟨(R u32 Z1209 32),Z4466,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1923 u117 117),Z5432,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u113 Z2553 113),Z6733,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z518,Z3827,Z7560,Z518⟩,⟨Z1398,Z4720,Z1398,Z1398⟩,⟨(R (R Z2105 u9 9) u33 33),Z5813,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6858,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R Z721 u70 70),Z4054,Z7788,(R Z721 u70 70)⟩,⟨(R u32 Z1535 32),Z4927,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),(R (R Z6084 u6 6) u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3181,(R (R Z6989 u6 6) u70 70),Z3181,Z3181⟩⟩,⟨⟨(R Z984 u115 115),Z4242,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1712,Z5152,Z1712,Z1712⟩,⟨(R u112 Z2385 112),Z6414,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,Z7134,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3663,Z7444,(R Z326 u5 5)⟩,⟨(R u96 Z1245 96),Z4526,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z1973 u70 70),Z5460,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u116 Z2673 116),Z6770,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3863,Z7611,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1425 32),Z4757,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2159 u10 10),(R (R Z5953 u6 6) u70 70),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2990,(R (R Z6893 u6 6) u70 70),Z2990,Z2990⟩⟩,⟨⟨Z763,Z4106,Z763,Z763⟩,⟨(R u32 Z1577 32),Z5001,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2303,Z6129,Z2303,Z2303⟩,⟨Z3211,(R (R Z7015 u6 6) u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u116 Z1024 116),Z4300,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1763,Z5211,Z1763,Z1763⟩,⟨(R u48 Z2410 48),Z6532,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3451,Z7171,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7300,(R u65 Z20 65)⟩,⟨(R u116 Z1030 116),Z4318,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1774,Z5217,Z1774,Z1774⟩,⟨(R u112 Z2431 112),Z6551,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z335,Z3672,Z7452,Z335⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4538,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1990,Z5469,Z1990,Z1990⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6778,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z565,Z3870,Z7631,Z565⟩,⟨(R u96 Z1440 96),Z4762,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2168,Z5976,Z2168,Z2168⟩,⟨(R Z2996 u121 121),(R (R Z6917 u6 6) u70 70),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z771,Z4124,Z771,Z771⟩,⟨(R u32 Z1582 32),Z5055,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,Z6144,Z2311,Z2311⟩,⟨(R u123 (R u119 Z3248 119) 123),(R (R Z7030 u6 6) u70 70),(R u123 (R u119 Z3248 119) 123),(R u123 (R u119 Z3248 119) 123)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3512,Z7331,(R u1 Z89 1)⟩,⟨Z1108,Z4374,Z1108,Z1108⟩,⟨(R Z1844 u52 52),Z5262,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2466 48),Z6620,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z377 u6 6),Z3716,Z7492,(R Z377 u6 6)⟩,⟨(R Z1333 u10 10),Z4606,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u119 Z2022 119),Z5603,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2776,Z6805,Z2776,Z2776⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3886,Z7713,(R (R Z639 u5 5) u9 9)⟩,⟨(R u21 Z1480 21),Z4802,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2210 u59 59),(R (R Z6032 u6 6) u70 70),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u123 (R u116 Z3080 116) 123),(R (R Z6938 u6 6) u70 70),(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4170,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1634 32),Z5072,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2336,Z6313,Z2336,Z2336⟩,⟨Z3317,Z7075,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z161,Z3564,Z7374,Z161⟩,⟨Z1180,Z4432,Z1180,Z1180⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5309,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2484 112),(R (R Z6717 u6 6) u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u74 Z502 74),Z3762,Z7531,(R u74 Z502 74)⟩,⟨Z1371,Z4682,Z1371,Z1371⟩,⟨(R u112 Z2064 112),Z5733,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6840,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R Z669 u73 73),Z4014,Z7753,(R Z669 u73 73)⟩,⟨(R Z1517 u85 85),Z4911,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u123 Z2235 123),(R (R Z6064 u6 6) u70 70),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3147,(R (R Z6962 u6 6) u70 70),Z3147,Z3147⟩⟩,⟨⟨Z936,Z4214,Z936,Z936⟩,⟨(R u96 Z1652 96),Z5133,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2352 48),Z6357,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3351,Z7118,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3635,Z7415,(R u65 Z231 65)⟩,⟨(R u32 Z1218 32),Z4484,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1936,Z5437,Z1936,Z1936⟩,⟨(R u113 Z2558 113),Z6739,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z531,Z3832,Z7583,Z531⟩,⟨Z1403,Z4733,Z1403,Z1403⟩,⟨(R Z2131 u73 73),Z5849,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2958,Z6868,Z2958,Z2958⟩⟩,⟨⟨Z738,Z4066,Z7802,Z738⟩,⟨(R u96 Z1556 96),Z4933,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),(R (R Z6100 u6 6) u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3191,(R (R Z6996 u6 6) u70 70),Z3191,Z3191⟩⟩,⟨⟨Z990,Z4262,Z990,Z990⟩,⟨(R (R Z1733 u33 33) u50 50),Z5185,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2390 112),Z6432,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3432,Z7142,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3464,Z7310,(R u65 Z30 65)⟩,⟨Z1036,Z4334,Z1036,Z1036⟩,⟨(R u51 Z1784 51),Z5226,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2435 112),Z6569,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z342,Z3682,Z7458,Z342⟩,⟨(R (R Z1304 u73 73) u121 121),Z4554,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,⟨(R u119 Z2006 119),Z5482,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2748,Z6784,Z2748,Z2748⟩⟩,⟨⟨(R Z591 u10 10),Z3874,Z7692,(R Z591 u10 10)⟩,⟨(R u96 Z1450 96),Z4768,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2172 74),Z5993,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u123 Z3035 123),(R (R Z6922 u6 6) u70 70),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z775,Z4138,Z775,Z775⟩,⟨(R u96 Z1602 96),Z5059,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2315,Z6237,Z2315,Z2315⟩,⟨(R u119 Z3252 119),Z7057,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3519,Z7350,(R u1 Z99 1)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4386,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1851,Z5266,Z1851,Z1851⟩,⟨(R u112 Z2472 112),Z6628,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z386,Z3724,Z7498,Z386⟩,⟨(R u74 Z1341 74),Z4626,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2032 48),Z5658,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2781 u117 117),Z6810,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z646,Z3982,Z7726,Z646⟩,⟨Z1485,Z4809,Z1485,Z1485⟩,⟨(R u123 Z2218 123),(R (R Z6041 u6 6) u70 70),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u116 Z3093 116),(R (R Z6945 u6 6) u70 70),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z897,Z4178,Z897,Z897⟩,⟨(R u32 Z1639 32),Z5091,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2340,Z6320,Z2340,Z2340⟩,⟨Z3323,Z7082,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z179,Z3589,Z7396,Z179⟩,⟨(R u119 Z1192 119),Z4442,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1901,Z5368,Z1901,Z1901⟩,⟨(R u113 Z2510 113),(R (R Z6722 u6 6) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3787,Z7538,(R u74 (R Z506 u73 73) 74)⟩,⟨(R Z1385 u59 59),Z4698,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u112 Z2071 112),Z5744,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2862 u52 52) u55 55),Z6847,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4032,Z7769,(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1521 32),Z4916,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2247 48),(R (R Z6068 u6 6) u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z6968 u6 6) u70 70),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u51 Z945 51),Z4222,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1656 96),Z5141,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2362 48),Z6370,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3385,Z7123,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z300,Z3644,Z7434,Z300⟩,⟨(R u96 Z1232 96),Z4502,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1953,Z5442,Z1953,Z1953⟩,⟨(R u116 Z2666 116),Z6745,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R Z536 u9 9),Z3849,Z7597,(R Z536 u9 9)⟩,⟨Z1407,Z4737,Z1407,Z1407⟩,⟨Z2136,Z5864,Z2136,Z2136⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6885 u6 6) u70 70),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z745,Z4080,Z7824,Z745⟩,⟨(R u96 Z1560 96),Z4955,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),Z6113,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3202,(R (R Z7002 u6 6) u70 70),Z3202,Z3202⟩⟩,⟨⟨(R Z1014 u52 52),Z4274,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1749,Z5193,Z1749,Z1749⟩,⟨(R u48 Z2403 48),Z6500,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,Z7149,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3489,Z7317,(R u1 Z39 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4342,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1812 u115 115),Z5237,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2457 48),Z6574,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3697,Z7469,(R Z349 u67 67)⟩,⟨Z1309,Z4570,Z1309,Z1309⟩,⟨(R u119 Z2013 119),Z5503,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6793,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z605 74),Z3878,Z7698,(R u74 Z605 74)⟩,⟨(R u96 Z1457 96),Z4773,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2181 74),Z6000,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R (R Z6927 u6 6) u70 70),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4150,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5064,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2327,Z6274,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7061,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3525,Z7357,(R u1 Z103 1)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4398,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u116 Z1856 116),Z5286,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2476 112),Z6643,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z403 u70 70),Z3737,Z7514,(R Z403 u70 70)⟩,⟨(R u74 Z1349 74),Z4646,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2041 48),Z5693,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2785 u117 117),Z6829,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z653,Z3990,Z7736,Z653⟩,⟨Z1502,Z4877,Z1502,Z1502⟩,⟨(R u123 Z2225 123),(R (R Z6046 u6 6) u70 70),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3109,(R (R Z6950 u6 6) u70 70),Z3109,Z3109⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4194,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5100,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2344,Z6340,Z2344,Z2344⟩,⟨Z3327,Z7092,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z185,Z3615,Z7402,Z185⟩,⟨Z1201,Z4454,Z1201,Z1201⟩,⟨Z1919,Z5420,Z1919,Z1919⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z6728 u6 6) u70 70),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3817,Z7547,(R u74 (R Z510 u73 73) 74)⟩,⟨Z1394,Z4714,Z1394,Z1394⟩,⟨Z2079,Z5752,Z2079,Z2079⟩,⟨(R u119 (R u116 Z2867 116) 119),Z6853,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R u74 Z703 74),Z4046,Z7777,(R u74 Z703 74)⟩,⟨(R u32 Z1532 32),Z4923,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),(R (R Z6081 u6 6) u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3167,(R (R Z6984 u6 6) u70 70),Z3167,Z3167⟩⟩,⟨⟨(R u51 Z956 51),Z4234,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5145,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2376 112),Z6409,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,Z7129,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z318,Z3658,Z7439,Z318⟩,⟨(R u96 Z1241 96),Z4514,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1967,Z5457,Z1967,Z1967⟩,⟨(R u116 Z2670 116),Z6766,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z545,Z3860,Z7605,Z545⟩,⟨(R u32 Z1419 32),Z4751,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2150,Z5872,Z2150,Z2150⟩,⟨Z2985,(R (R Z6890 u6 6) u70 70),Z2985,Z2985⟩⟩,⟨⟨Z749,Z4094,Z749,Z749⟩,⟨(R u32 Z1574 32),Z4960,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6125,Z2295,Z2295⟩,⟨Z3207,(R (R Z7009 u6 6) u70 70),Z3207,Z3207⟩⟩,⟨⟨Z1021,Z4290,Z1021,Z1021⟩,⟨Z1760,Z5203,Z1760,Z1760⟩,⟨(R u48 Z2407 48),Z6505,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3446,Z7157,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3496,Z7323,(R u65 Z65 65)⟩,⟨(R u21 Z1096 21),Z4358,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1818,Z5258,Z1818,Z1818⟩,⟨(R u48 Z2461 48),Z6600,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z359,Z3704,Z7482,Z359⟩,⟨Z1316,Z4586,Z1316,Z1316⟩,⟨Z2018,Z5540,Z2018,Z2018⟩,⟨Z2771,Z6798,Z2771,Z2771⟩⟩,⟨⟨Z621,Z3882,Z7705,Z621⟩,⟨Z1472,Z4779,Z1472,Z1472⟩,⟨Z2191,Z6020,Z2191,Z2191⟩,⟨(R (R Z3073 u52 52) u59 59),(R (R Z6933 u6 6) u70 70),(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4160,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z5068,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2332,Z6293,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7068,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z152,Z3557,Z7365,Z152⟩,⟨(R u21 Z1159 21),Z4410,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u116 Z1864 116),Z5303,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2480 112),Z6707,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u74 Z498 74),Z3758,Z7523,(R u74 Z498 74)⟩,⟨Z1355,Z4662,Z1355,Z1355⟩,⟨(R u48 Z2048 48),Z5712,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2833 119),Z6834,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z660,Z4000,Z7745,Z660⟩,⟨(R Z1513 u85 85),Z4905,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u123 Z2229 123),(R (R Z6058 u6 6) u70 70),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6956 u6 6) u70 70),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z930,Z4204,Z930,Z930⟩,⟨(R u96 Z1648 96),Z5111,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2348,Z6348,Z2348,Z2348⟩,⟨Z3335,Z7100,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3619,Z7408,(R Z189 u67 67)⟩,⟨(R u32 Z1210 32),Z4468,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1924,Z5433,Z1924,Z1924⟩,⟨(R u113 Z2554 113),Z6734,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z519,Z3828,Z7578,Z519⟩,⟨(R u123 Z1399 123),Z4722,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5815,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z6860,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z724,Z4056,Z7790,Z724⟩,⟨(R u96 Z1546 96),Z4928,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R (R Z6089 u6 6) u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,(R (R Z6991 u6 6) u70 70),Z3182,Z3182⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4246,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1723,Z5160,Z1723,Z1723⟩,⟨(R u112 Z2386 112),Z6418,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,Z7136,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z328,Z3665,Z7445,Z328⟩,⟨(R u96 Z1247 96),Z4528,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z1974 u70 70),Z5461,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u116 Z2674 116),Z6771,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3864,Z7613,(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z4758,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2162 u10 10),(R (R Z5954 u6 6) u70 70),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2991,(R (R Z6894 u6 6) u70 70),Z2991,Z2991⟩⟩,⟨⟨Z764,Z4110,Z764,Z764⟩,⟨(R u32 Z1578 32),Z5007,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2304,Z6132,Z2304,Z2304⟩,⟨(R (R Z3233 u55 55) u59 59),(R (R Z7017 u6 6) u70 70),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨(R u116 Z1025 116),Z4302,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1765,Z5212,Z1765,Z1765⟩,⟨(R u48 Z2411 48),Z6536,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,Z7293,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7302,(R u65 Z22 65)⟩,⟨(R u116 Z1031 116),Z4320,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u51 Z1775 51),Z5218,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2432 112),Z6552,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z336,Z3675,Z7453,Z336⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4542,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2001 u55 55),Z5470,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6779,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R Z586 u10 10),Z3871,Z7688,(R Z586 u10 10)⟩,⟨(R u96 Z1444 96),Z4763,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2169 74),Z5985,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z2997 u121 121),(R (R Z6918 u6 6) u70 70),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z772,Z4126,Z772,Z772⟩,⟨(R u96 Z1599 96),Z5056,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,Z6152,Z2312,Z2312⟩,⟨(R u123 Z3249 123),(R (R Z7035 u6 6) u70 70),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3514,Z7343,(R u1 Z90 1)⟩,⟨Z1113,Z4376,Z1113,Z1113⟩,⟨(R u116 Z1847 116),Z5263,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2467 48),Z6625,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z378,Z3718,Z7493,Z378⟩,⟨Z1335,Z4610,Z1335,Z1335⟩,⟨(R u119 Z2023 119),Z5624,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2777,Z6807,Z2777,Z2777⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3974,Z7715,(R (R Z640 u5 5) u9 9)⟩,⟨(R u21 Z1481 21),Z4803,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R Z2212 u59 59),(R (R Z6037 u6 6) u70 70),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u123 (R u116 Z3086 116) 123),(R (R Z6939 u6 6) u70 70),(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨Z883,Z4172,Z883,Z883⟩,⟨(R u32 Z1636 32),Z5077,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2337,Z6314,Z2337,Z2337⟩,⟨Z3319,Z7077,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,Z3566,Z7376,Z164⟩,⟨(R u119 Z1181 119),Z4434,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5312,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),(R (R Z6718 u6 6) u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u74 Z503 74),Z3763,Z7532,(R u74 Z503 74)⟩,⟨Z1372,Z4686,Z1372,Z1372⟩,⟨(R u112 Z2065 112),Z5738,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6841,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z670 u73 73),Z4018,Z7760,(R Z670 u73 73)⟩,⟨(R Z1518 u85 85),Z4912,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2237,(R (R Z6065 u6 6) u70 70),Z2237,Z2237⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z6963 u6 6) u70 70),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z941,Z4216,Z941,Z941⟩,⟨(R u96 Z1653 96),Z5138,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2359 48),Z6364,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3352,Z7119,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3637,Z7416,(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z4490,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1948 u6 6),Z5438,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6740,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z532,Z3842,Z7589,Z532⟩,⟨(R u123 Z1404 123),Z4734,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5852,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2959,Z6875,Z2959,Z2959⟩⟩,⟨⟨Z739,Z4068,Z7809,Z739⟩,⟨(R u96 Z1557 96),Z4935,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),Z6108,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3192,(R (R Z6998 u6 6) u70 70),Z3192,Z3192⟩⟩,⟨⟨Z991,Z4266,Z991,Z991⟩,⟨(R (R Z1735 u33 33) u50 50),Z5186,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2399,Z6446,Z2399,Z2399⟩,⟨Z3433,Z7144,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3465,Z7311,(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u21 Z1044 21),Z4336,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u51 Z1785 51),Z5228,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2436 112),Z6570,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z346,Z3683,Z7460,Z346⟩,⟨(R (R Z1305 u73 73) u121 121),Z4556,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,⟨Z2007,Z5483,Z2007,Z2007⟩,⟨Z2749,Z6785,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z593 74),Z3875,Z7694,(R u74 Z593 74)⟩,⟨(R u96 Z1451 96),Z4769,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2177 74),Z5994,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u123 Z3044 123),(R (R Z6923 u6 6) u70 70),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z777,Z4142,Z777,Z777⟩,⟨(R u96 Z1603 96),Z5060,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2318,Z6252,Z2318,Z2318⟩,⟨(R u123 (R u119 Z3254 119) 123),Z7058,(R u123 (R u119 Z3254 119) 123),(R u123 (R u119 Z3254 119) 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,Z7353,(R u1 Z100 1)⟩,⟨(R Z1143 u85 85),Z4390,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u116 Z1852 116),Z5267,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2473 112),Z6633,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z389,Z3725,Z7500,Z389⟩,⟨Z1342,Z4630,Z1342,Z1342⟩,⟨(R u48 Z2035 48),Z5671,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2782 u117 117),Z6813,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z647,Z3984,Z7731,Z647⟩,⟨(R u21 Z1486 21),Z4810,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2219,(R (R Z6042 u6 6) u70 70),Z2219,Z2219⟩,⟨Z3094,(R (R Z6946 u6 6) u70 70),Z3094,Z3094⟩⟩,⟨⟨Z900,Z4182,Z900,Z900⟩,⟨(R u32 Z1640 32),Z5092,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2341,Z6321,Z2341,Z2341⟩,⟨Z3324,Z7085,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z180,Z3595,Z7398,Z180⟩,⟨(R u119 Z1193 119),Z4444,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1906,Z5414,Z1906,Z1906⟩,⟨(R u113 Z2520 113),(R (R Z6723 u6 6) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3810,Z7539,(R u74 (R Z507 u73 73) 74)⟩,⟨Z1388,Z4702,Z1388,Z1388⟩,⟨(R u112 Z2073 112),Z5745,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2864 u55 55),Z6848,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z694 u10 10),Z4038,Z7771,(R Z694 u10 10)⟩,⟨(R u32 Z1522 32),Z4917,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2248 48),(R (R Z6070 u6 6) u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z6970 u6 6) u70 70),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u51 Z946 51),Z4226,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u96 Z1657 96),Z5142,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2363 48),Z6372,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3386,Z7125,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z308,Z3651,Z7435,Z308⟩,⟨(R u96 Z1235 96),Z4506,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1955,Z5453,Z1955,Z1955⟩,⟨(R u116 Z2667 116),Z6747,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z537,Z3854,Z7600,Z537⟩,⟨Z1413,Z4738,Z1413,Z1413⟩,⟨Z2138,Z5865,Z2138,Z2138⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6886 u6 6) u70 70),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z746,Z4082,Z7826,Z746⟩,⟨(R u96 Z1561 96),Z4956,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),Z6116,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3203,(R (R Z7004 u6 6) u70 70),Z3203,Z3203⟩⟩,⟨⟨(R Z1015 u52 52),Z4278,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1755,Z5195,Z1755,Z1755⟩,⟨(R u48 Z2404 48),Z6501,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,Z7151,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3491,Z7319,(R u1 Z45 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4346,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5242,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),Z6576,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3699,Z7471,(R Z351 u67 67)⟩,⟨Z1311,Z4574,Z1311,Z1311⟩,⟨(R u119 Z2015 119),Z5505,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6795,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z606 74),Z3879,Z7700,(R u74 Z606 74)⟩,⟨(R u96 Z1458 96),Z4774,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2182 74),Z6002,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u123 (R Z3050 u115 115) 123),(R (R Z6929 u6 6) u70 70),(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4152,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z5065,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2328,Z6282,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7063,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z7361,(R u1 Z104 1)⟩,⟨(R Z1147 u70 70),Z4402,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u116 Z1858 116),Z5287,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2477 112),Z6680,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z404,Z3739,Z7515,Z404⟩,⟨(R u74 Z1350 74),Z4652,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2044 48),Z5704,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2821 119),Z6830,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z654,Z3992,Z7738,Z654⟩,⟨Z1505,Z4900,Z1505,Z1505⟩,⟨Z2226,(R (R Z6048 u6 6) u70 70),Z2226,Z2226⟩,⟨Z3115,(R (R Z6951 u6 6) u70 70),Z3115,Z3115⟩⟩,⟨⟨Z920,Z4196,Z920,Z920⟩,⟨(R u96 Z1645 96),Z5104,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2345,Z6345,Z2345,Z2345⟩,⟨Z3328,Z7096,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z186,Z3616,Z7403,Z186⟩,⟨(R u32 Z1203 32),Z4458,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1920 u117 117),Z5423,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z6730 u6 6) u70 70),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z512,Z3823,Z7549,Z512⟩,⟨(R u123 Z1395 123),Z4716,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2083,Z5785,Z2083,Z2083⟩,⟨(R u119 Z2869 119),Z6855,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u74 Z704 74),Z4050,Z7779,(R u74 Z704 74)⟩,⟨(R u32 Z1533 32),Z4924,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),(R (R Z6082 u6 6) u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3176,(R (R Z6985 u6 6) u70 70),Z3176,Z3176⟩⟩,⟨⟨(R Z957 u17 17),Z4236,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5146,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2377 112),Z6412,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,Z7130,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z320,Z3660,Z7441,Z320⟩,⟨(R u96 Z1242 96),Z4518,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1971,Z5458,Z1971,Z1971⟩,⟨(R u116 Z2671 116),Z6768,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z548,Z3861,Z7607,Z548⟩,⟨(R u32 Z1420 32),Z4752,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2153,(R (R Z5879 u6 6) u70 70),Z2153,Z2153⟩,⟨Z2988,(R (R Z6891 u6 6) u70 70),Z2988,Z2988⟩⟩,⟨⟨Z761,Z4098,Z761,Z761⟩,⟨(R u32 Z1575 32),Z4961,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2300,Z6127,Z2300,Z2300⟩,⟨Z3208,(R (R Z7011 u6 6) u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u116 Z1022 116),Z4294,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1761,Z5208,Z1761,Z1761⟩,⟨(R u48 Z2408 48),Z6507,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3447,Z7164,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3500,Z7324,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1099 21),Z4362,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1822,Z5259,Z1822,Z1822⟩,⟨(R u48 Z2462 48),Z6602,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z360,Z3706,Z7487,Z360⟩,⟨Z1322,Z4592,Z1322,Z1322⟩,⟨(R u119 Z2019 119),Z5541,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2772,Z6799,Z2772,Z2772⟩⟩,⟨⟨Z622,Z3883,Z7707,Z622⟩,⟨(R u21 Z1474 21),Z4780,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2193,Z6026,Z2193,Z2193⟩,⟨(R Z3075 u59 59),(R (R Z6935 u6 6) u70 70),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4162,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1630 32),Z5069,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2333,Z6298,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7069,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3559,Z7367,Z158⟩,⟨(R u21 Z1160 21),Z4418,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1866,Z5304,Z1866,Z1866⟩,⟨(R u112 Z2481 112),(R (R Z6713 u6 6) u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u74 Z499 74),Z3759,Z7524,(R u74 Z499 74)⟩,⟨Z1360,Z4666,Z1360,Z1360⟩,⟨(R u48 Z2050 48),Z5720,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6836,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z665 u73 73),Z4002,Z7747,(R Z665 u73 73)⟩,⟨(R Z1514 u85 85),Z4906,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2230,(R (R Z6061 u6 6) u70 70),Z2230,Z2230⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6958 u6 6) u70 70),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z932,Z4206,Z932,Z932⟩,⟨(R u96 Z1649 96),Z5116,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2349 48),Z6349,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,Z7102,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3620,Z7410,(R Z190 u67 67)⟩,⟨(R u32 Z1212 32),Z4470,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1925,Z5434,Z1925,Z1925⟩,⟨(R u113 Z2555 113),Z6735,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z522,Z3829,Z7579,Z522⟩,⟨Z1400,Z4726,Z1400,Z1400⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5816,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2876 119),Z6862,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z735,Z4058,Z7795,Z735⟩,⟨(R u96 Z1547 96),Z4929,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2266,(R (R Z6090 u6 6) u70 70),Z2266,Z2266⟩,⟨Z3184,(R (R Z6992 u6 6) u70 70),Z3184,Z3184⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4250,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1725,Z5166,Z1725,Z1725⟩,⟨(R u112 Z2387 112),Z6420,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3425,Z7137,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z329,Z3666,Z7446,Z329⟩,⟨Z1254,Z4530,Z1254,Z1254⟩,⟨(R Z1975 u70 70),Z5462,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6772,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3866,Z7615,(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z4759,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,(R (R Z5955 u6 6) u70 70),Z2164,Z2164⟩,⟨(R Z2993 u121 121),(R (R Z6896 u6 6) u70 70),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z765,Z4114,Z765,Z765⟩,⟨(R u32 Z1579 32),Z5030,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2305,Z6133,Z2305,Z2305⟩,⟨(R Z3234 u59 59),(R (R Z7019 u6 6) u70 70),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z1027,Z4306,Z1027,Z1027⟩,⟨Z1770,Z5213,Z1770,Z1770⟩,⟨(R u112 Z2428 112),Z6537,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3454,Z7297,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40626 ok40626)
