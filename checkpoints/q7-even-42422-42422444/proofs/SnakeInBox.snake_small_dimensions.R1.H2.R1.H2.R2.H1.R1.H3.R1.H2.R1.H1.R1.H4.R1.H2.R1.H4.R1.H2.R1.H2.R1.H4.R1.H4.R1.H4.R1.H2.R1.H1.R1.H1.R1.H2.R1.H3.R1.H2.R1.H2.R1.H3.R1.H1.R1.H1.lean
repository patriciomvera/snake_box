import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s31964 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3350935) (lf 945847186716147734) (lf 286731)) (node (lf 57727112241161) (lf 7527172385566955733016) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 8043618184630142189620) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 1125991177113255974) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 3482023) (lf 9224263834251578359834) (lf 42334217805837)) (node (lf 3288719401) (lf 9150566931048665137180) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 9371909862027747311674) (lf 7583965263) (lf 7583965263)) (node (lf 17114456239) (lf 8559928836122088685576) (lf 17114456239) (lf 17114456239))) (node (node (lf 12147990675) (lf 981891933633462330) (lf 9224263840848648126502) (lf 12147990675)) (node (lf 12416622761) (lf 7527082322370501181480) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 1157516372826439688) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140467) (lf 9076437672385918910476) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8117414157133615939724) (lf 7379400274593406222360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516129) (lf 7527091331768779194412) (lf 516129) (lf 516129)) (node (lf 14832853149) (lf 141300532297750) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 84671925010446) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1351813) (lf 3260743) (lf 945864778902454294) (lf 1351813)) (node (lf 8560081976655523119240) (lf 9372062965723380514840) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 8043744285419708792884) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 891820487016497220) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 17043571204107) (lf 3277179) (lf 91270471270436) (lf 17043571204107)) (node (lf 11879653521) (lf 8043555122140730982430) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 9371909869724328706120) (lf 14027399313) (lf 14027399313)) (node (lf 16846315731) (lf 84671522357256) (lf 16846315731) (lf 16846315731))) (node (node (lf 47832447000599) (lf 5829855753602429288464) (lf 13288128562) (lf 47832447000599)) (node (lf 12819325083) (lf 7379535391378320605224) (lf 12819325083) (lf 12819325083)) (node (lf 8120901705) (lf 88520081457164) (lf 8120901705) (lf 8120901705)) (node (lf 1711438235534327868) (lf 7231862344203410636812) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 8191210140627843104910) (lf 9150296712871999160344) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 9371846803936382615596) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 891801247240732698) (lf 6375989279) (lf 6375989279)) (node (lf 3195163) (lf 891790796242960398) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188989885655154697) (lf 3195219) (lf 7231862351899992031258) (lf 1188989885655154697)) (node (lf 11068316686594672459788) (lf 9371657643955939688476) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486246157188972620) (lf 7822320307239519846454) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 132506789159081) (lf 13288874054) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124972175) (lf 702640709056036880) (lf 7748524313849688014884) (lf 113810124972175)) (node (lf 1499191) (lf 8855274911780210950174) (lf 1499191) (lf 1499191)) (node (lf 8929206034056095482002) (lf 9372026969911710318676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775440055) (lf 945830694041829384) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 32437673631771) (lf 8043483056850111528976) (lf 9076689904751377694788) (lf 32437673631771)) (node (lf 12685107357) (lf 8043699242826365239336) (lf 12685107357) (lf 12685107357)) (node (lf 6376087579) (lf 88520215674894) (lf 6376087579) (lf 6376087579)) (node (lf 1056889) (lf 9395650572) (lf 1056889) (lf 1056889))) (node (node (lf 10773132750418941878306) (lf 7379472332187444281368) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1459212463857270853) (lf 9298239971626505338924) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761937) (lf 90168610930724) (lf 761937) (lf 761937)) (node (lf 3309861) (lf 9224263827654508593166) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7379382255801213173892) (lf 3539297) (lf 891797393312727066) (lf 7379382255801213173892)) (node (lf 1360121175547961358) (lf 7379535384781250838556) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 990906280989720716) (lf 9371927874227233570870) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 15369609389) (lf 16509747233) (lf 15369609389) (lf 15369609389))) (node (node (lf 82209907356971112272592904) (lf 878304192388087836) (lf 891803990382493734) (lf 82209907356971112272592904)) (node (lf 1107989974287311014) (lf 9298275992726942973982) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106587159) (lf 88520082333708) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456473) (lf 9224317867551502254088) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073868947) (lf 9371765723749927010320) (lf 135253218738246) (lf 120409073868947)) (node (lf 4228243487) (lf 9298275998224501112872) (lf 4228243487) (lf 4228243487)) (node (lf 1126020867820241050) (lf 1157552657113350158) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3350935) (lf 693632409685639182) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348203042) (lf 7379508360984463310872) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 179225630408775) (lf 9371846805035894243374) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810593) (lf 1125990077601628196) (lf 1810593) (lf 1810593)) (node (lf 3359023) (lf 1044919782924828694) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1125991174495322134) (lf 1597573)) (node (lf 101716168335525) (lf 8043681219631762702360) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 7822320306140008218676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 108860308766770) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121271134789642) (lf 3252619) (lf 9224317877447106904090) (lf 9887797121271134789642)) (node (lf 3288702993) (lf 9372026939125384740892) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 9371927876426256826426) (lf 5436448785) (lf 5436448785)) (node (lf 139654084542638) (lf 693629111150755848) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 12147957893) (lf 963882483530252364) (lf 9224317884044176670758) (lf 12147957893)) (node (lf 16711622825) (lf 8043591156435308150824) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101266) (lf 891801246032773128) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139105067229371) (lf 945832893064855564) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 52228882915351) (lf 9150287705672744402968) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056829) (lf 7379535393577343860780) (lf 1056829) (lf 1056829)) (node (lf 16980353229) (lf 141302814277654) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 7305649321597894688782) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 1126008766681628694) (lf 11208302727)) (node (lf 12550791341) (lf 6420178592157042720796) (lf 12550791341) (lf 12550791341)) (node (lf 8560262142083443769480) (lf 9298239976024551850036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098120) (lf 1044942872669356065) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 25840603750411) (lf 3416479) (lf 891802890870865956) (lf 25840603750411)) (node (lf 1378131176279400482) (lf 8043591150937750011934) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1522266157846528083) (lf 9372026963314640552008) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511223) (lf 7305649318299359805448) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252047979033067543) (lf 6862873421732043227152) (lf 14093533234) (lf 1252047979033067543)) (node (lf 4094124085) (lf 9297996775047603634216) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 747686058225090572) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 90169349013516) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270365) (lf 7379454317788934766616) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 8043699245025388494892) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 1157552657918656538) (lf 17114587355) (lf 17114587355)) (node (lf 3326235) (lf 1107963581577969678) (lf 3326235) (lf 3326235)))) (node (node (node (lf 92918464454791) (lf 3342675) (lf 90170288537626) (lf 92918464454791)) (node (lf 12684992677) (lf 9297915703657241051164) (lf 12684992677) (lf 12684992677)) (node (lf 1486246157188972554) (lf 9150485880549023481910) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 8855486620552901755048) (lf 1157552661676752978) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198697607) (lf 918813493921341456) (lf 9224263839749136498724) (lf 113811198697607)) (node (lf 34638307680295) (lf 8043681222930297585694) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544200349672429731908) (lf 9372062999808240975958) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310192311) (lf 1125974681821003784) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50029859659787) (lf 6862900443329807499280) (lf 9224317900536851087428) (lf 50029859659787)) (node (lf 16980091061) (lf 9150512894450206359592) (lf 16980091061) (lf 16980091061)) (node (lf 8255135771) (lf 738678859104550926) (lf 8255135771) (lf 8255135771)) (node (lf 2105593) (lf 107761535320076) (lf 2105593) (lf 2105593))) (node (node (lf 99517413531813) (lf 7895981166252251250712) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 9372080991117006307372) (lf 117111747322053) (lf 117111747322053)) (node (lf 729121) (lf 882795695575695396) (lf 729121) (lf 729121)) (node (lf 3227943) (lf 9224317870850037137422) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7379454317793767399556) (lf 3260771) (lf 1107970178647736346) (lf 7379454317793767399556)) (node (lf 1450159) (lf 8043618171436002656284) (lf 1450159) (lf 1450159)) (node (lf 5302181903) (lf 9372080996614564446262) (lf 5302181903) (lf 5302181903)) (node (lf 131956697825452) (lf 17249026170) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 79724190736521) (lf 900827138461597726) (lf 1107976775717503014) (lf 79724190736521)) (node (lf 3825655833) (lf 7527046293573482151976) (lf 3825655833) (lf 3825655833)) (node (lf 52232641470487) (lf 137449759055994) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315186360) (lf 137448081276936) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 981886983818403986) (lf 9371900831738748370960) (lf 135254024044626) (lf 981886983818403986)) (node (lf 12819325103) (lf 7379481350381815316524) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 1107963582316724238) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 882783596853772302) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360903) (lf 7896017195049270280216) (lf 100617059360903) (lf 100617059360903)) (node (lf 113812943986823) (lf 8043735274921919152174) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105553) (lf 882796790993436705) (lf 2105553) (lf 2105553)) (node (lf 3195187) (lf 747687700647411734) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 106662426886276) (lf 3178821) (lf 127550328553494) (lf 106662426886276)) (node (lf 128104984289447) (lf 7896134288639582126104) (lf 128104984289447) (lf 128104984289447)) (node (lf 110514274869385) (lf 7822338320538517733428) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 127554154201138) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 3408249) (lf 135250265948186) (lf 112711552868493)) (node (lf 7583703057) (lf 6715371534432717832222) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 9298276008120105762874) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161131920359472) (lf 9126985736) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 810733705035399300) (lf 1144030866671910996) (lf 9224480013630762303526) (lf 810733705035399300)) (node (lf 67624059232283) (lf 7379517376979811090472) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 1044923633363648520) (lf 1777753) (lf 1777753)) (node (lf 1144052860663316666) (lf 6051225687487578062860) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696838159) (lf 6641539518842936737816) (lf 34636696838159) (lf 34636696838159)) (node (lf 401441) (lf 8043618180232095678508) (lf 401441) (lf 401441)) (node (lf 6376087639) (lf 135250735710230) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 9076536752677232869390) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 15570108438) (lf 13356032135)) (node (lf 1523884) (lf 7379409283991684235292) (lf 1523884) (lf 1523884)) (node (lf 5302231051) (lf 7379535399074901999670) (lf 5302231051) (lf 5302231051)) (node (lf 128108608430249) (lf 1107993268392067105) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961448981879765196810) (lf 3539325) (lf 1107975676205875236) (lf 9961448981879765196810)) (node (lf 31339638579237) (lf 8043600158137004769310) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953392339) (lf 9372062994310682837068) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 9076536749378697986056) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10330573028833030774806) (lf 8043465042451602014224) (lf 1108013059601662002) (lf 10330573028833030774806)) (node (lf 4094074925) (lf 7822320299542938452008) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 945844441829752844) (lf 16711885013) (lf 16711885013)) (node (lf 17114816735) (lf 7231871351402665394188) (lf 17114816735) (lf 17114816735))) (node (node (lf 1319069) (lf 7895963151853741735960) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 7896161321232462676012) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 17248239642) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 8560172033800502018062) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261111943) (lf 3539287) (lf 7231871359099246788634) (lf 110512261111943)) (node (lf 1548461) (lf 6862972507520915324956) (lf 1548461) (lf 1548461)) (node (lf 5167947789) (lf 8855364996966898057270) (lf 5167947789) (lf 5167947789)) (node (lf 1007723) (lf 17248698450) (lf 1007723) (lf 1007723))) (node (node (lf 927837191354318991) (lf 900827138058944536) (lf 9224317882944665042980) (lf 927837191354318991)) (node (lf 65425170161703) (lf 8043708244528061857822) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368595) (lf 9372026973210245202010) (lf 14564368595) (lf 14564368595)) (node (lf 9150697582724241866934) (lf 9224254817156718952456) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10404368998033204142090) (lf 6715371526736136437776) (lf 135253084520516) (lf 10404368998033204142090)) (node (lf 1564735) (lf 9371900844932887904296) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 1157516373229092878) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195139) (lf 108861046964236) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284316102788) (lf 6862972505321892069400) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670172896167502018) (lf 7822230230848925761582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827037) (lf 1044925284308811812) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 135249460641806) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1812062219) (lf 3211625) (lf 8560172040397571784730) (lf 1812062219)) (node (lf 1433767) (lf 9371783744745506291740) (lf 1433767) (lf 1433767)) (node (lf 114912858267791) (lf 9298059835337991585850) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175128783) (lf 76974940848136) (lf 16175128783) (lf 16175128783))) (node (node (lf 7674638256168252850312) (lf 981891931754414110) (lf 8560172046994641551398) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 8043555127638289121320) (lf 8120639541) (lf 8120639541)) (node (lf 52232641372183) (lf 1157503178686709768) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056315) (lf 6051171644292049518604) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069837) (lf 9372080975723843518480) (lf 9224480049914646020200) (lf 51129237069837)) (node (lf 12819292319) (lf 9371729710346070769708) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 90170758299670) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 1107963581577740302) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981531652230) (lf 7600878297068635340824) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486430125394151096454) (lf 6863008549512073887796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 945847192018108454) (lf 1892581) (lf 1892581)) (node (lf 3326259) (lf 945846087204503574) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 13221568645) (lf 3342661) (lf 945863679390810134) (lf 13221568645)) (node (lf 128104447385737) (lf 8855419023669752184856) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125705) (lf 7822347327737772490804) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 141303753916466) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891648401540) (lf 3506553) (lf 7231871364596804927524) (lf 918828891648401540)) (node (lf 16174686383) (lf 7895963155152276619294) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 8855365006862502707272) (lf 14027432137) (lf 14027432137)) (node (lf 1974449) (lf 693629112761401352) (lf 1974449) (lf 1974449))) (node (node (lf 954862087519223940) (lf 1144046259834699888) (lf 13153894450) (lf 954862087519223940)) (node (lf 11585104751533025091634) (lf 7896026211044618059816) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973401625) (lf 1107974028146950152) (lf 5973401625) (lf 5973401625)) (node (lf 1711438235534573660) (lf 8559982881516640485388) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 86441664369572614550765582) (lf 7526983234382605828120) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564857) (lf 7822320301741961707564) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 1157516374034399258) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 7305658328797149446158) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3457357) (lf 16778215446) (lf 40133852274697)) (node (lf 11068316686594672459788) (lf 8043492070646436053020) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7181393999) (lf 8043618185729653817398) (lf 7181393999) (lf 7181393999)) (node (lf 136904835899593) (lf 945864782056669254) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 87420906365063) (lf 3441023) (lf 8560172045895129923620) (lf 87420906365063)) (node (lf 1387141674337476644) (lf 7527109338470707314718) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 8929206034056162730178) (lf 9372062995410194464846) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775538359) (lf 91268592222216) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 119309428007049) (lf 9371630615761105649680) (lf 1126035154961088562) (lf 119309428007049)) (node (lf 8389107757) (lf 9371846801737359360040) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 9396297740) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 882782497342373900) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 319523) (lf 6420241640352802766872) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9371909854331165917228) (lf 1630403) (lf 1630403)) (node (lf 778333) (lf 747687708901818404) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 7748524301755060109326) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110511187435657) (lf 3440993) (lf 91269800181786) (lf 110511187435657)) (node (lf 1433647) (lf 8043591149838238384156) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 8855401025763917086774) (lf 14832738501) (lf 14832738501)) (node (lf 16980517037) (lf 17248878696) (lf 16980517037) (lf 16980517037))) (node (node (lf 44531361898509) (lf 981891931351760920) (lf 135250937036836) (lf 44531361898509)) (node (lf 104465954168998) (lf 9150566932148176764958) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564368581) (lf 9298276037806919712880) (lf 14564368581) (lf 14564368581)) (node (lf 13872528070710259417144) (lf 9224263824355973709832) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 120407194837147) (lf 8043564121643404345360) (lf 9076743949046417866822) (lf 120407194837147)) (node (lf 8523341883) (lf 9298140890235679752232) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051474) (lf 891801246435426318) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3260675) (lf 127552744914956) (lf 3260675) (lf 3260675))) (node (node (lf 30239724216359) (lf 7822203197156533583896) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 8043618181331607306286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826977) (lf 11006910500) (lf 1826977) (lf 1826977)) (node (lf 3440941) (lf 747682203089190934) (lf 3440941) (lf 3440941)))) (node (node (node (lf 15944059559947) (lf 3375473) (lf 7748524308352129875994) (lf 15944059559947)) (node (lf 105015105872015) (lf 8043735265026314502172) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966972559) (lf 9371864826031473524794) (lf 14966972559) (lf 14966972559)) (node (lf 16174932143) (lf 639585917232857096) (lf 16174932143) (lf 16174932143))) (node (node (lf 14161240211) (lf 981891932693938220) (lf 7748524314949199642662) (lf 14161240211)) (node (lf 12416639157) (lf 7600842277067709333544) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 738678858701897736) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243499579) (lf 7305550241306580729868) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10537361549) (lf 6420169582758764707864) (lf 10537361549) (lf 10537361549)) (node (lf 17114325151) (lf 7822230229749414133804) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 10804936726) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 693632411296284686) (lf 3244301) (lf 3244301))) (node (node (lf 22542605918217) (lf 9371765728147973521432) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 7527109350565335220276) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 11140382753) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 1125990074983677974) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 17314365450) (lf 3375425) (lf 1044926379994693654) (lf 17314365450)) (node (lf 57727112224777) (lf 7600959361861928157208) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 9371783757939645825076) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1157562554328760358) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652997286160605194) (lf 3506545) (lf 8560235090792355086362) (lf 9887652997286160605194)) (node (lf 3288719377) (lf 9298140883638609985564) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 8855419042361449857082) (lf 5436465169) (lf 5436465169)) (node (lf 139654084739278) (lf 78074452492296) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 14295474323) (lf 963880284506996808) (lf 8560235097389424853030) (lf 14295474323)) (node (lf 12416622745) (lf 7600869298665473605672) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 88519813251080) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204713140443) (lf 9224011624975863758860) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1302559) (lf 7526974227183351070744) (lf 1302559) (lf 1302559)) (node (lf 499769) (lf 7822239236948668891180) (lf 499769) (lf 499769)) (node (lf 14832804045) (lf 115459526115350) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 9224065669270903930894) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1613957) (lf 3293511) (lf 1044943972181000214) (lf 1613957)) (node (lf 8560118005452542083208) (lf 9372080980121890029592) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 9371909858729212428340) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 1157533969039278148) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 3309947) (lf 9076545771971115532324) (lf 25840603766799)) (node (lf 16174686377) (lf 6862972508620426952734) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 9298140907827865796680) (lf 16174948497) (lf 16174948497)) (node (lf 137455464243410) (lf 9224065665972369047560) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 47832447049751) (lf 6198790635077291409424) (lf 1107994367903711282) (lf 47832447049751)) (node (lf 16845889723) (lf 8043618178033072422952) (lf 16845889723) (lf 16845889723)) (node (lf 5973286937) (lf 725164211797442572) (lf 5973286937) (lf 5973286937)) (node (lf 16980599005) (lf 7305649320498383061004) (lf 16980599005) (lf 16980599005))) (node (node (lf 999903581619609742) (lf 9297870665461944008728) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548465) (lf 7600977387255553949740) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 1157533966220705818) (lf 8523603999) (lf 8523603999)) (node (lf 3244315) (lf 945833992576712718) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1188989886728896521) (lf 3227987) (lf 7305649328194964455450) (lf 1188989886728896521)) (node (lf 11879686309) (lf 6862945485923151052828) (lf 11879686309) (lf 11879686309)) (node (lf 1486237360290627594) (lf 7896107283534492270646) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 136904835670185) (lf 17248600134) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198713999) (lf 711647908310794256) (lf 8560181053094384680996) (lf 113811198713999)) (node (lf 31339772796967) (lf 9150422816960100646942) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 9372062998708729348180) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 1044909887320375304) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50029859676187) (lf 6198817656675055681552) (lf 8560235113882099269700) (lf 50029859676187)) (node (lf 16980091067) (lf 9371864816135868874792) (lf 16980091067) (lf 16980091067)) (node (lf 8255135827) (lf 141296773808142) (lf 8255135827) (lf 8255135827)) (node (lf 1056881) (lf 1107962482066341900) (lf 1056881) (lf 1056881))) (node (node (lf 1315075283132653602) (lf 7527046284777389129752) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 178125984563269) (lf 9372026947921477763116) (lf 178125984563269) (lf 178125984563269)) (node (lf 761889) (lf 141298250432548) (lf 761889) (lf 761889)) (node (lf 3326245) (lf 8560235084195285319694) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7379454313395251101828) (lf 3162467) (lf 945840589646479386) (lf 7379454313395251101828)) (node (lf 11142112670088899641358) (lf 7527109337371195686940) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 9150666024534118629430) (lf 1695823) (lf 1695823)) (node (lf 16980222125) (lf 17248993398) (lf 16980222125) (lf 16980222125))) (node (node (lf 82209907429036952849072140) (lf 918820090991108124) (lf 945847186716246054) (lf 82209907429036952849072140)) (node (lf 135252682399910) (lf 9372062969021915398174) (lf 135252682399910) (lf 135252682399910)) (node (lf 48934106488855) (lf 141302814277665) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456441) (lf 127552476479496) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 837756402579759250) (lf 8043618164838932889616) (lf 137452242026566) (lf 837756402579759250)) (node (lf 8523341871) (lf 9372062974519473537064) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967331868826) (lf 10805690382) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3416479) (lf 738668406630432782) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 7527082313574408159256) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167279687) (lf 7822338317239982850094) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777873) (lf 1157562554194542628) (lf 1777873) (lf 1777873)) (node (lf 3457327) (lf 10334978070) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 107756703334422) (lf 1204359)) (node (lf 92919941079177) (lf 9371846792941266337816) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 7896107282434980642868) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908967) (lf 141300532297778) (lf 1908967) (lf 1908967))) (node (node (lf 95117487743109) (lf 3277175) (lf 127553684439066) (lf 95117487743109)) (node (lf 7583703085) (lf 9298275991627431346204) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 9150666026733141884986) (lf 7583965257) (lf 7583965257)) (node (lf 139653413453998) (lf 738665108095549448) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 14295474309) (lf 1144026463994478627) (lf 127554489745446) (lf 14295474309)) (node (lf 16711622809) (lf 9297969753449839362088) (lf 16711622809) (lf 16711622809)) (node (lf 1108004270019068102) (lf 1157533965012746248) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204578857147) (lf 1044912086343401484) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 34636696870927) (lf 9371648634557661675544) (lf 34636696870927) (lf 34636696870927)) (node (lf 466993) (lf 7527109346167288709164) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 1318934) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 7748371179367729233934) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3490121) (lf 1044950569250865174) (lf 13355786375)) (node (lf 12483674284) (lf 6641539521041959993372) (lf 12483674284) (lf 12483674284)) (node (lf 8560262142083443753096) (lf 9372026952319524274228) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098088) (lf 1044942876494856260) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 43432789794827) (lf 3441021) (lf 945846087204618276) (lf 43432789794827)) (node (lf 1378133375302656034) (lf 6863008537417445982238) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 185823237144659) (lf 9372062992111659581512) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528440148023) (lf 7748371176069194350600) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252047979033116695) (lf 7379382255796850196496) (lf 1108000964973576242) (lf 1252047979033116695)) (node (lf 4094124077) (lf 9371783751342576058408) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 88520081686540) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002893577273406) (lf 9076536751577721241612) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270361) (lf 7527028270378879615000) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 9371864818334892130348) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 10335035418) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 1125977980355887118) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110510650499207) (lf 3391829) (lf 9076536759274302636058) (lf 110510650499207)) (node (lf 11611185293) (lf 6862963500321660567580) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 9371846809433940754486) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 14093533217) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 783713206245908614) (lf 963849490866135056) (lf 8560235096289913225252) (lf 783713206245908614)) (node (lf 30239992635415) (lf 7600977379558972555294) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531274456747122770) (lf 9372081014206750490710) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 9372063017957968363734) (lf 8560172030501967134728) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 50031738740763) (lf 7526983229984559317008) (lf 127556503011396) (lf 50031738740763)) (node (lf 12684992669) (lf 9371873823335123632168) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 738668412871671822) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 9076680866765797359628) (lf 2105585) (lf 2105585))) (node (node (lf 125906229502117) (lf 9371720692151699734552) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 7379508373079091216430) (lf 125907840344261) (lf 125907840344261)) (node (lf 1056849) (lf 1157532867380150308) (lf 1056849) (lf 1056849)) (node (lf 3260711) (lf 127552879132686) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006739467) (lf 3309923) (lf 1125984577425653786) (lf 1006739467)) (node (lf 11879702695) (lf 8855274910680699322396) (lf 11879702695) (lf 11879702695)) (node (lf 6375989263) (lf 7896107285733515526202) (lf 6375989263) (lf 6375989263)) (node (lf 138554572898476) (lf 5239505895649074839560) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 114908697059469) (lf 918841536971112478) (lf 1125991174495420454) (lf 114908697059469)) (node (lf 8120639543) (lf 7600833269868454576168) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 639585916092006408) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315055288) (lf 9224479997138087886856) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 981886983952621714) (lf 9371909838938003128336) (lf 137453047332946) (lf 981886983952621714)) (node (lf 12819325087) (lf 7527055302971760164908) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 1157560353694859278) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 891790796242731022) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531660455) (lf 9371756720948718764056) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118210990497927) (lf 9371900848231422787630) (lf 118210990497927) (lf 118210990497927)) (node (lf 1712289) (lf 882796797234806822) (lf 1712289) (lf 1712289)) (node (lf 3227955) (lf 90163309215766) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 9463472261) (lf 3195205) (lf 409622) (lf 9463472261)) (node (lf 101716168335497) (lf 9371873814539030609944) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035271) (lf 7896125296833490157620) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023655) (lf 141302814277682) (lf 2023655) (lf 2023655))) (node (node (lf 112711552966797) (lf 3424633) (lf 137449289236506) (lf 112711552966797)) (node (lf 11879702701) (lf 6862945487022662680606) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 9372062984415078187066) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161131920359472) (lf 1125974681820774408) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 954848893111255172) (lf 1144031966183538774) (lf 891820483057057842) (lf 954848893111255172)) (node (lf 34638576115739) (lf 7527091329569755938856) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401685) (lf 1157552656710696968) (lf 5973401685) (lf 5973401685)) (node (lf 1135045111048782010) (lf 6125012663782550487052) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 86441664234464075638292494) (lf 6715326495137909162008) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1056817) (lf 9371783753541599313964) (lf 1056817) (lf 1056817)) (node (lf 6376087631) (lf 141303753916438) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 9224110705267177717774) (lf 3326231) (lf 3326231)))) (node (node (node (lf 891803995215036551) (lf 3293515) (lf 1108013059601661974) (lf 891803995215036551)) (node (lf 1523886) (lf 7526983236581629083676) (lf 1523886) (lf 1523886)) (node (lf 7181393997) (lf 7527109351664846848054) (lf 7181393997) (lf 7181393997)) (node (lf 136905372803301) (lf 1157560357318737988) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961593097067841052682) (lf 3359103) (lf 1125990074983792676) (lf 9961593097067841052682)) (node (lf 33538661834789) (lf 9150404802561591132190) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361361107) (lf 9372081008709192351820) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684415537855774774) (lf 9224110701968642834440) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 84628054252200188107210760) (lf 8855121781696298680336) (lf 1126027458379579442) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 7896107275837910876200) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 1157540562351046668) (lf 14564368537) (lf 14564368537)) (node (lf 17114816703) (lf 7305658327697637818380) (lf 17114816703) (lf 17114816703))) (node (node (lf 1319065) (lf 8043537104443686584344) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 8043735273822407524396) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 1107974029354909722) (lf 17114587343) (lf 17114587343)) (node (lf 3522845) (lf 107761669537806) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110510650499205) (lf 3318163) (lf 7305658335394219212826) (lf 110510650499205)) (node (lf 1417357) (lf 7822203199355556839452) (lf 1417357) (lf 1417357)) (node (lf 12249052440094493409292) (lf 9150512902146787754038) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517093) (lf 1108000967859552338) (lf 16980517093) (lf 16980517093))) (node (node (lf 927837191354310790) (lf 918841536568459288) (lf 127554355527716) (lf 927837191354310790)) (node (lf 65424633159703) (lf 8043735266125826129950) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785989) (lf 9298276025712291807322) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372063017957162926262) (lf 7748524298456525225992) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10404369013426366930954) (lf 7379454313390888255504) (lf 137452107808836) (lf 10404369013426366930954)) (node (lf 4228341815) (lf 8043744278822639026216) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 88520215904270) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 9224263826554996965388) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682362613892) (lf 7379481339386699038744) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7822338331541218279556) (lf 9371756733043346669614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827033) (lf 1157552658589745188) (lf 1827033) (lf 1827033)) (node (lf 3506473) (lf 137448483930126) (lf 3506473) (lf 3506473)))) (node (node (node (lf 122891) (lf 3309929) (lf 107762474844186) (lf 122891)) (node (lf 12819226767) (lf 8043681221830785957916) (lf 12819226767) (lf 12819226767)) (node (lf 14966972615) (lf 9371846811632964010042) (lf 14966972615) (lf 14966972615)) (node (lf 16175128751) (lf 9076428662987640897544) (lf 16175128751) (lf 16175128751))) (node (node (lf 7674638256168252833928) (lf 1144021518340046878) (lf 107763280150566) (lf 7674638256168252833928)) (node (lf 3825541145) (lf 9297933724652820332584) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 88519813021704) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979483) (lf 6124958620587021942796) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10478020867438799962124) (lf 5829873772398985314328) (lf 137455463252086) (lf 10478020867438799962124)) (node (lf 17114325175) (lf 7379508371979579588652) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 141298250317846) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 1125977980355657742) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 7822239225953552613400) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 7379517383576880857140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 1044926379994693665) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 1044925280483049494) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1155205) (lf 3162439) (lf 1044942872669356054) (lf 1155205)) (node (lf 128105521160329) (lf 9150566928849641881624) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 8043708256622689763380) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 137449758998578) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453732493) (lf 3187075) (lf 7305658340891777351716) (lf 918828892453732493)) (node (lf 11879686313) (lf 8043537107742221467678) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 9150512912042392404040) (lf 16174948557) (lf 16174948557)) (node (lf 16175145169) (lf 7305604282303086018568) (lf 16175145169) (lf 16175145169))) (node (node (lf 954862087519273092) (lf 1144050657881211000) (lf 1126007667169984562) (lf 954862087519273092)) (node (lf 11585104751533025091610) (lf 8855256902879259574312) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385289) (lf 1157560353292206088) (lf 5973385289) (lf 5973385289)) (node (lf 1711438235534573628) (lf 84671790792716) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 122606218076303) (lf 7895918115857467949080) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564849) (lf 7896107278036934131756) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 88521021210650) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 7748380186566983991310) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 1126035154961088534) (lf 40134926016521)) (node (lf 1351112876781576228) (lf 8855148809891132719132) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 6107553803) (lf 9297996782744185028662) (lf 6107553803) (lf 6107553803)) (node (lf 128108474212521) (lf 1157540566243360838) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387271) (lf 3473791) (lf 107763145932836) (lf 96216999387271)) (node (lf 12416622757) (lf 7600896314765679738910) (lf 12416622757) (lf 12416622757)) (node (lf 8043744303020015894674) (lf 9372081009808703979598) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204444672231) (lf 9224119709167897591816) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 972878685320454280) (lf 5829873768000938803216) (lf 7748524331441874059332) (lf 972878685320454280)) (node (lf 8389107741) (lf 7600977385056530694184) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 17248124940) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 891789696731332620) (lf 2105473) (lf 2105473))) (node (node (lf 417827) (lf 6641602569237720039448) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 8855419034664868462636) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 1157516374705487908) (lf 778329) (lf 778329)) (node (lf 3522847) (lf 8560181040999756775438) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261177481) (lf 3473761) (lf 9076545766473557393434) (lf 110512261177481)) (node (lf 26941189316623) (lf 6863008536317934354460) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 9150548930943806783542) (lf 121509793800333) (lf 121509793800333)) (node (lf 16174915757) (lf 1157560359734657128) (lf 16174915757) (lf 16174915757))) (node (node (lf 26939175854089) (lf 1144021517937393688) (lf 137449960325156) (lf 26939175854089)) (node (lf 1107989974287311014) (lf 9298140884738121613342) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832804037) (lf 9372063014101892137072) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259286072) (lf 8560235080896750436360) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 102814874558611) (lf 7379517363785671557136) (lf 9224317901636362715206) (lf 102814874558611)) (node (lf 4228309039) (lf 9371927866530652176424) (lf 4228309039) (lf 4228309039)) (node (lf 999920078253867162) (lf 891790800202547214) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293443) (lf 135249326424076) (lf 3293443) (lf 3293443))) (node (node (lf 10846928735012546469922) (lf 9371729699350954491928) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1630279) (lf 7527172397661583638574) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 17248321572) (lf 1810649) (lf 1810649)) (node (lf 3457325) (lf 84665750994966) (lf 3457325) (lf 3457325)))) (node (node (node (lf 24740957921293) (lf 3408241) (lf 8560181047596826542106) (lf 24740957921293)) (node (lf 12819226791) (lf 9371900838335818137628) (lf 12819226791) (lf 12819226791)) (node (lf 999913480378695822) (lf 8043708259921224646714) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 17114652879) (lf 7231763262812585050120) (lf 17114652879) (lf 17114652879))) (node (node (lf 10537345171) (lf 981891933230809140) (lf 8560181054193896308774) (lf 10537345171)) (node (lf 12416639145) (lf 7822203205952626606120) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 1157515273314795528) (lf 135804250415303) (lf 135804250415303)) (node (lf 13946306041455445884986) (lf 7748272099076415275020) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 12684861595) (lf 6641530511643681980440) (lf 12684861595) (lf 12684861595)) (node (lf 516157) (lf 7896017206044386557996) (lf 516157) (lf 516157)) (node (lf 14832853205) (lf 17247387670) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 7231817309306648477710) (lf 3162383) (lf 3162383))) (node (node (lf 57727112241189) (lf 7896044216647034552344) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 7600896326860307644468) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 17248337958) (lf 1990851) (lf 1990851)) (node (lf 3473723) (lf 91262820859926) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 1106053) (lf 3408193) (lf 11140382742) (lf 1106053)) (node (lf 89462576903014139050622984) (lf 7822320290746845429784) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259970569) (lf 7527172400960118521908) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876165) (lf 107762944606258) (lf 1876165) (lf 1876165))) (node (node (lf 9887797112474236461066) (lf 3539313) (lf 115459056353306) (lf 9887797112474236461066)) (node (lf 7583703087) (lf 9371927859933582409756) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 9150566947541339553850) (lf 5436448841) (lf 5436448841)) (node (lf 139654084739246) (lf 9076437670186895654920) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 14295670931) (lf 981894683016511560) (lf 115459861659686) (lf 14295670931)) (node (lf 16711622837) (lf 7822230227550390878248) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 882794046778015752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140411) (lf 738667307118805004) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 17044242358287) (lf 7895909108658213191704) (lf 17044242358287) (lf 17044242358287)) (node (lf 499761) (lf 8043600165833586163756) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 141301337702422) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 738668407570071566) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13288128534) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 6198817663272125448220) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 9150566944242804670516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 945863684692525124) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 3375485) (lf 9224119724561060380708) (lf 43432789811215)) (node (lf 16174686353) (lf 7527055295275178770462) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 9371927884122838220872) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 738665109035188232) (lf 2023543) (lf 2023543))) (node (node (lf 1252030385236410391) (lf 6346364587667236257808) (lf 1126008766681628722) (lf 1252030385236410391)) (node (lf 16845856923) (lf 8855274917277769089064) (lf 16845856923) (lf 16845856923)) (node (lf 8120901657) (lf 738678858970333196) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 7748371178268217606156) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1318945) (lf 9371657641756916432920) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 7822338316140471222316) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 945844442769276954) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 1044913185855258638) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188989886728962057) (lf 3277139) (lf 7748371185964799000602) (lf 1188989886728962057)) (node (lf 11879686285) (lf 7527028272577902870556) (lf 11879686285) (lf 11879686285)) (node (lf 1486246156383649802) (lf 8043681236124437119030) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 9150666052579048063176) (lf 1107994370789785670) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96217938911367) (lf 878288798419763216) (lf 108862657576996) (lf 96217938911367)) (node (lf 31339772698647) (lf 9297996769550045495326) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369477) (lf 9372081013107238862932) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204310421687) (lf 9127215112) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 50031738724379) (lf 6346391609265000529936) (lf 115461874925636) (lf 50031738724379)) (node (lf 12685058221) (lf 7896134297435675148328) (lf 12685058221) (lf 12685058221)) (node (lf 6107586587) (lf 725164211931660302) (lf 6107586587) (lf 6107586587)) (node (lf 2105599) (lf 1125976880844259340) (lf 2105599) (lf 2105599))) (node (node (lf 1315079681179164706) (lf 7600833261072361553944) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 178126521434181) (lf 9298276000423524368428) (lf 178126521434181) (lf 178126521434181)) (node (lf 729169) (lf 882795691481792545) (lf 729169) (lf 729169)) (node (lf 3162407) (lf 115458251046926) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7379454317793297612932) (lf 3195235) (lf 1044919782925025306) (lf 7379454317793297612932)) (node (lf 11879702695) (lf 7600896313666168111132) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 9372026953419035902006) (lf 5436465223) (lf 5436465223)) (node (lf 138554573095116) (lf 16778215457) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 82209907429036952849072136) (lf 981891931620196380) (lf 1044926379994791974) (lf 82209907429036952849072136)) (node (lf 1515577) (lf 9372080983420424912926) (lf 1515577) (lf 1515577)) (node (lf 52232641470535) (lf 2105377) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775325369) (lf 9076842994153359736840) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 981871590655615122) (lf 9371846788543219826704) (lf 127557442535506) (lf 981871590655615122)) (node (lf 8523341855) (lf 9372080988917983051816) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 17248141326) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 747675606019391502) (lf 3449251) (lf 3449251))) (node (node (lf 96218610196615) (lf 7600869289869380583448) (lf 96218610196615) (lf 96218610196615)) (node (lf 179226167328839) (lf 7822347324439237607470) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105561) (lf 91270270042150) (lf 2105561) (lf 2105561)) (node (lf 3506479) (lf 1107970178647539734) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 108856349179926) (lf 1597575)) (node (lf 128104447402149) (lf 7896125281440327368728) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 9371846808334429126708) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 115459526115378) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 3309943) (lf 9076843004048964386842) (lf 95118293082253)) (node (lf 3288670225) (lf 9372062967922403770396) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 9298239979323086733370) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 74770146312200) (lf 1974385) (lf 1974385))) (node (node (lf 14295670941) (lf 1144026468625399884) (lf 135251071254566) (lf 14295670941)) (node (lf 1531963) (lf 9371756729744811786280) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101254) (lf 945844441561317384) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144052860663513306) (lf 9395421196) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 52228882915343) (lf 6198817661073102192664) (lf 52228882915343) (lf 52228882915343)) (node (lf 466977) (lf 7600896322462261133356) (lf 466977) (lf 466977)) (node (lf 16980353181) (lf 1056790) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 8560027918612425900046) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 14093533206) (lf 11208351879)) (node (lf 12483674284) (lf 6715326497336932417564) (lf 12483674284) (lf 12483674284)) (node (lf 6107553869) (lf 9298276004821570879540) (lf 6107553869) (lf 6107553869)) (node (lf 1621357445551554600) (lf 1157552660737228868) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863536651) (lf 3473789) (lf 1044925280483164196) (lf 43433863536651)) (node (lf 1378133375436873762) (lf 7600878300367170224158) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 185823505580115) (lf 9372081006510169096264) (lf 185823505580115) (lf 185823505580115)) (node (lf 69826975031351) (lf 8560027915313891016712) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 7526956208386795044880) (lf 1126015363751493682) (lf 1253401)) (node (lf 4094124061) (lf 7527172394363048755240) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 882794047046451212) (lf 14564384921) (lf 14564384921)) (node (lf 14093889002893308837950) (lf 9224110704167666089996) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 270353) (lf 7600815246673852039192) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 7822347323339725979692) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 10805788698) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 7305793436785970806798) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92919001325703) (lf 3424597) (lf 9224110711864247484442) (lf 92919001325703)) (node (lf 1417381) (lf 8043555121041219354652) (lf 1417381) (lf 1417381)) (node (lf 5436448837) (lf 9371864823832450269238) (lf 5436448837) (lf 5436448837)) (node (lf 9150666052579047833768) (lf 14094180434) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927828394321764486) (lf 878287699444989976) (lf 115459727441956) (lf 927828394321764486)) (node (lf 65424633258023) (lf 7896125284738862252062) (lf 65424633258023) (lf 65424633258023)) (node (lf 1531274456747122756) (lf 9150666044325327929434) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 9372063017957968363702) (lf 107761266884616) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50031738707979) (lf 7895918111459421437968) (lf 9076843027138708570180) (lf 50031738707979)) (node (lf 16980091053) (lf 7896161319033439420456) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 1157515273717448718) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 9224254819355742208012) (lf 3162371) (lf 3162371))) (node (node (lf 810742502202318980) (lf 6641611576436974796824) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 112713432342661) (lf 7527082325669036064814) (lf 112713432342661) (lf 112713432342661)) (node (lf 663585) (lf 945846087204503585) (lf 663585) (lf 663585)) (node (lf 3309863) (lf 9076842997451894620174) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1812045835) (lf 3342691) (lf 7305793443383040573466) (lf 1812045835)) (node (lf 12819226791) (lf 9150422815860589019164) (lf 12819226791) (lf 12819226791)) (node (lf 12322848423588720590862) (lf 8043681238323460374586) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 138553767592108) (lf 6051162634893771505672) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 97316510998665) (lf 954870333990141982) (lf 7305793449980110340134) (lf 97316510998665)) (node (lf 3825639465) (lf 7822194198753371848744) (lf 3825639465) (lf 3825639465)) (node (lf 47834326425623) (lf 725157614459142152) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302006923448) (lf 639588114377064460) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1286173) (lf 9372026932528314974224) (lf 135255500439656) (lf 1286173)) (node (lf 17114325179) (lf 7600842279266732589100) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 88521021014038) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 945833992576483342) (lf 3383707) (lf 3383707))) (node (node (lf 1035923583082487942) (lf 7379517368183718068248) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393151111) (lf 9372026949020989390894) (lf 118211393151111) (lf 118211393151111)) (node (lf 9445732885817342951584) (lf 1157532867514368038) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277107) (lf 882795691481792534) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1122437) (lf 3227973) (lf 137447141163030) (lf 1122437)) (node (lf 128105521160359) (lf 9371900836136794882072) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614601) (lf 8043699249423435006004) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892551) (lf 2105394) (lf 1892551) (lf 1892551))) (node (node (lf 774704907479523460) (lf 3449251) (lf 9224480007033692536858) (lf 774704907479523460)) (node (lf 11879702697) (lf 7379454321087469649950) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 7822338331533634011208) (lf 16174948559) (lf 16174948559)) (node (lf 1974505) (lf 6051225685288554807304) (lf 1974505) (lf 1974505))) (node (node (lf 954862087519273106) (lf 1135026965952036954) (lf 945863679390810162) (lf 954862087519273106)) (node (lf 67624193450011) (lf 7600878305864728363048) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401673) (lf 10805641224) (lf 5973401673) (lf 5973401673)) (node (lf 1144052310303523002) (lf 7231817308207136849932) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 86441664369572614550798358) (lf 6862900447727854010392) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788214909369626001440) (lf 7527172396562072010796) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 137449758998550) (lf 8523604059) (lf 8523604059)) (node (lf 3375385) (lf 747675606824828942) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3342667) (lf 1126027458379579414) (lf 1122313)) (node (lf 1417261) (lf 7600770212876601507868) (lf 1417261) (lf 1417261)) (node (lf 6107537419) (lf 7822257256844736544822) (lf 6107537419) (lf 6107537419)) (node (lf 132506789388489) (lf 1126007669787672644) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593105863934074890) (lf 3383707) (lf 7305793448880598712356) (lf 9961593105863934074890)) (node (lf 11363464596172608782372) (lf 9371765731446508404766) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 120410819158163) (lf 9150666037728258162766) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204444672243) (lf 7231871349203642138632) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10330573028833030774792) (lf 9150269686876188377104) (lf 16509747250) (lf 10330573028833030774792)) (node (lf 8389107765) (lf 8043681228427855724584) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 1157552656979132428) (lf 16711885001) (lf 16711885001)) (node (lf 17114783967) (lf 7748380185467472363532) (lf 17114783967) (lf 17114783967))) (node (node (lf 1319057) (lf 9297915701458217795608) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 9371900847131911159852) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 1157560354500165658) (lf 14966972575) (lf 14966972575)) (node (lf 3359007) (lf 9076680867865308987406) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261111941) (lf 3375457) (lf 7748380193164053757978) (lf 110512261111941)) (node (lf 11879686285) (lf 8043564128240474112028) (lf 11879686285) (lf 11879686285)) (node (lf 14027432133) (lf 9371900852629469298742) (lf 14027432133) (lf 14027432133)) (node (lf 16175112365) (lf 1157560358258262098) (lf 16175112365) (lf 16175112365))) (node (node (lf 1187857) (lf 954870333587488792) (lf 9076843009546522525732) (lf 1187857)) (node (lf 135802102669479) (lf 8043744273325080887326) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804051) (lf 9372063002007264231514) (lf 14832804051) (lf 14832804051)) (node (lf 9372058511608756486326) (lf 8560181037701221892104) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10404369013426501148682) (lf 7379472327789397770256) (lf 9224480030123436720196) (lf 10404369013426501148682)) (node (lf 4228341807) (lf 9371909852132142661672) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356763) (lf 141296774037518) (lf 138003676356763) (lf 138003676356763)) (node (lf 3227907) (lf 8560235083095773691916) (lf 3227907) (lf 3227907))) (node (node (lf 1026919682631049348) (lf 7527055291976643887128) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412634141899923931268) (lf 7896026214343152943150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827025) (lf 11006148641) (lf 1827025) (lf 1827025)) (node (lf 3375405) (lf 9224480000436622770190) (lf 3375405) (lf 3375405)))) (node (node (node (lf 221195) (lf 3342697) (lf 9076680874462378754074) (lf 221195)) (node (lf 1564847) (lf 8043699236229295472668) (lf 1564847) (lf 1564847)) (node (lf 122609439662223) (lf 7896125300132025040954) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114734799) (lf 9224002615577585745928) (lf 17114734799) (lf 17114734799))) (node (node (lf 1269907) (lf 981891932425502760) (lf 9076680881059448520742) (lf 1269907)) (node (lf 8120639529) (lf 7379481348182792060968) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215052822) (lf 141296371154952) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979451) (lf 639588116256112652) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10478164998020239958042) (lf 6198808653873847435288) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819226783) (lf 7527082324569524437036) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 91270269943830) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 6051225688587089690638) (lf 3326217) (lf 3326217))) (node (node (lf 26940786663461) (lf 7896026202248525037592) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486466157489704943750) (lf 9371765743541136310324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876163) (lf 1044926383820439590) (lf 1876163) (lf 1876163)) (node (lf 3473717) (lf 11006148630) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 11074117765) (lf 3211591) (lf 13153894422) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 9298239960631389061144) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 8043735278220454035508) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 891820483057057825) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707908) (lf 3219847) (lf 7748380198661611896868) (lf 918828892453707908)) (node (lf 11879686289) (lf 6862963501421172195358) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 9371873840927309676616) (lf 14027432081) (lf 14027432081)) (node (lf 16846348531) (lf 7748326140072920563720) (lf 16846348531) (lf 16846348531))) (node (node (lf 30238650343447) (lf 1144052856904466556) (lf 945864778902454322) (lf 30238650343447)) (node (lf 12685107355) (lf 9150404808059149271080) (lf 12685107355) (lf 12685107355)) (node (lf 8120901717) (lf 1125988426656464904) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227422780) (lf 9224065668171392303116) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 855771900802187406) (lf 8043492068447412797464) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564833) (lf 8043681230626878980140) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 141297579343898) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 91268994875406) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 6125057707475405668378) (lf 40134926082057)) (node (lf 1351112876781576204) (lf 9150296715071022415900) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 7181295627) (lf 9371783759039157452854) (lf 7181295627) (lf 7181295627)) (node (lf 136905372803273) (lf 1044943973859000390) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113809185431687) (lf 3506559) (lf 9076680879959936892964) (lf 113809185431687)) (node (lf 12685058213) (lf 7896044219945569435678) (lf 12685058213) (lf 12685058213)) (node (lf 8929188018558074372242) (lf 9371909876321398472788) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204444672215) (lf 882780298319118344) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1269787) (lf 6715317483540607893520) (lf 8560181070686570725444) (lf 1269787)) (node (lf 12685107381) (lf 7822338313941447966760) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278171) (lf 1157560353560641548) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056895) (lf 945832893065084940) (lf 1056895) (lf 1056895))) (node (node (lf 1351717) (lf 6715389545532692463640) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9150566939844758159404) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 90163309215777) (lf 778321) (lf 778321)) (node (lf 3178789) (lf 108861181181966) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261243017) (lf 3490145) (lf 9224119719063502241818) (lf 110512261243017)) (node (lf 34637770711055) (lf 8043600157037493141532) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758931085) (lf 9371909859828724056118) (lf 13758931085) (lf 13758931085)) (node (lf 16980418765) (lf 1126027458849489000) (lf 16980418765) (lf 16980418765))) (node (node (lf 26939175837705) (lf 878288799225069596) (lf 9224480012531250675748) (lf 26939175837705)) (node (lf 135252682408119) (lf 9371927861033094037534) (lf 135252682408119) (lf 135252682408119)) (node (lf 990910679573217476) (lf 9372081028500401651824) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 113643749955258445145505848) (lf 115457848393736) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073885339) (lf 7896026197850478526480) (lf 127556637229126) (lf 120409073885339)) (node (lf 4228309023) (lf 9298239969427482083368) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 1157533965415399438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 137448349712396) (lf 3318163) (lf 3318163))) (node (node (lf 1324083581899038754) (lf 6715425574329711493144) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 47834058006599) (lf 7600959373956556062766) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810641) (lf 1157560355171254308) (lf 1810641) (lf 1810641)) (node (lf 3506477) (lf 882790193923571734) (lf 3506477) (lf 3506477)))) (node (node (node (lf 42333143965709) (lf 3441009) (lf 108861986488346) (lf 42333143965709)) (node (lf 11745419407) (lf 8043744272225569259548) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 9371900854828492554298) (lf 5436465229) (lf 5436465229)) (node (lf 17114652847) (lf 7305550239107557474312) (lf 17114652847) (lf 17114652847))) (node (node (lf 12147957907) (lf 963877534855512118) (lf 108862791794726) (lf 12147957907)) (node (lf 12416639129) (lf 7895990182247599030312) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 747672307484598280) (lf 122609976631495) (lf 122609976631495)) (node (lf 13946297033705294348346) (lf 8559928838321111941132) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 14832345243) (lf 6715317487938654404632) (lf 14832345243) (lf 14832345243)) (node (lf 516153) (lf 9371756731943835041836) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 107762944606230) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 7305604285601620901902) (lf 3211535) (lf 3211535))) (node (node (lf 57727649128487) (lf 8043618169236979400728) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 7822257255745224917044) (lf 40136939708425) (lf 40136939708425)) (node (lf 133056343867586) (lf 1107976778603741222) (lf 133056343867586) (lf 133056343867586)) (node (lf 3506491) (lf 882796790993436694) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1204357) (lf 3440961) (lf 1107976775717404694) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 7896107267041817853976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135164195684672269221896) (lf 7600959377255090946100) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876133) (lf 108862456250418) (lf 1876133) (lf 1876133))) (node (node (lf 9887797121270329483274) (lf 3211639) (lf 9076743924857162055706) (lf 9887797121270329483274)) (node (lf 3288703017) (lf 9298239962830412316700) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 9298140900131284402234) (lf 7583965261) (lf 7583965261)) (node (lf 131956832059566) (lf 9224011622776840503304) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 10537345157) (lf 1144024269602144328) (lf 9076743931454231822374) (lf 10537345157)) (node (lf 12416524441) (lf 7896017203845363302440) (lf 12416524441) (lf 12416524441)) (node (lf 999917878962176198) (lf 1157532865501102088) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139105067229403) (lf 882782497342144524) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 34636696870935) (lf 8043483061248158040088) (lf 34636696870935) (lf 34636696870935)) (node (lf 499745) (lf 9371765739143089799212) (lf 499745) (lf 499745)) (node (lf 14832803997) (lf 127554154201110) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 7231862345302922264590) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 1107994367903711254) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 6346391615862070296604) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 9371927873127721943092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 945863682545041476) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 3391869) (lf 882795691481907236) (lf 43433863553039)) (node (lf 32439284441139) (lf 8043564129339985739806) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 9298239987019668127816) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511255) (lf 7231862342004387381256) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1252047977422454807) (lf 6641512492847125954576) (lf 1044950569250865202) (lf 1252047977422454807)) (node (lf 1126004373065261210) (lf 9150422822457658785832) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 1157515273583230988) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 8560027917512914272268) (lf 2089087) (lf 2089087))) (node (node (lf 270367) (lf 6715371531134182948888) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 7896125292435443646508) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 1157540563290570778) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 9529868302) (lf 3293467) (lf 3293467)))) (node (node (node (lf 84122371432583) (lf 3293523) (lf 8560027925209495666714) (lf 84122371432583)) (node (lf 1450157) (lf 8043537106642709839900) (lf 1450157) (lf 1450157)) (node (lf 1486246157188956170) (lf 8855337975369133785142) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 9150666052579048063144) (lf 1157560357452955718) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113810124955783) (lf 774698303698001936) (lf 9076689887159191650340) (lf 113810124955783)) (node (lf 65424767508519) (lf 9371783745845017919518) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995625029) (lf 9372026971011221946454) (lf 51132995625029) (lf 51132995625029)) (node (lf 135805995245751) (lf 1107960283043086344) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 32437673615371) (lf 6715326490739862650896) (lf 9076743947946906239044) (lf 32437673615371)) (node (lf 12685058205) (lf 8855364989270316662824) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 738668406630522894) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105597) (lf 7305793435686459179020) (lf 2105597) (lf 2105597))) (node (node (lf 1315079681447600162) (lf 7822194189957278826520) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 178126521466949) (lf 9372062976718496792620) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056857) (lf 882795697723179044) (lf 1056857) (lf 1056857)) (node (lf 3211559) (lf 9076743918260092289038) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7379454317793767399558) (lf 3228003) (lf 10335174682) (lf 7379454317793767399558)) (node (lf 11879702671) (lf 7822257242551085383708) (lf 11879702671) (lf 11879702671)) (node (lf 6375989319) (lf 9372062982216054931510) (lf 6375989319) (lf 6375989319)) (node (lf 138554573095084) (lf 16778535034) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 82209907429036952849055752) (lf 878304192522305566) (lf 11140481062) (lf 82209907429036952849055752)) (node (lf 3825655861) (lf 7379472340983537303592) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907539) (lf 1319041) (lf 65427317907539) (lf 65427317907539)) (node (lf 1153058410315186392) (lf 135249057988616) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 981886983952629915) (lf 8043708236831480463376) (lf 9076843034835289964626) (lf 981886983952629915)) (node (lf 12819325111) (lf 6641611587432091074604) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 1107974028549603342) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 78068681195534) (lf 3482023) (lf 3482023))) (node (node (lf 127004935774343) (lf 7822230218754297856024) (lf 127004935774343) (lf 127004935774343)) (node (lf 118211393167559) (lf 8043708253324154880046) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 141298384650278) (lf 1777825) (lf 1777825)) (node (lf 3162419) (lf 1125984577425457174) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 115454224252950) (lf 1597587)) (node (lf 97318121824393) (lf 9371864807339775852568) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 7600977391653600460852) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 141301337702450) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 3375481) (lf 9224416956638909235226) (lf 112710479126669)) (node (lf 7583703081) (lf 9372080982320913285148) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 9372026955618059157562) (lf 7583965201) (lf 7583965201)) (node (lf 1657395039200477232) (lf 891787497707847688) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 14295670917) (lf 963886881576763476) (lf 137450094542886) (lf 14295670917)) (node (lf 33539064487963) (lf 6863008542915004121128) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108007568553951430) (lf 1044909887320236040) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144052860663513274) (lf 1125976880844029964) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 52231030431771) (lf 6346391613663047041048) (lf 52231030431771) (lf 52231030431771)) (node (lf 1056825) (lf 7822257251347178405932) (lf 1056825) (lf 1056825)) (node (lf 1826911) (lf 2105366) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 90169483231246) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 1108000964973576214) (lf 13355835527)) (node (lf 1425580) (lf 6862900449926877265948) (lf 1425580) (lf 1425580)) (node (lf 7181295693) (lf 9372080995515052818484) (lf 7181295693) (lf 7181295693)) (node (lf 1621361843598065704) (lf 17248583748) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 43433863667727) (lf 3506557) (lf 11006263332) (lf 43433863667727)) (node (lf 1482805) (lf 7896026205547059920926) (lf 1482805) (lf 1482805)) (node (lf 185823505596499) (lf 9372026965513663807564) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537923153974) (lf 90169080578056) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10330428900450345598984) (lf 7895891089861657165840) (lf 15570108466) (lf 10330428900450345598984)) (node (lf 8389107771) (lf 7600959370658021179432) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 891801246301208588) (lf 14564368585) (lf 14564368585)) (node (lf 17114816759) (lf 747674507313201164) (lf 17114816759) (lf 17114816759))) (node (node (lf 1319071) (lf 7822176175558769311768) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 8043708252224643252268) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 10335821850) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 7748515294555805351950) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110511187370119) (lf 3359063) (lf 747682203894595610) (lf 110511187370119)) (node (lf 12684992653) (lf 9297933718055750565916) (lf 12684992653) (lf 12684992653)) (node (lf 6241755205) (lf 7896134305132256542774) (lf 6241755205) (lf 6241755205)) (node (lf 9150666052578913616040) (lf 14093918290) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927837190414786694) (lf 878288798956634136) (lf 9076743930354720194596) (lf 927837190414786694)) (node (lf 65424633258007) (lf 8043699237328807100446) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530437) (lf 9298239996915272777818) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372063017957968232630) (lf 9076680864566774104072) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10404224882845128286218) (lf 8043492064049366286352) (lf 9224416979728653418564) (lf 10404224882845128286218)) (node (lf 16980091037) (lf 8043735271623384268840) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139035) (lf 747686058359308302) (lf 138003542139035) (lf 138003542139035)) (node (lf 3187075) (lf 7748524300655548481548) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682631073957) (lf 6715398552731947221016) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377215173) (lf 7600869301964008489006) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 1044925280483049505) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326247) (lf 9224416950041839468558) (lf 3326247) (lf 3326247)))) (node (node (node (lf 106507) (lf 3178857) (lf 7748515301152875118618) (lf 106507)) (node (lf 11745419407) (lf 9297996768450533867548) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 8855337977568157040698) (lf 14027448519) (lf 14027448519)) (node (lf 17114734823) (lf 630578717978099720) (lf 17114734823) (lf 17114734823))) (node (node (lf 7674638256168252850316) (lf 963877533244899358) (lf 7748515307749944885286) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 7895981175048344272936) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003799) (lf 639585922534457352) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058409375531192) (lf 5682236762817187397644) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 33537051025421) (lf 9372062961325334003728) (lf 137454523727976) (lf 33537051025421)) (node (lf 12819292335) (lf 7822203208151649861676) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 141297579147286) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 9529638926) (lf 3178761) (lf 3178761))) (node (node (lf 1035927981128999046) (lf 7527091320773662916632) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486466157489772093634) (lf 9372080992216517935150) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 23757406242) (lf 1157533967026012198) (lf 23757406242) (lf 23757406242)) (node (lf 3309875) (lf 891802890870751254) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 11074084997) (lf 3293509) (lf 891820483057057814) (lf 11074084997)) (node (lf 128104447402121) (lf 9371909843336049639448) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 9371864822732938641460) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892519) (lf 135250735710258) (lf 1892519) (lf 1892519))) (node (node (lf 918820095555379332) (lf 3473785) (lf 747687701452734500) (lf 918820095555379332)) (node (lf 11879702673) (lf 7527028273677414498334) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 9371864833728054919240) (lf 14027448465) (lf 14027448465)) (node (lf 1974481) (lf 6125012661583527231496) (lf 1974481) (lf 1974481))) (node (node (lf 954862087250788484) (lf 1144046255204073507) (lf 1044942872669356082) (lf 954862087250788484)) (node (lf 67623924949019) (lf 7822239234749645635624) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 17248092168) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 7748326142271943819276) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798350) (lf 7379409281792660979736) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 7600959372857044434988) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 738675003700289562) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 7231871352502177021966) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3391821) (lf 16509747222) (lf 22541666230281)) (node (lf 26941055082509) (lf 7895918118056491204636) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181279243) (lf 7896044233139708969014) (lf 7181279243) (lf 7181279243)) (node (lf 132506789388457) (lf 945864784204152902) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593105864873598986) (lf 3408255) (lf 7748515306650433257508) (lf 9961593105864873598986)) (node (lf 1387141674337476658) (lf 7379535385880762466334) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 133605361377491) (lf 9372026966613175435342) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775538391) (lf 7748380183268449107976) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12416393353) (lf 9297843639466133225488) (lf 16778215474) (lf 12416393353)) (node (lf 4094009373) (lf 9150485872852442087464) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 10805673996) (lf 14564270233) (lf 14564270233)) (node (lf 17114783935) (lf 91268860657676) (lf 17114783935) (lf 17114783935))) (node (node (lf 303139) (lf 9371702677753190219800) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 8043744281021662281772) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 747687700647411745) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 9224254820455253835790) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92919001391241) (lf 3408225) (lf 8560036932408750424090) (lf 92919001391241)) (node (lf 11611185293) (lf 6862999529118679597084) (lf 11611185293) (lf 11611185293)) (node (lf 14027432077) (lf 8043744286519220420662) (lf 14027432077) (lf 14027432077)) (node (lf 16980517069) (lf 15570313320) (lf 16980517069) (lf 16980517069))) (node (node (lf 9346855575561) (lf 963877532842246168) (lf 9224416962136467374116) (lf 9346855575561)) (node (lf 135802505322663) (lf 8855419026968287068190) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916741) (lf 9372081016405773746266) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 108860778528776) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 7379481334988652527632) (lf 115462009143366) (lf 102815008792731)) (node (lf 4228341791) (lf 9150566937645734903848) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855771) (lf 882794047180668942) (lf 138003407855771) (lf 138003407855771)) (node (lf 3252619) (lf 115458116829196) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 7600842268271616311320) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 7822257252446690033710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105567) (lf 11007172644) (lf 2105567) (lf 2105567)) (node (lf 3391789) (lf 738675003700232214) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155085) (lf 3285391) (lf 9224254827052323602458) (lf 1155085)) (node (lf 1433743) (lf 8043708243428550230044) (lf 1433743) (lf 1433743)) (node (lf 13893165199) (lf 8043699252721969889338) (lf 13893165199) (lf 13893165199)) (node (lf 17114734767) (lf 6051171642093026263048) (lf 17114734767) (lf 17114734767))) (node (node (lf 1728659) (lf 918828887084204067) (lf 9224254833649393369126) (lf 1728659)) (node (lf 8120639513) (lf 7527055300772736909352) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 738665108095639560) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 7231763265011608305676) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10478164998020239958028) (lf 6346382606463792283672) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325167) (lf 7600869300864496861228) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 141298384551958) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 6125012664882062114830) (lf 3178765) (lf 3178765))) (node (node (lf 31338833174565) (lf 8043600154838469885976) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 7379535397975390371892) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 1157552658723962918) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 1107975676205760534) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 13221601413) (lf 3227975) (lf 1107993268392067094) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 9372026936926361485336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906181) (lf 9371900851529957670964) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 891820489163980868) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3244411) (lf 8560036937906308562980) (lf 1171471)) (node (lf 16174686381) (lf 7527046288075924013086) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 9371900862525073948744) (lf 16174948553) (lf 16174948553)) (node (lf 16577880275) (lf 8559982879317617229832) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836387863) (lf 5756068777307456864272) (lf 1044943972181000242) (lf 47830836387863)) (node (lf 16845873339) (lf 9371765736944066543656) (lf 16845873339) (lf 16845873339)) (node (lf 5973385241) (lf 725157614727577612) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 738667308058443788) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 999903581619609754) (lf 8855148807692109463576) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105535) (lf 9150485875051465343020) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 882794047985975322) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 882783596854001678) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1188972293469110281) (lf 3162451) (lf 738675004639838234) (lf 1188972293469110281)) (node (lf 1351112876580175884) (lf 9297870667660967264284) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 7181393931) (lf 7600959378354602573878) (lf 7181393931) (lf 7181393931)) (node (lf 136905372803241) (lf 1157552660871446598) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96217938927759) (lf 3539327) (lf 9224254832549881741348) (lf 96217938927759)) (node (lf 103366442524836) (lf 8043618172535514284062) (lf 103366442524836) (lf 103366442524836)) (node (lf 8929206032956583854226) (lf 9371927890719907987540) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204444672183) (lf 891787497708077064) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 17044376608779) (lf 6862891436130552741904) (lf 108864805060676) (lf 17044376608779)) (node (lf 12685107373) (lf 7896125290236420390952) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195859) (lf 1125988426924900364) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056893) (lf 1044912086343630860) (lf 1056893) (lf 1056893))) (node (node (lf 29140078370853) (lf 6862963498122637312024) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 9371927868729675431980) (lf 46734412161093) (lf 46734412161093)) (node (lf 778273) (lf 90170758414372) (lf 778273) (lf 778273)) (node (lf 3195173) (lf 9076689875064563744782) (lf 3195173) (lf 3195173)))) (node (node (node (lf 6198790635083801870468) (lf 3514795) (lf 882790193923768346) (lf 6198790635083801870468)) (node (lf 11142112670088899641358) (lf 9371765730346996776988) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832738445) (lf 9298140897932261146678) (lf 14832738445) (lf 14832738445)) (node (lf 16980418733) (lf 1157562558757945448) (lf 16980418733) (lf 16980418733))) (node (node (lf 82208726765350394861289480) (lf 774704900767768604) (lf 882796790993535014) (lf 82208726765350394861289480)) (node (lf 135252279746726) (lf 9372026940224896368670) (lf 135252279746726) (lf 135252279746726)) (node (lf 1761367) (lf 9372081032898448162936) (lf 1761367) (lf 1761367)) (node (lf 13872528070709319761976) (lf 9076743914961557405704) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 102815008776339) (lf 9150404794865009737744) (lf 9076843028238220197958) (lf 102815008776339)) (node (lf 8523341879) (lf 9372026945722454507560) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967399051418) (lf 945844441963970574) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3326211) (lf 9224479999337111142412) (lf 3326211) (lf 3326211))) (node (node (lf 1324087979945549858) (lf 6862999526919656341528) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1468220762757857351) (lf 7822320302841473335342) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105565) (lf 1125990074983677985) (lf 2105565) (lf 2105565)) (node (lf 3522861) (lf 945840589646282774) (lf 3522861) (lf 3522861)))) (node (node (node (lf 42334217707533) (lf 3457393) (lf 9076689881661633511450) (lf 42334217707533)) (node (lf 3288719405) (lf 8855419025868775440412) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 8043744288718243676218) (lf 5436465225) (lf 5436465225)) (node (lf 15503843503) (lf 7748272096877392019464) (lf 15503843503) (lf 15503843503))) (node (node (lf 14295441555) (lf 1144021519950659638) (lf 9076689888258703278118) (lf 14295441555)) (node (lf 16711622839) (lf 7379508369780556333096) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 747686057956655112) (lf 135804653068499) (lf 135804653068499)) (node (lf 13946306040904549089338) (lf 78074720927756) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 12684861581) (lf 6862891440528599253016) (lf 12684861581) (lf 12684861581)) (node (lf 516145) (lf 7379517379178834346028) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 107760797122582) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 7748326143371455447054) (lf 3244303) (lf 3244303))) (node (node (lf 57728185999399) (lf 9371783742546483036184) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874311) (lf 7896044232040197341236) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908965) (lf 1157560355305472038) (lf 1908965) (lf 1908965)) (node (lf 3522875) (lf 891803990382395414) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p31964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d142f285d71c86141c2768c5ca50f35943a285e907660ec468b80f101ae2582942c3a7073e12d41934d558d423552941c07308894a060fd8b5ea4ff12bc422c003108a21dc3ac527d8c261a0a93dc61507e91dbe44d876ea4f3471c0f04d558e8e1d14386855709691f3e3e78d5507c549de1658db4a4eb03e400852738e8a16cc2f652718c7e1bba937c29b03920872527d26f065e0cac527526f94960ce4537526d8e82145c2c885cea4d7145c3a082eb06b61aac1ca86dd247a201a1fac3b907e9494e24c9252a47748ec0bb52698e8a1a12933c4930022490c1db8426a4cb0e7c2eb81a082b7056c00852638c020f62459c8b30b9d49862e788b30999497e2e78729245a215292ec3bb0a0d496e0d8834106ce0ed292cc60903a5494e1e48426a48b0edc2d392532489495e0f2821ca4ab0f242c18460a4a715ec2be83d8900b20141ca5245892649142f65251897612f4350855ea49f18141eb524d81ea058a925c21d044e18440f85249876e0f5a917d22f0729491e0e48226a48b103423d524387720fa400846d381ea0442367c6cf0bee1b4a920c76b10c148fe0f182d8a47b1d94449523b8b9e1eac4548856a46f159c91b5213a42605ca11cc395047220145cfc8a90fad13865cd8b9f0e82138291bc591246d0ad61a982b4a47306c42c58093030148de28984a70b9e1324459c85710bb22a4425476d8ed221742e7472d8b9e21543b688b30e5948d62e9847aa4670fa4019523185ce1ab41ca872d245f200c916c8b511651e3644e878ca44b151486842b586520b9c1538395244a0ad2915c8a90fe548a611280310851489e15c8395244b1fcc4548804a41b0d9c1b48dcb806248323d1c8890f45371e6e58dc70769488e30083d68c87190c3774d259a4e34941da522186ce08ca90fc1b323c217941da521d8d3a17f290dc1c924330d1415f52178bfe17f20cec1af033948561e4842aa4271ec41ca8769101548460d781b31319483e399868485770aec10481d2a3eb0edc8fa520d8c3a07c2905c53323c148260d98537027547860d9813a8f8f47843e35207a3b6210a900c0b72402207a902c33b23f5480e30985fc8f931f24900c8890efd138627484e10b9d47fe39786130da947f607b80108fef22d43fb43ef87720fba396c73d0e5947ee39f8579072a05dc40291f991521eaa8fbc691072a21fc4408808a3eb135c25f51f3915221ea44fc889113d47c61298094a3df0edc20783eea3db092c04a484f916a213a41dc8b5107547ae8e381dc90cb21942f751df8f961e3e43b878ea3bb17a41d983b1012203ba592c74b0e922c9c5908621164946e634f91b88fd71fac1f051c190a6208a3aac755000546de8d387c4a36b46743d151b1830605528c7c0030eb71d743ad4e0fa31e0f823b0c7610f9d368e3e78d9d87ca35563b08824896b075c25a869d0c2646e23d0c81d07c912d63a587470e8a12d42f885f30d061a14386870f08c6096429d830d04ee383c6d18d9d1aaa01c46bd818502aa02dc3d0877d913a1df2707c4b51c321d1c3a285f30e1e0c343a585f10d0a09648e08db4896b1d2c3a38745096a47aa6dac1b9236e078225ac74b0e8e1d1425a91dc9b4706e416691b1235920c60dc874b0e92191432383f703e60f840ee87eb9046214c3e647578c1619123a9c4ef1b0112d629d84631c1e075c1cf83ad05b61d2c3a387450bd2177c2eb855b07761a84387830d0bfa1854305847b096a391c6d18075235a1fac3ab8831234912d62ef85d70ab612d46da82cd0ea60f942798d6e9c6700640084753837246d440e44b58a761d2c3a391df1cb601d425a83e1103a1d4c41791a4896b0eec1fb83fb080638cc68d8019004e12d41eb51df837246b416687e90ea61f1c40e81df07ca0f842798d8918c71d2c3a486250c4e318a707ce191b3a1d2c3a3874523be383c1dd86a10e1a1c3c29d80750bfa18548f691cd0d1147b6705846323da20bc3a9881d07ca13cc6bd51ed8e961d1c8d2d1a50885477e8ef84a50bbe175c2ad51eb8d061a242fb91cd0e1d47a627591e787ca479625791e3903a478644e8840a3bf1d2c3a3874523bb1c4438685f7239a1a128edc889106147661e391d790221d3c3a6c74d0005475612581d4a35b06e48d647c38ec21f0a8e9d18b107d472e3a587472395461e0019187038d474616684eb2389211e429884690d317bc2568869239f21dc42251cd8452199a8e5c24d0ccd47262078644a38f17bc3e3889d10c9471625782ad2387211c42987eea3830b348d751bf83f6077a8dec1b9059a467e2f7919f055946ee00f8010a3731d243a283ad073e0b6436644b5896a00428dbc7c7236b1d4c3f482aca367008400851b183c245ec3f451af8596364a8d6c2cd055946ae43485eea34703dc8d151a98fce469e44d87bca34b112c332477791361dda8d1c02309ae04628bed17d106146863a587470cc9467e43487ed90ee1fb28cec8890ea9466e02580f0a33303a401380cea32f45fc224483390a620ca8cad17f088d464e0178010a2ff45fc418519187ca463e8c0882ea31b20b48c5c89b102146263a487450a021b2a8c3c7bd11361d328c2c0270021460e4329181913a20728bfc75710cf219c2f7517d9112219a8bdc89d0f8d45e63a5874504e21a128bbc1b903c10aa60dd82a8a2eb0ec41d681e3043d) (ReplayFast.packedGroup 6 0x39446c784ed199111963a48745123603ec08380c98022390c71785e90bca0324027842681931d2c3a4874519560ff41fd8d171cb2013432640c1a58a130c3a487450bd20ecc1d883b70046181422e83d708ca03040d581ad144225bc02c80f281831d243a2846500460edc261860507ae17941d680c10a26147c6648a21018647840278010818f22d43da40c38bca175c07b850681831d243a284650e96336c962845d00460ef41db85710e7617a42f285df0bae4b2c96684c91926031c2e78481091e1c6465c896f08f6030c060868500222b8c30980f501ee297c2ad8505151a33546648141094e369a063d2c5076e0ef401184652596130c30283d724961d243a2874b0bd217942eb80f5018e335429f8ae30b4232e423d80110192009c342860b085114fe07a85e5075a05640088113009e4782063c7490e8a17a42eb85930b2e32e4571847b018e0042264c3bd258a11941db802325964b3422e85710e921d1439d85df0bae4b3c54692d30b9e492c09e81750f5a1ec43b28769109a22bc264871f094a1bc429f855919a9492e2b887490e8a1cec2ef85d725aa33542ad855f094a1bc4264871f2496213296ac7490e8a175c1d9839f0b2e067c57152d38e921d143a58cdb0e8e17a42ef85d7074e0e7c240848f0e3232e44b7847b01861a1400885f701ea4b4607b83270ab61c32967c7490e8a1cec2ef83b3074e06040ae815702b6335457187190b2e173a966c5710e921d1439d85e50bbe175c42b87631096229c264871f094a1bc42ac8cd5094e141c66452cb8e921d142b8873b0bca175c1d3833b065e0ce45468c93178e48e40ae815702b6335457185970e32173c91b885719921d8c42584c9094a141a38cc7450e921d2c66d85e90bae12042478cb912de02f423d446580460edc261860507ae0fdc962845d077a112c2b8873b0a3a1334425884d0ec61d9442b88ab0e421c641c3873b1c8634ec037865108ca383c222446588ca119c2e752c589864b14964c3b725854b1648592c51c5d4b1e72187450bca175c07b8e510a0e363c2768ca0a58b1d1c3a5866b04a6114469d52c38c0a4a52931c02324c5342e09a8d0b02ed221e44e8886a58306dc0dd8dc28eb31d6400152bf8e921d1430c86cca55b0054008522b9a0e1014956410f821e48aa95ec10900214aee3138b5ea573188c59c52b78bd21794215874b0e921d1450f8a21255e282a95ac03b1a254ace3a387450e92337c3a58cdd0bd217942158cad0c4200e468952b18e921d1c3a28cdf0d56332a957c6211a0e38b4956c3fd1c7d4aae3a587490bca17a4213864d0e8a32ac5108b63007a341a8d7c74b0e9219343a28cdb143e2d7c6548627007a344a70cce19235e37fa954c74b0e9217a42f283b1075a087421386110c894a9e1938232a54b10841ea52a38e961d2430882170c8d4a861658054a53f09bc0f6478b8ed61e2a94ec0371a254a6e17b9290a307460c2f7522b820a00428f9d1f30fad48a615c922b0f2d45f62928134996317a42f283b1075a01449144caf8c061d2c3a48611041a191a431c8630bdd30f62f7917d0889242e3a3874b0cd61d144858749196232bc1268c3ca53303d40084c3d8e8e1d2c33582351bb646842ff86051cb238bc3108623078630f40e14d0b8f5622a43cb464f8ece21fa326c64f0be21932683cd0b1a0e0fec6894829910220a294bc3b1075a087c11280172309072e3a5874903960724327529580460f62949c0e725231e143b28799026923fe8c5881a80ab015447f85ff1cb14a36148848f0d254a2619a8720a50f2244942c8a9114d319e2f483b30762024407948ff91fe015472c87490e9631963058646987b1f0458fc853102d23fe47f87490e9601543ab8e5891ff1d2c3a3866707620eb48e5825311fe34ec0289287005a087202ac7450e9631943a48c670c462c7c30f83b1075a4a1402a91cb044d01563a2874918ce1d2c6328623163e30f4310805518954a1661e87450e9631943a48c670c42312c3118b1f0c3e17a42f2860508560156028805501ee4a32925c895115530f63a2874b18ca1d2463386211896188c58f861f0e8e31a439d85e90bca177c1d683a7187a181430384dd08560afc62a803500ba2fd428e857113f20cd41788ce50e4222c409a879f8ed61e7a61ec7450e9631943a48c670c42312c3118b1f0e8e31a439d83ad0cce199490d8bf5066a30f41de83c918aa14742b8872111561d9442684cc987b1d143a48c670e9631943108c4b0c462c7c30f85e90bca177c26e842b00aa017408d81170126297a55ac5ef1022258644d886291ff258455a8e430e8a23fc2f485e5002200540118d171c5e109c1fe8c4a956b03dc9444a5f8bbe0ecc1d38c3c92c31d142ef83b3074e258455a8a5f187b03d40c04ab58e8a175c1d9839f249630f407a8db10282067c55a524b8e8a175c1d9839f01ea36c49428d8f033e37ec55a861d030a07c41378d6492c31d1447f8011249634ec3a285df074e0ecc0c08a5f0bd20ec400a802301e6258403e84611899492e09e87450e8e31a4672873b2496297c2bc833b251f05d4945c7b10ed222bc390524b8e8a05e469d928b251a041c92589f8a51b1d1447f8010a49734ec3a285e907660ec41d680150042345c079928712c200dc58f821d04de492a945c02b005e4a1a944cd8f1ca2)) (q (ReplayFast.packedGroup 6 0x224c44c87650ed21e14403879d01c60e540c881308ecf1d143a58a1f0bca00bc01392530f5a32a21f5c7450e921d2c66d804f143e0bdc292873b07d600bc013802d07da187c36f87450e921d2c66d804f143e0bdc29281ab00ee1d1c66e85d707660eb41cf889111321d8c3b487ab0f3a079c0988a8902f21d3e0cf8adf023a119616c805487db17a42f283b1075a089421491ae87d71d143a5804f143e17942eb83b3073e068c56f83ed023e331c1f5850d0d4a1d143a4874b19b6013c50f852503561d1c66e873b018200d436c43ed8e8a1d243a58cdb009e287c17b8525035601dc3a38cdd0e76177c2eb81310f2e1d8c3d588a703ce1c7454486f102f2157c6b7854919a10fae3a587450bd20ecc1d883ed00560fac65b80f1195225b401c80a519e103fe48c8010809f0ec41d683a7073e487c00980770e961d143a38cdd12321d2466d80ff002201340278465008e009c5af864d0e322b7c4b682f519c636246b0828d032206149028da902f22a2207fc3b30e8e1d143a58cdd0e76177c2eb839f01ea03dc07f80fd01f6067c6608c2b15122b7c2b8833519ca079c6d887b102861da466888af0aba1bc438e46d985ee1b6c349c1350cc322640e5c85f0f3903063a587490bd217940e58427018217fc32684c9049a4aa2060c0c11cb1145e30386668183177c0e585e50e8a03042f484270192327c26e80f70e9232ac483874b0e8e0ec41d68719044e089401086071a2e19943338c6704ae259469d80d70cc235920e5c74b0e921d142f485e50bae0ecc1d883ad076e008c30281cb08520f5422e80f30a2e336c655896f0d8e2d8c11286170d2611ec34146c78c4a4ad228bc5e90bca072c21485d707620eb428b847b0d26089438c8e588d271d2c3a2861704fa1a1228bc5e907620ecc1db8605004617940e5842907aa117407983d709ae1d2c3a285d7075a1a0c30986170a0a089438c8e3f1a26392472d84eb194225ac01d8b54839718143a5874907620eb40e586450c9a18448e5821c8397181406087490e8a17940e585171985198601680108397187c060874b0e8a1cec2f485e507660ec41d681cb0cc2242c22e925301e6330465e8969091e0a44349887d0eca224c36c874f05ee1b1a3a7c73b0bca175c36e86a50a191b663a285e5075a1494363d1e114291986302844b2341079e19d8176839703040f3861f0c0a17940e58517a4a646820e5c4df076e1d2c3a387450e7617a42ef85d707660ec466092c308ba03cc4b481ad091e0a44349887b10fe1d8c3b387ab10b6072c65f82eb0ab2156c387813d02ba29ec2bc833b02e90bae07b84bc83cf187c302874b0e921d1c3a2873b0bca17dc32386650cce494c6338cc112d2123c148869310f621f43b18765114e224c17581e719790bae39d85e50bae145c28286a50d8e015417586d88a2f1d1439d83ad096e32fc90d856b2512307a0f3c7450e760eb428b921b183e0bc436f41cb8ad649b2064d22b1a0e388c2018e2c8183030406481cb03ce17942f484270e961d141d883ad1a2e38bc72183fd19524b1c330874f1672089c408c5ff25511d3e3a5874903e6188c3268e588cc31d1448391b283cf072c06480c1258a1d142f485e5002a079c2128e591c5e390c1fd8907258e0042145c76903561e7409a41e78bfe4a8c2258e2f1c86079c306828a83cf4a8c6fd81b919ca187c3a587490c8a191c1fb81f30432376c1e18811102e1d3c3ae87c510361f040ef81dd07c607140e1827f066a49aa0e5c1e703950a2e6fd8d8f075a0e7c1708e6305a601520f3c02903cb0eb41cf8d8f1bf6385416c92a083970324060874b0bd217941d883ad084e072c2648e590e3208940f381e524d1072e2f483b107660a2c07880c10bca032496284c3075a19848f081ca8e331d2c3a287190c424aea38cc74b0e8a4ae465441cb8bca17a4213800b000a1d2c3a481170e3219340e592a88e3317942f484270e8a4adc38c91af255e25942708b388e330ec41d6924689c3188c94e428b8016001406480c1258a130c3a587490e8a17a42f283b307620eb41d3839f013e009c0168427243e044c08b828b01e6138493791af0c9a4abc4b28b390c46344c01b92b689c317942f484270e961d1c3a283b1075a132433382250c0e46bc68b8dfb1bb64abc0fc8b3885170ec41cf83a7075a487c2f285e9084e1d1403b8093011e132495b8225235e4abc4b2848f051513263a5874724950a2e0d6851d0e961d1417b828b01c2038c01c829119510a2e0d685710e921cec2f285d70f061e143c387630eca1d9c42588a70f32216c2658721026a04c425283390072141c27040c981824b142b884c30e961d243a28cdb19ca0324510851f099200140058113022e1c646d380770126023c0bc8bc712de0a2c48d87490e8a1cec2f485d70766499423d8ae31972168405285cf01c614fc42d52ab818e215248dc00b0e921d1448d874b0e8e0eb4013802d25564a5c937924b8bfe199a264d2c50992369e2f485df08c133262e78a8d8f32225442c47ad8072345a264c7490e8a246c00d84c9002114fe3b3878688cb17942eb83b3075a0e7c8f08027034504262eb83b3073e067a064c7490e8a0304232891b098614fc07e8109019114fe3a487450bd217947178e430992046400a84271a2e0ff465544c99c861d243a280f70186) (ReplayFast.packedGroup 6 0x1d141d6839f0f69224e4b884e116c9213617a82f716ca017451147b585ba1ed2425ce491b1220c62768cca8fe731a436786da8f6b1b6c63440fd81fa4af23c3c6310bf905ce0d680a50b42038c3c08787116a22043da87af032e0dec0b947bb90be1ec644186908d8f013c3a387450bd217941d883ad044e10a45b286c719591eae3a387450e92337c2f285d7075a0e7c28482dd1996015435581231b251dae13780d283cf15e494581e68ecb0ee400c841107a91b6e3a3874525621b6c665476381ea46ca330c1ab05ee149409886610dbd1c7642f87b08db704846c946d98e961d1c2f8866681ff03fc5428a710296290207fc0ff158e050c64443ed8e8e1d1438843d78ed61eea11fc41100c5041e02787490e8a324c3118b2a81ff05140a08adc818337dc72d82cd1c25013e060804f07661d143a585e90bae0ec41cf80ff004e00ac0778d65034625b456f80a508f632da07fc04f0e8a1d2c11f8a890182005452f80fe8183013c69d80c10e8a1d2c2f483b10766013c079896d0bbe345c06b8d65020e008c23041078e8a1d2c027823f1512297c48c8011005a0792060c7450e9617a41d883b3009e03cc4b685e5075a345c0608b5f006e478450f40c1809e1d143a58d3b0e8e33741eb8ca901821d143a585e907620ecc02780f312da08fc5448a5f1232345c01c80d7143e3594083919287af1d143a585e907620ecc02780f312da08fc5448a5f0e8e337448c85e51a2e34ec06b8d65018200bc0088023085618ec8d0423f8e8a1d2c1eb8cc1047e013c3a587450bd2177c2eb83b3073e04f40cf8adf028633442ad84d71a7638bc230845112150f5e3a387450e96337419d85790e92336c39d85df0bae0ecc1cf851d047e04f40cf8adf028633442af855b0de2129438e88ab04731d9411c423f8e8a1d2c3a3823e866b008c00842b7875a0e7c16c861b05b908fe66e833b0af206a439d928e8473213426541098c0e472a081c04b0021037e30483d6812706a40bb404f9b1e1d1c3a2874b19ba1d2466d810915be013c50f82f70a4a01dc39d83ad073e047402a82dd0d4a1b6c44887630f56037c54481790125037e0d5857903cd024e3a287490e96336c0278a1f05ee149439d874719ba037c615810915be047402a83ad073e0b7435286db11221d8c45387f3066a006c0498919074e0adc00881031b6233042b8871d0de20c5c1f640df81be0eb41d38239195e0afa11cc23900360eb41d3823f057e182436c482380361b6612581d0847f08e411f80df012617a42f2842b084a00d430e86d903dd201e0d58d0a8db31d143a4874b19b6013c50f852503561cec1d6839f0db21a9416e423f8036024c0278065235d08e63a2874b075a486c5e183a7057e06f40848adf009e287c6c7823f0e8e1d143a58cdd0672042456f80df0e92336c0278a1f05ee06ac03b873b03c62fb41b0827f04711f5e1ca8133100e1d9e44a87988ebb006c94c410981261d143a589190036004407a81088e9f006c00844c9900e0e521f6c327191d037e00d80930e8a1d2c0278a1f1232037c008874b0e8a175c1d983ad073e03d43a7423f823a0152080c3ad074e0afa070cdfb1bb607e468b40df8e8a1d2c0278a1f0e92336c06f8767047e1f5c454882281bf0e7c06f80930e961d142eb83b303462b7c3a48cdb009e287c17b85250356246439d8035002604cc00887970f321d8c3b287d7100e08fc1f68101072a094c07044658c021912080c7470e8a1d2c66e833b066a2a240808c2a87db0eb41cf835d08c903863a2874b17860ec41d6828716be132410f40df812603843a287490e96336c0278a1f05ee14940d5807707620eb404f83ed006a004c074813312da017c030879908361d9410f87850496037c1448bc287db1d9c3ae83ec90470bdc29281ab0f2e04c21f6ccf51aee1d2c3a283b1075a362411283ec8ed31d2c3a286150d090fb61008b5e81c31d143a4874b19b6013c50f82f70a4a06ac39d80e1006a04cc3ce876911320fb430f86de87db1d143a4874b19b6013c50f82f70a4a06ac070803502661e5c3b187d71aee0ec41d68d89047e087c9408d72847f1d143a580770e8e33740de824b17860ce411f40e18e8a1d2c2eb839f076603840d18adf1a8636046bb804f0bd20ec407883ed0ece212c4b6860304b20294305883081c335dc6c0804f1126096407083ed0ece1d7630191ca81c3027c04987450e921d2c66d804f143e0bdc29281ab00ee245c01a801301d204cc4b6805f00c21e640f983f70eca07743c287cd01c21d74241882307c1224e3a2874b17da212c04f87450e921d2c66d804f143e0bdc29281ab00ee00d4074813312da1e6414187650f0a037a425c767049608ba3b3ccf51aee1d2c3a283b1075a08746b981f916bd0fae3a587490e8a0ec41d6860b0c8a180c92b868483231d2c086c7450d05024e3a287490e96336c0278a1f05ee149403b874719ba24641d683a701260e1419d833506722a246158bc302f2043491c808d121625b42448817006a00e401b8ca916be32c493781c924c618ec01892a881271d143a4874b19b6013c50f82f70a4a01dc3a38cdd0e760ecc1f585c10af215c42ba8a891982242c0bc8093011e2f0c4b682890ece499456f81910dbe187c40b8039006e32a46588b5e902f06ac94947ad8f3222543c241918356))) (q (q (ReplayFast.packedGroup 6 0x67c09d8ae514460fac240c3e70ed50246047802f082214843a3874501222d94047802f075a1d1c3a2891d076617942eb839f0ec6067c6c484810e8e1d14572808f005e0eb41cf811d07d631a41f3923f01a502462908609004a1d1c3a2874919be247402783b30bd20ec40f981d303a2171451184e112e203cc04891bb020a0f622e2c7470e8a247407e45218e8e1d143a48cdf009e0ec41d6822716ca188c72c448b8822089a232c74b0e9206863078191881e11920b9c61902e5023e6b2808f076617941d681910916106c09d808f0322122c20781090bca177c1d683a70342137415f852083431d1c3a28a230e8a1d1c2f483b10766023c0c8848b083603c44b885d7075a0e7c0d18ae5014602945f78cbb07ce332c0d0811f0db633d4634803705c2078c5b245218e8a1d1c511808f0322122c20d85e907620ecc07889710c3e1d2466f873b0bae0e7c68b866101ae34ec0d1801b15ca045c0c280f51b61122e0c88109011e1d1c3a2874919be013c1d985d707620eb41cf848b0c462d94113805b00ba25c451181a315ca028c0528bef197645d41f387f2891706443a38745076617941d6848b1446148409d448b8e8e1d143a48cdf0a4a122a290c191011e1d1c3a283b30bae0e7c00a805912e2068c6c48ae5030a02946d48cbb01ea490a245c521006a1714245452182121d1c3a2874919be013c1d985e907620eb407882271125122e3a387450e92337c17b8ce3009e1cec68981350d261eec3ce41918916013c3a387450e92337c65686211cb21d243a5808f0c1e19142f981910e8e1d1448e83f30c9a148407b8d170e8e1d140c8891d2559148604785e50bae0eb41cf85091a2e4afc10b82d889171d1c3a28cad076617a42f283b1075a00d407889710072120609d8a2287d71d1c3a28ccb023e363a0d0c69f114d05ce34f9188811f1d143a385e907620ecc04780f112e205cc36381a10c2245e20d0c3eb0e8a1d1c2f483b10766023c07889710d8e18043a58749075a0874632417389021d143a385e90766023c0c8891d0bca175c1cf8173085232bc0088763034218c20b9c1730e8a1d1c2f483b10766023c07889710e92337c0278cad0c42122c6b08d1301ae34d2245c3eb0c121d2c3a4875687d71d143a385e907620ecc04780f112e21d2c3a485e5084e0fac65680c90c061d5a240c7450e8e17a41d883b3011e03c44b8802300420fae2f285e9084e1d2c3a486c7102219320b9c1910e8e1d1448e83b30bae0e7c0b9848115c905ce3a3874507d62a3c03b804f0bd20ec41d9808f01e225c424782910e96177c2eb847b197602940b9813d0286335c2af84b51aa2185c34143eb83221d1c3a2891d07d61d3a240c75d03410fae3a3874501f6288c3a287470bd20ec41d9808f01e225c403b804f0522123c3a48cdf0a4a0bdc40b803716ca0e7c2eb817903422b9406180f709161eac36781e308f61202047c7450e8e013c3a48cdf011e1884656862316ca016c4b8805d0d2600d4027848f0e8e1d143a48cdf1446149417b81ab0e7604d43ce885f11061a3a047c7470e8a1d2466f8521109a14841f587450e8e023c4b881ad006a1ec442f879d0e92337c3e98b6500ba45f451147d383e61d2c3a4860b0bfe191a3d8c5210b8a1a4c027873b0f61023e29083eb08421a4c01a81910e8e1d143a48cdf076617a41d8805301de016c02c807716ca288c17a81ab0a4a023c48c8cc512d22f240468a8f121604d4199879d185e217c08087d3037a081a4b4c7470e9608d433549198e8a1d1c48e85e50bbe47f426e408f8e8e1d143a48cdf0a4a01dc48e85e50bbe0244047801117922a3c19b890b198a03dc26e490b8ae6201a2e2c0350e8e1d143a48cdf009e0ecc2f483b10b8a1704247848712e232cc077805b00b20244047807716ca288c5e48a8f05ea0cdc40343eb8bd21794290842500320faa349c04f0e8e1d14147829116ca016c4b8463189162b92290c7470e8a175c1cf83b303462b940c8891d0e961d2400a83eb0c9a085c008848b8e921d141d6839f01ee030c16c86cf0f550fae3a387450bae0e7c1d981a315ca064448e8d611b12061494c8da883231d1c3a2874919be013c39d83b30bca175c1cf8191195a122c310852107d600d401581a315ca242c71f8d890d26288c023804d12e22d9414882f50d2221fc44088970c621b72349c1a70e8e1d143a48cdf0a42013c310873b0bca175c17b811f1996143435286930db9242e3a387450bae0e7c1d983eb03462b940d3802b006a013c3a48cdf032232b4310848b0e961cec48c864d12e201341488a230d221d1c3a2874919be0bdc290804f0c42122c39d85e50bae21fc441888110be225c3cd882b0dba04cc20486318d4a13cc48543eb809e1d1c3a2874919be06446568621076617a42f283b1075a03c44b8813b144600e4689874b0e920fac32641918bd2175c0c883e908f512063a2874b0d1106463a387451976120448d8971076617942eb83ad073e04ec0d18a2315ca0294678803716ca32c431881908903013c24087450e8e246c4b88291035a1d2466f873b0766175c1cf803500a2068c5b28ae50c46029434880e511061e2642f878892370ecc2f483b1233524663a58749076617a41d880f10096012432649178522123c071490b8a1a332a453c7490e8a183436547b58e8e) (ReplayFast.packedGroup 6 0x25b63a58749196a189464d46db850a027c2f885d70db525863538c52914318544b0488b8fd246b2408c8771115071e0db81c68fe721dc45046db8db646823a9c3b30bae0e7c0d142b78c2a0ada282c2cd10990ade30b82b70a091b663a587490fe51a263a5874910211416344839f075a0b6c2f285d70a0a0a1404f83b310da068c3a98285013e0ecc2f483b117aa2abc33f8c4f014a257407786d912d7094c11846d98db22f52344c5d7050a027c3a587450bd2096434449618bae0a1404f874b0e8a17a4344c47b0d110a1630b8284855b06ec15647bd8bde25843de42858c2a0a124b4c0150855013e3a48745009e33543118b5a92b3177c2eb855f123b03e42ac47998f32023c3a380550f321bd462f490b8e961d1c0278ccf0dea320a142c90b05092466436884c92171d142fb87470e1e0c9425a8dfa914f368c8bb47eb8fd645da36cc2290db1226632880750a921122142c6130509212e0dd919e8fcb042410f42b78e921d142f285d7056d1f4e6ce87f08f5706e493c41e183c21d6e001875b0f991e862f780030eb621aa142c39f075a0b6c425874b0e8a17942eb83a70c1609dc344823308c60c34193813d0f4205840af80f90a1a21b402a82850ea71eac3a98e468f5722643e9428597aa31645578c5706c60a140d38597032e09843dc885f0fc91e861cf83ad05b617e494b87ab10da21346fb8e5b1c2636248d687e9113a38fc27987a09097184c6a883ad073e0b6c30581b910963582367c2591b690ade15b85070d9d1d4e3a98e3a913313ac2798d8490db21b46bb8e19059e379a449c7190f75223e38c874b0e921ec437a8b251916189c63747b18e961d243a387b08fa739542768d928e331d243a2804f0e321f4c3128caa90fb0f9440ec003103a22743a8484d8e961d244268c63188e188c624486d9c320b341698d7a909b1d2c3a48b1b163a1884588484b9aba35ac3a587490bca175c6a1850d05a613cc62d8c590c4618842434831a38e077a408cc591632188c62d47f3968e2d243108b2e8fa71d243a2871916c51eee1d6839f05b6030402a47b590da17ba3d8ccd916ba189c65347ab8bf217a42f2842508521e760138e328f331d1c02a8c390de630ea047c6f90dee023a3bfc1b923d51dae3ab894f015e25623abc0a5014e2a9a034c185016e000c8ce877e80cf01a4002806682770a74077404d809a04ea36ec4a3054a03c236dc49108f51b1e24c857d0bd91a463a186908d27128407746618e8e0c1437540bb8176056a318c33b0e3d046e00c86012549045608d80070229171630283d48a4318141ec451d877e121422944818b9e4aac0cc425f8a32047c0984177835a01f42bb817683cb06a419b807b02ed032600191b5029d024617b85250b9e2a34098408f8e8a1d1c0648a23011e0244013891d0766175c1cf8015002203dc07a819f15ca07943d5861b04de07b402b80ca8193023c0488027006a027c3a387450e92337c48e804f0e760ecc2eb839f03560bdc29281350f3a1e6442f889511321e1400a801101ee03d40cf8ae50f561a9436e86210c4632b45b2869300b625c424780e481231d143a385e907620ecc06480f312e206b43a48cdf0bca0eb409d8a2305ee149412f88950f3202446568039026902463a2874707660eb42f2813b1446097c44a87990bd20ec406480f312e21d2466f852505ee06b40488b65006e04d2048c7450e8e17a41d883b3019203cc4b88091075a179409d8a23256618ec2f485df08c2468212fc7450e8e17a41d883b3019203cc4b880912566187c027873b10fa4a32064c08f01221d1c3a2874919be247439d83b30bd217942eb83ad073e006c064875d002203dc09d819f1a2e288c57281ab05ee14943d586a504be32b4213842b0c3e1b7444c885f0f3a04c408e811f18d2332c24082d884bf1d1c3a2874919be149417b81ab011e027c027873b075a0e7c310803d0dba2d944478899116a217c3f0879d02620474634923f05b22fbc0eb828506c2097a064c091011e1d1c3a2874b0e920ecc2f485e50bae0ec41d6802f005a109c09d8cad14460324326821d0c061914306850d0f69030e34e870e8123008c3a38745123a030c0488010890f1f3c0ef40918e8a1d1c1d983ad011e1794013813b144600b404884650c3e1d2466f85d7073e0b6463484870242332c283850d0c1a46e2243c52505ee06ac39d81311af635dc3ce82cd10be226436e40c38122119430087470e8a1d2c3a483b30bae0eb41d3839f01ee03d4061819f15ca1eac30688a70d9e191c34e923f254d0246047809f0e8e1d143a48cdf009e17a42f28091090e331428e85210c42188c6568b650852016c02e80350d2625c451181ad091e4a6c072452181221d1c3a2891d1c7e008c2e285210021171604787470e8a0ecc2f485e507620eb4013802d1a2610a4112813b195a2d9401e8a22890f02442438e3f0e8e1d142f285d709ae39246c485071061148607b80c31095121e048808f013e1d1c3a2874919be013c2f485e50c42188c6568b6508520f2402d80350d26017465989711446121c270c1ad05ee149494880e48123013c3a387450e92337c0488cad0c4239621f5c26f046502463a387450e92337c02784110a4202443118b65011e00bc3a38745123a1d8c1d683b1044a023c01787470e8a0ecc2f285d7073e)) (q (ReplayFast.packedGroup 6 0x341e17f86ea95c711bc20983f085c711a457142df85c60e6416f4ae395c60f8267ac30d235933c612c917699cb08040ef4ce38c02103c1ea4cdf81ee135425f4cdd89ae29c266dc3090dd5335e10d86ea99ab152c2a885ec99a3007c1ea4ccb85a625ba663d1a71955331635084c09987475c1e14cc188d247041f24cbfa40e12b265ec7ed055932ee308826b042207b265cc52d0a1132de169812a996b46341e14cb3803210449244cb185ee2032657c60f081e0fc2656c02307a532ae0fc81c2995300645384ca789220f52647c60f191d32860178f6899370b4c8bb4c9990821e3409548898f720e523fec81111110b463dc87fc858f0b44163880c9927008c1ea4c8f881e0fca645d18307c531be22584c307b131a629586ea98cf0edc30085fc98cb00540324c6387ee130c9244c5f83f21dfa358c6b10c4e077a62dc3fb07c52d1e5a3872a98b3100c1f14c53880a3a6a58dcb1b0bdd31461ea83d907ee130c1f191e30955313e8c78c498fde0aa2623c2fb05b92b963048ae4987f12740784c3b8a72045a15ec2bd03a930be38085fc8e631cc4341489191224a1438f445b88b60f62615c0d7010d2fbe1fe83e297db13ac2778fee97ab37144064bc98406070a5e3c4491787137c23183f496cb0964346868696c7035c3aa8779010d2d7e8d481c696bb221c3584b498c9e1a3a5a3c76d11792cae3f1875e963b05e404e4b1b908e12aa572c02503a92b8e22283f708960f5256fc751156746041f14a2381ea288a454c4110056018244ec545095d226e23483e4912b1a3c327885691131acc25787270a761c52440c35f246121de0d4923a90e306a4909486f876e493a048c1ab0121079e0d481e690d70eec9284861835247ea42fc1b923a108fe00c823e84bf06ac12f451d8ade1472318c73f0c61214e3a0928890571d24938480f85f648fa321c7490c851b7e3a086de82eb06a40ba47298e7a1ca2395c73d0e551c6e39f871a838706dc0e141c5836e07120e0c1b70381039e0d680e681c706b40714135835604d2098c1ab026104be0d5812e826706ac09947218e7e1c8238fc73f0e3d1a3e3a1868e8fff203c3ff47df901e1f7a3d9c80f0f65200642f882a8f73217c3dc40039002000a3f8c8010fe11ea640087a88f2720043c9477590021dd23d3c8530f4d1e4642987908ee7214c3b9483d910220f241cc88110711f8e44087e28fb722043ed4827912a209a41bc8a9106d1fe645487f88f4b21dc3d2477991121de242dc89d10e11dc644e877090b3226c43745ef90d617ba2e7c8610b9d215e42d85ce90ab21642e7480b90ae173a404c8550b9d0e5640583948ebf20241ca40038ebe000a3a8c751000504363a5804d02192abe1db91ba8327069c0c94195834e06520cbc1a7032d03960d680e4855706ec15541df8372077a0edc1b903b507760dc81dc8333069c0cc413b836a04ea349c1b50d25037e01280de8b8b0edc2e24521876e148248bc1ad122d2ab63a1928c951f0edc94a4a8d876e498a175c3bb05d52a262979252950b0c0493744998932495253dc01d23d929c61db92228577008415d40f3836a03ca078c1b501e10f561db83d481df06d40774181836206020d1c1af0345067e0d7819e87a70edc1e943d9876e0f6225ec3bb097912ee1dd84ba89730eec25c43d1876e0f421f9c3b907e50fc61dc83f0897f0eec25f44c187761302377c7490ddd1bb63a486ec8dd71d2437546e98e921ba2373c7490dcd1ce63a287388e4b1d1c39246dd836a1b7208dc3b702351da63b482b69483185c8bc47d1912a1f42406c3950b9e49044064a2382f205a2401c803072928861ca880f1019287e30a8477005e0fd24f8c0e9013125c607a816a92df06e48df496d81d2032a034c07100d125863509216916b096411947e1916a1f824afc0272559246e1f091810f7d22860dc848690ff123c2e7885b110221fc94647e58bfe19123dec30d0f7708d41184799836e1ef40e146db8376471236cc26f005a07c2353c32504651a2625a80c3864a1d1c3a280c287670b6c4368798856f01343a587450bd2175c341868504ee11ea142c071030a4802060c4f307c9013602683ad0c3a03041d8860f0fc9013630b80c1056e0a142fc87490bca175c1d883ad073e182c309821f044a0b6c00b86db0766013434480f9002221b4286804900aa257c36c86a708d2391a36ccaaf014a2572344c60b0c261b6c1d9804d056e17e42fb85e50bae25b428684c1056e0a142ef85d70d1235542af468988d237ba1d9c285013e1d4a026c3b101820eb410f8225002e0e7c16d85f90e961d241d985e50bae25b4008886d0a1a01340288c5318a22ab44f88c4f187e047c3108d888183185c060467f805238ca060c285114219fc3058615018237bc6fb86d90c2603046ff860b0d1237da060c28511421854309860b0cfe09640608e5b1c8e1b64723828507ee21b423487ea8db311a436c40c1850a0e7c45086150c26182c33f82590e920eb416d891b1c7e1eec060846912c2229a48dc285073e228430983ad05b6185433f86890db2213416684691c151a26142809f073e228430983ad05b61854305867f0bf21d241d985e90bca175c2128429003225b4008850d10da068c48d868900aa1a9c629895f956602944af496d81ee0ada36cc74b0db225b431386231931) (ReplayFast.packedGroup 6 0x229445b871f0b721caa083c3ad073e36ec69381b900de30f43288de30d120b6c6e185051bb9030e080844b02120ec41d68a4100aa0adc086847708c60ee4027874b0e8e17a42ef83a7073e1184129896b0cce17cc0618dc71b76353420281b900e633ec61e802b002619440088de323ae05841f640c38202112c15b810d08ee030c0398d648203013c02a8109009a0ec41d68a41043e05cc1fb87190ed21d2c3a487470cd6483c1148339111e1bd43128621164d030e0db8a41021a118c61e86511bf6041c7344055856e043423b8463009a358408480731ba606dc08080c300aa30f2080c2b7021a11dc0268d61148237dc08483b1075a087c6e9807308c61da412c874b0e8e18148d0866708964774080882f22f60774680802b047d030e02680c31c59041e6aa810683d307ec0ee417387ee1d243a387b10c4a18845b040e184160742026c04f07ee01343a587490fc9013e070804f08ca0ada027c04f1cb1040622284430ca214ec1f68e5e81c31d2c3a385e90bbe03842ff866723721992070c04f0212374c71680c30786462c02a81b710c5030e3a587470896114433582531a6901563288e5f1482041c6aa8df6809f03844b5805501860fb415b81090c3e17a42ef83b1075a04042308e690966122c02741018c3e1da4026874b0e921d1c3a286650be639a43669175009d038602a80c307da0e9c1cf832700aa01343a287490e961d1c3b482290cce17cc33585e90bbe181423082b70d9a0ee41d6839f05b207a43ae40c3856e05cc2ef85d70ab2030c2ad40558e961d1c02a82f1094a041c3028667046a177c2eb83ed0ab60eb408492c1241e117422582b70c3e1da43a485e907620e7c0868a4104ee087c16d80ef079608fc1d98101109a224c1e686a901c22cda1e6cd3d1ad62d8c68d43cb875a0e7c16d83e912310ece1dc929880ab01547344339846a1da412c81091482378c70182f583f6070c8db81dc85e301547348e510e8a1d1c350870d0aae35541dd87450e8e1c3429d804d241e17f4225860505e229046cc42f1809a1d2c3a280750d0629042318ded196a110a147c0292559041e2f485df0bae483c1f684610ab6023e192896a809f242c0274055994a187c2f485e5056e01540478969020318141e691a0811f490c086404f820e023c02740598056350a02ac109194a1bc430f8769009a1d2c3a385e90bca177c1d6839f000e002c4ac83b3045219ac33383cb020210ac230828f012a03a402d875300b20b7402a81ef10d90a3e0058007056e0ee41d3839f02b60c9a02cc077006a1d2c3a487470e76025402d805906721bcc1788b61185a2f1466c8a8b15c20a3c19882ed02860d9443842f18e8e12dc17a8a49136a2c2c2b6833705e10bd63a587470c460bd46148a1d150e0cc4292856d100d12de3a5874715e6188c5e043398e9612dc43083391776188c57848618e961d1c667862316b10ce619c8a19148e2c244d9857905e30bc44304a198c460bd453f8a190af221862928806896f1d2c3a48747199a334c5ab8ad915022ef450d8c25051e0d9419b82ef10c10ece37889590212187c3b483b1075a25ac52f83b3096e242c520821e92171d2c3a487471216023c3798c8d1922188c594490b8e8e242c638862316b21bd45914c718e921d1c66986f519090ece1d6839f0ea609bc1d944b78e8a059c07f8db0896718143b4874b0e8e12cc333822918e112ce30283b90de21da4026874b0e8e177c2eb85fd0cce08a46518559096612dc9248d3b800a0fca652c6511bb606dc433886323b6462c652919b1c5e18148d0844b08ba111c0378d3aa337466c1e14ca58ed21d2c3a3853b18e2150c2a482291ca236c4335866701f2112c2f98605097e484c7174c71811e1d1c3a28c7099471d1c3a28c6d194a1bd46514ddb8212376a638cc730de631c290dd18b0789484e26183c0a41f1da43a587470e8a19ac33282290be61c3a1f6c7690e961d1c3a2870d07da17cc8e652058fde0ab28fec7f30dfd47b61dc91eca3f700ac1f951ed80564ab28f5c0f512bd478e129822ea3af1d1c3a285df0bae0e9c1cf92d10021474655a83c4a397181c2fe480ba50a202a8e3c1bb0bdd47162a184aea37f0b2c4254c2b80d630aa5b1c06b16c546ee3df917b03bd46e612984608eb71d6c0ef51b5841646728d7c785233f1d9c09a428b85160e528cec02903d9344e1fd83c311ff23fc1f04d01a33a344c0fd8d00a33b07e41018df6a3371d2c3a3844b0cd6466c1298d3aa337112c2288e2f0c0a46828c6c2ff0dd946260d6885710aa14fc3b380e5071604d28c1c181068e045a8bec57b0abd45e6350855701f212fa74fc81d07c13a6e1fb86489cc700840e84d89802e07526c3cd891b0e0ed272dd28510093956261853b097d392616681de9c8f0b4c0ef4e4389be38fe26184bc9c77182c2fe4e338aae03e46624e2388c61a2a70cc2cf055938561dd92749c270d1414983b49a6718541f84d319a6634c41da4e0b84f6483a6ffc2cd03b537be16682a89b1f18446c74de79f3e0ff473c4da98d1a18b26d3c3fd1d3d36768068cb789de32da6c9c4eb07c5363e10681ec9b0b48bc3954d81a3b6111a6bdcbc3113935de261853b095935ce07a90589adf12ac6aec3f709be0fca6a8c4df07c9350e0098010995310846544d178fda1d62685c567078d)))) (q (q (q (ReplayFast.packedGroup 6 0x34fc5208651237d0f360da83cc800306d40d780011a5709dc0654d1d859645da000c005000206d40d8806f00ea47c469147bf8c261a7c2fe4001801606c40d78163061a00b429d87bf064a0004117825900de348469492771a5500060178027005a112c0da81af046a093411480d108c601bc0008d2e8f7f00140d881b523e100061d583af043a1efc0008e008f7f00046ca8de10f7e3472000c001073f19441cf4e2f82621d9c2644e2d8bce176430d861d0a19345e68b82ac9c27486c40d4e0f87560e7416e4a95835e06cc54a811d1351256e0da81b3162227b401b895a9c070c0417c81ee857b00748ea424984920af24a6c41b00560fc2497c94d023a24ba6fdc5ff1c7537de234887c8f5b019402f8529094217b2287c2f70a4a04cc3d680e48a17143c2e9850a9bdb0edc1dc85db0bba10926f1c3b9092611ea6eec3b7077217542e9842483c70bec14a81e30449376e2db81a29ba714bc29383f29b8f186c90e4dc389da12aa6dfc17902c536ee0f7836f05f2013215dc2bb076936c621583f29b37130c08b4243846208cc124824304da0ed2411c24b1045366612681d09ad70bfc1da4d658c0633ee306921c904708bc1188871104532961fd83c2985330a41268ca51852043c3038cfb1a4a398a6b0c37706da08ca6aac36f244135362d98d3d86e61ce2680c5b306da1ce2363c5a50d8d334e22883c290470074125882319a634040ea4d358a8612b268dc005046208bc0e881d519b20cf468d4d01867a3402693c6150d0d3496118822f1a370da4680c295076933ee614802119b3075418081d099ab10141e14cd384960074411830103a933360058cc5097e149c2864ca5985209246668ca5057932f600b820b19793346016861704fa07c2667d11f07fa445a666c6071851331e2c185ec997b07441a281d2996b00c41fa4ca5804230a2651c6cd0daa14ac3774c9184e207c2646c3fd078531c617d8a1c96af150c5ab4c2d8b4e16b42604c29837606dc8574af184de00b430b8af107d53096119833f045d0a7e132829f045d2f165de833f178309c41174bbd84a208c25ddc31d02f6058a5b0c21723392d6630b868a8d8f14a43634b578892481c2574b3784e207b2594c2710d4d2c9e23983f4964b0bfc3774971864a25c2585c25115e70c7c11843cd84a60f32563c61d00622b1a578c1ed15c308bc1b382fb11ed2b1e0f682fb04660d9c50eca1d04652af62d881a2954316ac0d14a8b84e2185c54589f1153b0dac0d14a8b8b6a16dc3454a87849e08c250ec22f11ef0a6c19f83b491bf09bc01688cb8c2e07b2463c243045d230e01688c6918306d40d98029002e2302087ca1d021e06d40d881b3037606e401088df0226379400580f51af2366c3b18d531186340c460c20b00bd1d8e0da81af118d043e0da81af037606e446083b70046135c50e860911be3794465810f0ec6074c6cd8d790416340c46188c71aa5230e0da81af030a035c46148cb837638340dc8de50bce17640da802d006200a46a98d791c0e141c68184ed01ae232a460c3ab036a06c41d283af073a06dc46088df1a4a238e00d91f091bf06d40d881bb14f634aa460c8c1049a2872464ca87078d231e13780ca918301dc2f585e108c206d40d888c111ee231c03e88de918306d4460808100f62322460c1b50362238c03f88c0950f474c2564a6f89da479a52fc1f903ba292666387c4948301bc1298d2a8f7f07e452087bf195529060d781b3230245ec1f281df0242048c4c64a1d837606dc6df4a1b8046044a50cc5890e4927c61388232936b04ac1f28793104926ce309872f0d951aae8bd918107c61aac0ef475b83720b2c3ad4985852e08ba360c2ff1a0e1bbc35c86c1242d25a63618d0692b314ac37646438612190a48ccb9f04791e1e2d783730d921ce2152c2a501e518ee31d87869217006c08848b78a721bba44bc69d2405224e13891e2911f11746684871845e0da4118486d8c161a543434861813a025c14e80f0909b0464089830323c120c62ff845f0ff31a5433447e5842a0b540f7404d809a384a3d8c04d19a91b1e02686c68f3301349224769809a496a2f6c04d0bd90ed602683b48ea713ac1ef429985321d2e123822e8e93013411781ed03e2091c17d83b48e8f0c3411943e987d22b6a3a2c14314dd1cee035918e8e33118c1f046898b460d9492f466b8f1e049225bc4b7078d189651b811d13091886916872a8bd329d4567814118ed179607c855702c9177e5138aa1028a2a722ebc0e900c11416192823082eb1c740ba44b7836e2ad225ac64f112d12ce0dc8830891708040ee44878892118c02783f488cb227c37e4445837213cc169848688832a4458c811f134d0fb61868cbc87d3321c0a08a82879b006c04c43cb8efa02d21d9c0f723e90ec600989f0875b151425643a780ea11221cfd17f08810ce601881ee85e346ac3f682a885b7096411742b7803605e407a8118847f060c12c80d282e700a40084161957a2aac0908994821b1bcc56341098072205a083c4691c1e4a0a080c03107e5038635085fc8187005c0704055877217f2027c4df095d01365208dfb009e0fdc086846300aa0424520804d07620eb410f81010896030c22e87690c0a041c3a587470cce08a411a81730e3207ec3cc8b250ca20cbc1ac8339096a04f418d87f70ff2) (ReplayFast.packedGroup 6 0x6bc0b3816f028226740d8817105d20bdc1778ab115562aa435f80ff03160fa492992510c6222bc452922d0382166c56a86c3185e498c53f41c1836a06bc0b3816f0282253c0d2876d091e1ca453f86a5185d062e2f383a50bc2198491c872482e306d40d7816702de05044a7832d133a179c0d281b10bd61d7c5108805072a193c45891f9039649c456481710316070440692530aee15cc2f4813515a6195c01a83c914fe10ac30f91f68383059c0b78141035e06d44a7832d0b721a3c53f81c107d21c7c08686750cee1d5c56841c1836a06bc0b3816f0282253c0d8865903ca177a0c5c1a502de0cb440281710ebe193c29f81b5035e059c0a0894f0362038c03d807d0bbe17a432d8add14fd05c60da81af02ce05bc0a0894f065a06c4244848f0bd229fc32d85df00f624620b7c1b313fa205c55585250e821b040b781b512c606bc55f890102ce06940d883a50bc207046418e2f0522123c0b88c8706ca062c0c3836106ba1c9407f850f17b2296c3808035006e00e45918c6d0c76078a0e0c1af157e059c0d881c106ca0d8407f867717b11c86306869d242d070640b8aab0e821b040b781b512c606940d881c114421ebc4588b9100f634dc04d865707d215e439041c1836627f440b8aab0a4a1d040b781b512c606bc55f8167034a06c4144828317222f640e0865b0cee0fa463b80ff0af21c8424485a31015205e360816f036a258c0d989fd02ce179c1d581a524ea339c377861f23ee320c415863d1646019c01b8d148d8306cc4fe82f715560ba452d89010bce1b023d7c1c107d206d44b181af157e205c641865b18ee122403e87af0a7e038c05180a517b219e463d47af836a258c0e083e9102e320c32d8c7702de1ebc0bb48178af21cfc0b781b512c606cc4fe81af157e059c2f383ab034a06c4717848f15561bbc93a861f155a220c442864f0f12288464282e91646296c32186bf18da03fc29185a310ad07060b781b512c619643318c8318ee01f42bb81c10f5e024a0e0c1b512c6123c1488b4882df059c0d78abf027e0e0c1c2833702de0ccc19d8b911802321c32c8c83038206d44b1848f036627f42f380e7102e1e24292888315561a4430f924683832e4460081b512c606cc4fe810f006e2c8c8c781c90f8207046eb51f78522123c8fb4ad7836206d44a08a6902ce0a241488a4d0cb229fe0d781b114fe050456b4c85806e0bcc073816f144130be2f383ab0d2a1bb2555c167155632121f4c167035e06c41f44ad986b21ca2555c1af03622b6252dc167035e06c461c8aab0286296a32ec65d185d4a2e2ff86951bf64a043808664a5131cbc91c4dad8c16319a5f3c463232d059e0d781b102ce36b24b3c1b5035e2b444b380a317cd4a0634a860b0d0932c634f850109812b76148868e912b0a4424788948def1494658410d821a1bdc37a8adc821b043455f417582ea0e5293ec7f7063549e68cf8854922f06c40d781b312e614642928a370d7a28f2448c79f0269063e44886de82e3063c2478291101a0e540b887890396245c0c28130831f0a440c74e2f8522149417b833b24f2063e0c781891c5d49e619d8579091e0a4429282f7101a061c0485275835e2afc0d8836506ba03fc35f8c38a4e3072c291925ea4df179c0d782f30c862a6a936c5e7075622fc935c7290d4a1baa35ec5e707561af43755269835e06c41a983591562499635f80fe85170bcc1455263835e05040da894f065a179c1d586610dda494c56d861f0e3e22b43278aac8d7f179c35f8d06a4bf00e409a525b89da12ba145c037051a0a2a92bc1af0362052c0a286f7147d49560da81af12920a445604a83835e06c4561814314d91d160d781b10e892a060da81af1292123c2418ac10cea2aea4bfc1af036206cc4bf814313290c460da81a5036206cc5348a83150225044c38a7f06220c5439f82f70522123c51088850d1d2b66540814115b1494e0a0857915b526760d781b1036626740a08986911304741748889033149460d781b10df21bd41f44ac5835e06c437987458e8a2b12927d23f104a0f826d8d23b1b6137ce0d581a709da049a687c7a302a1322e1fd8c8a99fb37cc68781fb19f937ce0fc82031be505660ac85818b020602926c5b1033d492e28a85990b9d491e18286eea48b0a74079524380e2000a920c277046548fe0dc8002a4770fcc24983f4a4731a7438a4e139c260f7a8fdc41123f548c641a8448a45f130c08c427384e6099c1da445b803e116a05dc25323c625ac1db845d003e026405d809ca4571ef41554d1b8c0e346a206c40d2491488e1e1842f07c1487e2678a7081bf0edc06f521b80264612909c60d18cd483e13980e9076a04dc02f42d1805e03320cbc35706360b440cb51f58c1e103c3008648a3e3001c04b51dd836206bc192924ca3af1fc48cd46db85821b6a8eac1b5035e230a8e9d1d300d601c469151d39a3e01b46a251a18e5e49f28cdd177055a45fe12c8746a2eb00540304e69861a0aaa731c61704e21a1a72fc61507dd396627786da9ca313ac2768d909bc30afc08a4da5861a493269fc4ed05961b6a697c3f703e6192a694c69f242d2d7e07a8da491c72d7c1554001800201cc0378d1f036a06c44714a418036025a000c1b5035e06c400082770466032c117830d000a00b404b806f00ea34846948d230d4e)) (q (ReplayFast.packedGroup 6 0x72c0a6c2f30269036e0b3809b02de0eac2f386ef0c3e036c321814d021e06d40d781a5036225fc49f8a2f14d629840a485970e86123c55685230072220c400876d081615a42b391d8829b0eac2f3809b0dde187c0b3810f036a06bc0d281b1036605340a5893b12e628ec5188743091e2ab429180391106193c400840b000620640b888570ad2342a0b8c09b02ce06bc0d885950b2203fc35e8a3682df06bc0d88a83029628f20a3c5e707561baa06dc5e7075606c406d882b14d9036e04d81670bce0eac0d781b1029620ac51e409b82ce179c1d581b50362026c5348941028e0a341488a4714fe036c4158aaa81b7026c0a38167036229a40da8941052229fc06d828d148e0a0c52a838b035e28e40d98987073a14940b78133023a203c52e416f8136051c56b83e9036206d44a08289149a059c534829114fe196c53a857509120e141c981af147206943cb8767250a215438f85a102de29da06ec185031a332409940db836206d44a0828d148e0a0c52a8289149a06cc4c383ab075e00d401c80dd01b629cc3208227044a095c13e8d1e828f06bc0d8809b147206cc4c381b5128229a40b38177028e061405180a514aa29dc340818907060ca452c818b1556149409881b10136051c0d78a39036a25040518a55014a29dc3408a6902ce03fc0b8818d06ae18843ca4189835e06c40b3809b02ee051c51c81b51282028c52a80a514ee1a0407f873d02e206340c28a6906ae06cc4c385e7075606940c481e315560704401922d24d5078e29282f70fad06260b881b1013606bc51c81b51282051c0518a5502ce06340bb8a6906ae06cc4c388e5075606941d78035006e00e45238a7303122aac3a082f7100648b4188872b01fe1c0433e863b2396089a0b8c177074a17840b8414782ee0e942f0814702e31bc439241478362026c5348167035e28e40a381b3130e06d44a0810f02e200d401b8a47231e1f040f1832b065229340e18a59150a07241f58d4883c706cc0d8809b130e05dc0da894102e200dc523803914e606245558741006a23942f383ab0bd60ebc18881e30e0218ec2148225044e18748e541e38362026c53481af14720d5c0d9898702ce0eac0d2839d01fe48e42d1888903c50c461d285e10e4906262f3864282e3179c1d5818902e21bac5554171836206d404d894102e206bc51c81b3130e0eac1ce850f023a078e16e8a5c831306c40da809b128205c40728781245a1e2453481af14720d5c0d9898702ce1a940f18aab0a1e047408f818914ba29f439486c901fd078e0bb81b1013629a40d78a3906ae23940d281c106220e541958329149a296432f818b0d6a078a188c1b1013629a44728167035e1d0c39e8ce914fe03fc380865303c71aec2fe41c1836606c404d898705d20bbc52e8a590d7e062a0bbc1710362026c5348167035e28e40a381b512820fa40bb85750ae217a453c81c103c61c44188835d062a03921aec1b30362261c0da8941021e00e45398cc3079238d218ac1c10362026c53483e9065e1e0c942871a8623078c38881af0362059c0e0809b147206146ca41e3836206bc04d8a39036a25040f18a770622028c3408a548623026c0d881e314ee0fa40bb857114f206bc0b385750bd216e4534832f0e7e05c451c83570366261c0da8941034a222452e86bf15560bdc3af83950a7e1ee40728199006a00e408f8a7314fa0f9c54441e38362026c1f481770ae229e40d781670aea17a42dc8a69065e1cfc0b88a3906ae06cc4c381b512820694052888914ba1afc55582f70ebe14fc07280e3007201dc24c8a72838306bc0d8809b147206d44a0816f14ee02946b1827701a105de0d8809b14d20fa4197873f02e206bc51c83570366261c0da894102ce06940bb86f501fe05bc53b80a50b42222437b8a5d0d7e2aaa0b7c6f10bb20e740d781b102ce0fa404d8a690dea03fc39c88e50bce0eac0b783110dde1ad46fd41778362026c534832f0e7e06bc51c83570366261c0b385e70756069438f88a5116248b451082e905ee297455586bf01fe168c93541718362026c53481af14720d5c0d98987036a25040b385e7034a172c2e08489091e120c2f48a7f14ee196c32b83e9149e05bc38f88b114420bcc17482f7148e2974555863f164905be0b381af03621bd40a0c67501fd026e0b381af02de26740a08177013605c41be831524d22aac29281c107d2494c31888ab0ece04d40b3816f028206bc0da894f133a05dc04d817106fa0c540e0925307d218c44579271159222b43278355154e0d4c5588035006e2a6c0f1861f0c822ab453f41c182ce05bc4ce814102ee026c0b89269155614940d781b106b203fc1aa8aa706a62ac40da894f065a069433b8a7f091e07042ef8663159e01f42bb835d11061e243b680e308d61a04568435d836a06bc4a781e5891e2b720e0c48f00f608f43ee8b9f0f1221ec0738691006a00dc30f81e31535026e0da81af02ce05bc0a0894f03621d0c39f8a7f15b6195c32c8acf013601f46704177836a06bc0b3816f0282253c1418291154e29fc33b81b5035e059c0b78141129e0a4453f81b10512177c32d8acf0cb2494c1f4832d021a18c4457871d02ed05c60d7816702de0504196899d034a06c41d285e102e216ec28c85250a462b545558ac90d7a49bc07f8a2124da1bc4392925082e3) (ReplayFast.packedGroup 6 0x28d40878a3f065e1c7c456864f036206d40d7893b0cea2b7451d410f835e06c40b3810d01fe026c048814b028a039c06d8593146a19ec46e83110e0217f432f823081cf0e942f086f10e4a495a06dc1af0362059c08680ff01b6026c04881450366052c4b98525036a24ec3a081a5021e0dec1aa8a29025e039c51f871f115e1db424786771475039e06d874102ce026c0488145029606bc0d981b112e61494087837b021a03fc1aa8a29025e039c3ef837f036a24ec0d281431466051c0a085de828f01fc11e41438cc608c2097c1af036223741d285e10ad615a451f8a330cfa1974392410f835e06c40b380db013602440a281b3029625cc29281b512761d040878885025e177c195828901ce17042b58569147e28cc32b868f1475039e45881af034a06c42e7871f01ce28fa097c1b1036a06bc49d81a5025e173c244848f1466196c51d412f835e06c40a1410f81b6059c04d8091028a06bc0d981b1029625cc17b81b512761d040d2812f0bbe043c0a1c56b0ad228fc3318a32821f059c0d881af013602440a581a501b61d040a281b5127606cc4b982f7025e177c292810f147e050632c8895147504be19582891441043e06d8167013602440a281af036606c40a5897305ee14940da893b0e820694197871f144222bc14882890eda28ec2ef84890cb628ca086c0db02ce026c0488145035e06cc0d8814b12e60bdc29281b512761d040d286f90b2a0d640868a3f0ad60cbc38f88af11621db45108489091e0a245198a3b0cb6177a086c09106b2026c2ca86f901b6059c0a281af036606c40a5897305ee06d449d8741034a04342b48a330cae198c51d85df05220cac6c2410d82ce026c04881450296039c1ac85950df2036c0d781b3036225cc2928741075606941ce8809245a1ca435286a905ba28b2073c1b1036a06bc49d8489091e28cc32b8a3a81bb133442e8796812306d40d8809b02ce02440a1893f029225fc1d285e101ce15ac2b485670a7a1d14533872501ba00dc0868a4281bb059c04d8091028606c40da893f01ba29ac247829101b625fc17b8525025e06140998b490f3504360d88a6311c206d449f810f007204345308cc30c760f243508e24825f06d40d8893f091e0a44270410d836a06c449f85e70bd600d401c921514c1039e0da81b10136059c0488143127e0374535859701b625fc2928741025d03760da81b10136059c0488143127e165c06d897f05ee14943a081af034a058406e8a43021a173c42b876d0f161e7c41c88af028e292c14480e714c6195c0a08745149e1bcc40680ff06c219dc528414782c206d40d8893f12fe0bdc29283ab075e19643a2885314ae072409a80350072089c3208a6081cf06d40d8893f0bce17ac144807f01ce114c01a8039077a2984320842a828305840d8865b0cae293c38f8744821b026c0b38091028606c40da893f01b625fc17b8741035e12242418a6314ca196c5258675051203fc1b28147021903760b3809b028605840da81b1127e165c06d897f05ee14943a081af034a0374244848314c6299432b874502de1bcc0a0416f828606c40da893f034a25fc2cb816101ba122453186570e8a196c5278037051a043438f818711561d9c0994161836215ac2b487450cae298a06ec037051a03742e7878b01c904360da81b1127e06942e0848914c6196c32b8a4f0e8a2884458871e812306bc0da894902ce06c4086925505120a0c2ef8aa30cb62ae424486770121043604d81af036228bc2b681b51292036c0b3897f05ee1d040d2810d01fe051c0488489091e120c55c8ac11576196c32b86790bbe1d1455183370e3e0d8c72d409182ce026c0d781b101fe051c2ca8a2f0ada036c4bf85250e82179c2ec83ab034a0e942f0839d03661db445786310e8a1c9491c87150d42024416e850902c1051e1d285e10de21c94562410d813606bc0d88a2f0ada06d44a480db02ce25fc17b85250e82069408681470c3e1a5443f8ac0828f06bc0da89490bce06942f5812f158219d45408677157620242e78aa310761e7c44880a708da497c01a83db08522ada097c1a5112904360b385410135036e04d81670bce0eac0da81af034a06c40d980db028615b40a28949132a2b0c08686430dde20ac55b861f025e2b042918743155a220c938876d05d216549328a5a821b026c0b380db028606bc0a28a9302ce026c06d8145036606bc0a18995036a252401b828d1586239c2f383ab03621bac377860d025e051c073807b00fa177c55c8663242e1d1435a86b90d6e1a7408681611b29051e0d781b512920eac2f386ef025e187c0d98995006e0a3417987850f121d9c4418691158218f40b88ab6825f123c2468ac10c7a2ada06dc09b02ce179c1d581b5036205bc37780db028e25fc49f812f02ee123c2468a6b0c7a29820bbc1b5036224fc5218037051a05dc072412f836a06c449f8a43006e0bcc0d78a2f0756179c377861f030a062c5358aad1106072c097418b836a06cc31e806719e505de0da81b1127e290c01b828d05e60eac2f386ef0c3e1e143c4876711061a44535863d14c205c62918134828f0eac2f3809b0dde187c0a386a502ce06bc0d8814b02e228940bb8695147506268d780e482ef06bc0d981b102ce026c0a58973036a24ec01b8aad10f2220c9168177122e03fc37c8ad882ef))) (q (q (ReplayFast.packedGroup 6 0x132c1c490ae8997132c1c4901289972074265838901ee181488a44cb903a06dc26548438c0a41ca40ec81d09da0e2407a8a7300ea15142578a6f1086118c23487a30c0a29a2539c60520bd207653981b7103929ce1c48a3e94db01d42349243246129ae07b900e94d3296c7cf443b89da1e842f791c1108e202c21d84ae92ff03dc4bf4a679fe203e47eb44e3864608ca1c4c4e30712181480e4a6581ee4002531c0f51fb120ae07a8fdc87130e2427180f710551d0e07b91428e831d0c3a0862a94bb03d483848e180ea15141c1438989da0e244708d7300ea295c2a2884323ce1e8c23184691f3a296e13b800b0466034c18691b091c313b4165851914862094424880b08cf10e425743898712295c4238a5b0582298a1ffc60511c10e2627684e303761c6c52d82c114ba298c8e08791108e202c09584af08ce150c21c83ff10960e240cb4a638fde0ab4530c30d13e1297627681bb06fd296e2f8800b1921296623180d294af13b444e4a5581ee03d482a4593842e237a200c46900d10ffe27687b52356219458d8793239e46046f984af0fae202c2c9856708020ffc9304a518c0e3fd2527c6070bfe434a526c0f72055291e07a8a46949717fc8854a3b81ee28ea51ac0f71fe11c6e07a8a3489e309dc8f144e383761c6c265ca4b07f603dc07a9085205a01d42e585611986206427884e3089e113426583c4949703dc441c5ff22c91c6e0dd8a4b07f6207407a871b1fc520761fd84ed1106207421f8c8a949703d451a80750a8a0e0c27688b38bfe40c240ec81d0fad132e2658e4f1c9622ca38cc7192331291e07b908294871d848eb4a3f8bfe44ba51ec5ff1eb128ee07a8fde947316d40cf4a3788c6354251ac5ff211528c607a905e945f017c3498064945b0b2c514c7cd0fde466a4fed03d11fe3dd24d9cf8f11fe42824cec06d231d261e07a904492ff03d483149698efa02ca4b1c0f7222925360aa87a70fdd25263f782aa928348041f0493f89e60b3c4da47c981621f248bb49198f9a45da287c1b90a1e1ed248bcab5194921e61fe8878920301c43d048ff80162202473d18f118d23862ff914a918f07ec3e087cd116f070c2d181e891633584193488f83f6223a457c1f105f607b244ac0e9012922463978684911f0b2c0ef488985aa07c2442c0f520c9220e27691e50fad22063b185f104de1b641118ae107d521fe69f887b861a490243cc8ff191921c61fd8eac908b07b40f882fb044d20ee8568201212d20ae3029144902f0b0464845e989da17a21e9c44b07a520561fe83e08717151403a838a901f0a5c1da480b89da0f921e9c3f707a5200613b822e8763094c1d847e59b0220523efc5450b96212425447d789da0f8a3dcc5d10bb6141a22fc45f0bd91ebe2d3917c8f37137c13e479587ee137c080478b83f607e4740478582f2044a3c1c5dd0b0621823c0c095187e02723abc00b000e106c0324347857e0d1c08946c3836206d404a43a382da054a1a2c347068a1b0c1d18347068a03c404a4745842a07aa38fd17b19e208ba321c5f30be2190a38ed1c309551c6e03a85cb0f42209440c92228dff20941f146f7803605fc12780948de709b40f846c3813a127404a46c186ce0ed235fc1f1188e07b235ec5f30be213dc6e984bc84f717c413d81f106e61a2a35cc3b505aa1ae235dc72f0e191ae610981ee8d5717cc2f886830ca61c32354c5ff0be617c42e987350d1f1b5459286ca8d130dd40d1468188de1a5c693467b836606c40884663852e03c2330c2ad03e60b040f5465d87fa33b2323c27106c115d644985748c871cbc36646418a8a111a31fc1b70c7b172c3da463b836e1ed43e181f91956168c3bf45198372146231ad1770c630964353462f89de17a62e585df909222722ebc5310dcd172e03a80028b8317c420b86350bda16a434145bb83f232ac0ee85a3846a0b6a2d0c57b0bd915d64b591e3061a09647ce8f6f24ee3e9a2b8c2e9090635ac15e456d8056106c1f944ad8a8a01d48ca4435886a12b22b5c25923c5158e8e08b1f2445158603a8ade8a831c9c37f453fa47e1ed2219c433086e0e2a29ec3fb23a114962a1865110d114663da82cb0a1f1d8442584e1a2fe45da251c4c305d5123e118848990e20c9a241c24f15e511ae2ae809088a74784904852d07dd0fa6088920b02310f261228269045d0e2e42284ac85c701cc17142f183760bc21c2c73d11010a2e0d6828a870706ec93f437f80e637da1bec02f19990a260d38688828f0a240a3437b88fe492a1bcc1bb24850cee0db918e83cf0cec0f3410f8c16043a1b0cac71b950d7613288c686af004c2eb4223805a4a7a110c2230752088219bc41f243d0cbe1268d1a862b006c58e431195e2334217bc60d0fc90ba634e91fe857b1a744d942a584e22d62148c6171c150a3630a8ae2850714c4923427d8c3a32d20f1c60f1299070630382bc83170de46ed41018c3a04020c3c30b116d05de295896882e3128c152416f8c0a223a0b3c3fb02c31aac31741458a76137c2604143880a0f120a0c1b907f6077c3e6917b23822c7c43283e1085e0f02097c3b90c3a17f2087c6950c8d04361cd83a905b103fe2b185d10ac1039e27983e281b70d2418287250bb61bba04dc3430e121c92048c1af0362059c04d8091028a052c08680ff01ce036c2dc85bd0b26) (ReplayFast.packedGroup 6 0x211c0a4419795b231b42ae8aad09de065c51688470376463c21f84ae955b0b3453c84e91559082e16681bb0ca246f410587b495b331b4001903715b2320e0dd8c7b80ea2a6a56cc00315b12a8e32885188e37194444f455d98da15747fa82cb154613bc38d8ac19452211c44e4aa398da000c2ae8ff505962b040dd8aa298ef118c2214c6d98ee31b400181bb221a0b3c27780d31ae6165c7ce4c7798da40120a5c4ef059e06ec3ac83830f1e1fb4095814b1c3131b6001861d15b5313e16784ef113a061464c42bb84920aea61fc5d90bce14246d8455d8c2a013c00785fd077a001c37e824d01ea1572617c25910d915762f085eb0bb21b0c11884610aba3006384866c913f17bc423889e9293211c8e2489f913a151403a889e902f205c4a44be7849a2f025e3c4511e4d20c612988309593194486848178376463a2aec6fd159217842ae41e7830a0552001cbc7000618640278af1102e2f9c03a81e697cf0c5c8b541e783ce2a248824817809e18645788bc717ce01d440b4be7827a03fc18680910c8d205e30c81bb0016463c3f7881705592f1e00180f521092c760dd833b230e1fbc9154003809e186400780030bfa1a740f38bc716392f660dd838a978f194473380d30c8e3f4c88782cb09d1132e2a28cbf0995000e0018b1c95931bf41ce80070dfa09245644a8983762a225c8c1210089000e30c8075000529de0dd87550eb20e0c3d187ed14ed000e2a280029693194478e4a838c322a0a58ec04f0c32003c2fe869d169203d458e80d316b12c7607a804f0c32003c2fe869d16392d660398f80963b2c748494b498ca22b5258ec543000706ec0058003070620d45e341e783ce40b2427c84f09e9227e26f8be707e91ea66c186fd800e1bf20f3cb1d03ce29e237ec249049a074466c8d2483cf06ec81c83170ca2151c3da88670f52476c44f8d8d09961bf403a81e688d70e742f083a5064e11aa593c24d03a9079e22881e702a52c8e58f8142963b013c579c61915e3003c90e4ae3a376070a570c23504b20bd245bc1fb116d2b7e2d181c2956f0b3c55b4add81ee03d4843479381ee40ba0a4c149196d165e038818515a61d620cbc4ef059a06dc8de87b50bde46ac17887a10f261d844238811056632dc64d84af0d66165c05486f9032d2b6e00586471c1e324256cc0f521212b5e2a3831714eb01c40c28a750eb12b5607a909289d306ec03884e8917722ec3f1826095a71e3c0954ad181ea413a38ec4ef0e3a3862564c3270121030e46080c2958f01cc0378ef287af0f5c45f4ac581ea41aa561d21d22692b0607a904a84171d8427040c3997a46d410580c303de074c149836f1c060ed255fc47703c508366c7820d03a636ec0e84abb81ea3a7255cc82304961b0a1b0c76304de0d82480c1b91201172e61485ca956f3f94165905a94a30b2c0f0404f8712013c5289024956b4314301915c94a32944027901294a3013c5288a7981ea3f8a528c1bb14a2013c4598aad14f24014558cd8b0c8d2ab60698f6e94a3013c5284aab836617841d281b10756179c26e8de095530c341564aa78372476254dd18f1459013e07b804e89d3463c51444758596313a027c4e9009e11d40dc8a9b0596181c07a9045154728a403a918e8d9f478c367896a953713a4027860721552a261658d16903b3e8c07c8f7888bf101466140d381a6207222bc45708bd13a607b84e8943f17fc7e549fd8a020ba24d9c44b078513ee2ff915c89d3013c89484750f8a13a223ac04f136613ea238c47508e217b24d9d1051c9a191a27dc389009e455a274c883009f181c02784e9214213ec38dc0f5209113ee0dc807509f5013e274804f00ea35cc38d87c511cf03d4833404f809e06dc8c788c7145a28fa027c8e70a8a013c274838921fa3e748738a1f09be0e0a473c1b709d235cc473871a809f181c02784e9214206e403984fba31e28b4857404f81ea01cc0db918f0f9a000c42484e90bfe26cc2a2804f00e606dc3ac87a50bfe13a48c787cd01ea26cc2a2818502aa0c341c484fb0be2002c54449b3a1164164447906689f743f48ae888f224113a630381d701ea13ec274807500e627f2274c4e909f6075c30389b290ef15fc2ad44e989f603d4303904909d21906614838a89d303d430384fb209206146ec8a9b098a131c61490af0a8a1d6432083830f4a114422684e902a205541968876953713ec3038389218923fe42486b99852000a27dc0f511fe1ae454d81b709f523fe03a807311fe3e0254dc607098629fc32386b9836e03d4303838920fa151454d86b8929b25341564a9b80ea06143aa87a314c2055221acb1f108e10d41e347e58fca0f1a549c1b70f412a261fa8463116a01a2541c503164d09b6132826c950304b408a4127855e05b42538115025a049a53fc1b3074a06c41d58de08d730e2489083890bfe3ef4862915d11fe1f1487e426d84da1ae253ec7cd03bd29e603888e689f7000c27d4a7782aa048c1564a758f4a0552069c00b248209dc23b815f01a529ce07a904294d308bc367c30d0d9d13ee2f8800b14d1106627d841907e529a642488191ade0f120a4c149095d207600584772482287c13b80d306d64932320c5f1001619023e2c1fb0596223c3e287cb234e1fb40e187bd8f7a0ab2320ccc31aba0e0a1c4c6070711132e03a86408713)) (q (ReplayFast.packedGroup 6 0x1fd630b8c90821f17fc0874357804e0d5a3ddc019115115b6307856c862347541884063802603a401380628db3004c907457f84ee21b2071c78901c509260fc8249055a0c34119823104b208d452481da87d70c0c15f438b830605aa154c53b02d504a6094820d0551049e56d8126861f0ee48c942b984e2232a10bc6d904460fac3b18367188d07fe13483b483c30b2c2ae412783c2294409341fd90ee1c3a0ddc6550d09049e03a8217024e052c8864127916a0c3c189854500ea049c0dd82cb029211d41c587550ea20abc26187a30f1a07f40c28151024a05b454041fd83761d448bd847522da223c3ad888903fe07f415c82610fc61fd210bc8b5062e0c341dc86190afe1eec1bc8849221e1a7410b85fc8f7726cc7ce457f916a0c3403a823304b2222210bc69d027a129439787150e1e14ec2bf84af0ab6137c35441e194a21eec440821703c222d418691630d3a186c138872f0d0a08b432c870e91032204528ca611169220644088b5061a01d4119823104b22224126909a911306ec5284881911201d444089b390f622d62a2807514ed22260938c8321f522067cc883f83f61d6a411c3f713651d8e30d802d04de1d8c444883e8fcf07ec57140c9837601c43ac87ed0f1e130c0c280c8803b007455c47bba1fa05248b047959082295a3a9c4630e5e0a9238dc02d110108ae11a830d04550836157812d022d049e56d812683a7180c10641278f2a074a064ca750192049c155421783762b5a0e9c19903a6085c38d836100620ee47e8807106f220d43a7854511c23d6c26f845118ee09f21b0c03106c11c6e3ca871a8bd300b430885e88e37074c8b045a38f1a2104257424983f21fa43f3917b234e076c2d18caa82930b3c0dd81490f9a1fbc38d9176842f074c10b82490f2a443486c80750c061d4c23a424984921e5627788e08493183c88688e10492137c2b68ee68e43326c38dd17f1c31085e0e982df0c3e1294285916121fa13bc16788fd042e2ad40a5806d1045085e16784ef037606640a581490b2e01b43e68fbd1ea2077c90d81f91dad074e0e9869d0c1a085c1dc9216842f1c6c10b854500ea06ec3aa8a770ef20c344b583eb1ea23ef422887bb1855085e38d81d30d3a183490b8b0b1dae0034004860d042e467413681b3036a017a38dc1d303c20ee4390424980ea2b020f0c07521fa0b2c544830d116a06ec03a81e083a72a6c0e9860d006209241dc8075037606643a78f5d08a223843ca8cc2849306ec38d41d395362c9c3068075027a06645ec8a790986443c86d84750c06008447082af0492045c08c84df03a60754183856d049647842ed8180964f183403a8a79221e238426f856d1dd22b060fc875a94f3151403a8a78953701d42a2916314f30c5c53b4475837611d241fc22304de09e450e464d85b20bec3264753855e008459346db830a23c221dc02f0e9d06660cc843b14f118f634a86448bbf085c324459382e2033a0ccc1990876404a0ccca9b0bbe066427581bb0016151444e863d108220fc8c0918b0b261d4c1388617046607c418686da8ea710ec80183fb194a10bc3a945938bbe06642758a9b113a21048c0889b17de10ec8028e910b263dba54dc199059a177c2758ac091cf225c7fb419988760664027800f112e40da0cbd18122f60f840cb81dc8bd31d8c13783eb044608bc191821511ed177e2ef9025087710ec2f488e688772a6c21d8c6d89da2a8c21e843f14dd2a8e0dd887d08720e0a521ca43104910ee0dd843b153510d62f784350f412a6e2f485df18d917a661485e915462a6c0cc85df0016321c30b82711c0e324411981ed064631c2643c5df21c12a8e027800f0332225c2ef807515452b56132874a9547052c8b04823a18a39044118f509537177c03a9121037306e454d4a35a45204d20ccc199146a2b5239fc5270da109e616b827903e11bee39e873f0df528d651a819911cd28d60cc8a79146a2a8a642cc2908752a8e0cc8aa31ae531ee1fb87d6946b03d451a4c6d81ea41f25afc4eb095506660cc8add158640e256fc3bf07ba110a56ecc290bd12b6e27688e095b330a431e41999586177c09e9029033228d488041999586177c6419124818f031c0cc4ac39852194431e420d8c22083251ac00b178a09c430b8233146a07c2458c27724823094458928095770b3c72c4a3586ce0c9a4c3c761116d177e25285de8c5f45ec8d388b6829305248c745df8c2a261c6148a350006002c80985df0c5e44e41d3c5cb0ca20e9a2efc003130e404c00180d3001e013c6148fa71586490c27785de946b261c027800f243a000c51a8a698ca244da51acc290016227a4c3c00311cd1f16128831d04611ea615080f0874f151442488351af60e9a3abc2350abb29a411844e98d2a19220cbc1f31d35000e30a84e903761ea463d89870f52000c0cb84e915ba1f142ae8a4703e607e455d81e30ada1d5c2d68cb8930f013c0cb89870f52320c274498796be1bf44c347a9832e2b6488244e9832e000c3c987a9146a13a430e860f14ca29340fd855c89d3065c001879314762b6453282cd09d2034c7b64ad980062b6a3d4c197009e1ea2270c4e1235915762ae91ad061a08c4119823504b22ab60e191b71bfd15763f487e722f6469c56f8dfe829313bc0a4419798da2b6455684ef032e052c51681498f22) (q (ReplayFast.packedGroup 6 0x385a434c3e10d722092168c1b5035e11dc1684867836a06c48f8476b836a06bc3b5896690cb11a41f048638bb206bc0d885e102ca058c192855890a716243e0480f985229f239dcc290e751ffe61488ca886b30a421a47df9852267229fcc290a7d1f66614889e8a4b30a4292445f9852117a2cbcc290b2d1f266148a6c8f6b30a448b47a19852461a200cc2908011d666149242895b30a4256475598521f7a2b0cc290ac11d466148c8a886730a4219474d98521e821bfcc2906fd1c4661488688e0b30a48cb46f598522c6a36fcc2923291b066148c3c8d7730a43a8469398521d32348cc290ea919de61487588c9f30a43da4627985246aa311cc2910c517be61488668b9330a42f745bf98522192034cc2900d116de614887c8b1330a48c74581985229d22a3c3fd071914ce1de84b58bd617848dc4487857e19ea204c69d0d750e7e10182011b710e466148b62871b30a46614387985247621c0c53b061a02421a5c8471066002c243429d89b2136c2f6429798520e7a149c531187509b622887e4847b14d468342078dda25640e0c5310979069629685330979063e2128429003214820bdc7050e710566248815788c21624333413b87ba1022081c60703a103f6476801081f723a4008408d811a0dc407d8387070216fc0d581a5035a03f44b5823304620a4c12883b505f20bec09d8159020624a4498801500be002c0138ae3031604f449c86f906361cac3ff88be82770dc40d581a9035a247c081c0bf020503f604680fb035606a40d680fd04a2094c0ab813b123d055e1b88157030217440cf413b811a0dc407e8251045203ec1c883810b7e06ac0d489790276070404f819f064e16dc378898b11761caa09dc1a9035602341b880fd01f62334129815f002a4614081c13b0baa068a07ec08d06e203ec1c8838d070e06ac0d481a5006a08bc0bd818f017e03f446689770382057c3e286c1076a25ec17f82fb131225d40df823b0fb21f4410386271302014c08141c186e2067207ec0bf06e203f20c7c0fb0b860e441c68387035606a40d281ad006a247c492815706821da436082ff05f6249c49a8923037e08ec3ec87db0fa222b410388530c4624dc499858d0cae005404c818082f706ac0d481ad052e099c48f80fd82ae0672046c0fb035606b40d3892101fa05ec04681ab01f606a40d38973068206b449081a50ed21b0417f82fb132226844c6818f131e09346ea81c10c4e07ec4cb869311be37e20e0c1ab034e26844c885c90b860e340e089a310a64a1c36f41c18356069c2e685c907220e3432c84b5133d063e0d581a9034e25cc1a081ad1242233c2e18391071a0e1c01a81bf04761f643ed87d1115a081c42986271346265c2c680530096056c0c0408d835603ec0d481a712e60d040d6892107220e341c381a5058200d403b80e901da02348f187690d82263c12c82fb1322070411e898d0fb206fc3e88d47040a01cc3e440fd853a06b407d81a7035624840d281a912e6355411989950b92170c1c6838712d608c407e82ff05f20bec4d0898d06961bc413689a30a8e063a1a5c1a7035626444d081a912e617242e1838d0696268c42988ab247a1b7c2a3c6230cee267a1a5c34b0b1a1c9214ec1ad01f6069c0d58921034a06a44b98d55132a17342e48391071a26944b5823101fa0bfc17c82fb134226444c6829d0a8e19644cf8623096b1a4425a86de8a8f069c0d589a30dea399214ec1ab0352069c4b9834b132a170c1c383810de209b44d1871110a61604452813d24f909b60d581a9034e25cc1a585cd07220e1c1c0858d0cb206044cf813d0c461a44327831a81f7355407d41cd8a8a054207dc1a517da0bf40d481ad034e03ec46e88c501fa1da40bdc29d130903f61198231052e0d2c1da40fb82f606945f6801505fa06a40d681a705822fbc014817301fa03dc07d82dd1276186c02b81ed044609b45de81a9034e2894515830d067e0c7c51381cd037e377c6de8d971a8e37340388547129905ee00a82fd01ea05ec0b982d882f706945f682fd035206b40d385f911ba231416c8c2b02f6203a5f6c01505fa0dc45f6819d034603d42d58bef02e617e46158265076a05ec18e8168985728748ce4bef85fa0b625f6c37105fa0b643b182dc97b30c841194a7d8e7629f2593c61d018506de0db83fb1a260f848c0924f086e2192360c2f90d811ac6443917b230213ac16686b11b252b8e08881170b0e060256dc0d300212b5e30785fc84d715ec2d485ec842309ac10881ea83cf01c40f341ff84ea07fa54dca9b157315142a49148953741dc2a1906e853f185c14f868495032a04826854320892a062a4922494f32fb427690c694ef009492c4a5194a244242a4905494a3150c2a2905c9473176c2ac464f8c9e1fea2d1c4ef0b4604aa065c0cb1472033a430c32910c129262c68180936716348f1818090c30bb440147318a6a1b9a24bc61508e61cc205ec097092e02f4430463d8bfe18f229ec1b70a790d362ff86950cd219941a685850e49232e2018e9e916b15ec29385a50bd912fe25f92488d8f01bc2288446897f0f6436384be915349241ea8527198d22061fd922290ef05e43c0455d849a1572136c61b04d90e162cd838486fb1a841be42898e7a0a22061c029018509e630d82788dfb181c37e40e18776038220cc6190831) (ReplayFast.packedGroup 6 0x1e841fb876b072200e401d8d49039226aa3b5ca7f036606c408a81b500420724089806701ee0664686470f836a06bc0d8870f146601ec4a5470f836a06bc0d8808100fe24ea0ddc1bb1a6d1b4e5208d228d9315242c0467b89da23b232fc4ef11d919760da81af03622a7c513807d1289121e27985b686970614687869080a3118c2db4001835e06c42438da50696121c1d581af03620e941d7839d00a20004037816510ce03e4051c1991a61014602881b50362290469b4051890e0d2c02882c108a21c3a028c1b5035e121c1a584510cbe19ec6c581b103661c3c36485890fde0aac1578051024204744a58a33159a01ec7168a9f045207c400286d280a306d40d788c31b1606c40d98983133224b403d8123138628341148e2d1b9627540f581f1014601440148d590cba280232fc65f0d932294364470f8d22476c4b386c99c36194422381af036214ec2a1816501f2383232fcd8b1512380432886df035e06c429d854302ca03e46f8434b890e362c702834b1bd6197c33d830d151119ee2ec81af03621784048891d02c5197e0d781b1000201bc0b288671a590d2e138834a8a6719445ab434b836a06bc4618d5700e638d432884871c0a17641d585e1073a14cc30e80311b960b0416e865f10c6156471280910a860c341a592048cbf01cc07c850111be0fd429d862588c61c12299c1b5035e230c6ab80731c6a194424385d90bd611ec70f84690a66389407c88df0a761c12299c5d90bc212942a185590ed5121e2ec83a50bc20e741f3c3270abe02421bec9311c0906ee00d81b5036206ea0b3c1fb02cd0b6607b88dc85a311441c340a18bce06c42f081b3014204520ddc0970a661b0a080c4df06fd037e18688168143137407b867a80c3179c1d580df0dd606ec030860f01420fcc005800507de15b408083ab03621804322864b07d22a1433c822e8377018430780a107e6002c00283b903761a8424341bb80c2183c05083f3001622b206fc3ab014204041ce82d900c2183c1dc869d1aca27f46338aaa814301841dc860f0bfe0292030c3b900c2040430e80a507560e7405082dd0d9209c40dd822e81430ee403081010c3a029401883ab036a0ebc0d981ef014245d411340a18c3a00c44608609014102962f385d9243a0df2050c3ab075e089c30383b9243a038461f406180f20eac0da81af073a06cc030806701be0b640528d0319e633fc6768d1119f20b2c0fd8a9112a202843ad40a587560e7406f8061074a0ebc1f380a51aea361c6b888c70b1200040388091064a35b2052c061073e0ee41d5839d05b20b4454a80a51c223794202889f1c0a1a7430c82e0814b0eac1ce82d9073e0ee40528df5059e37f4202869d0c3237ac170c6050bf90b460da81b305a102960da81af05960b845488951014a2c521f3c39f00f20eac0da839d0366353c6a082d91aa60b2c168c95b12a200e44d340df80c2037c0028105849a040a06fc061077201e4010801105a2037c0828a7685a306d40d88a7b0366018403382d10cbe1c3c3e9887d07ce18946f5487d8c4a34121f3c20107cd1f4e3128d568e1f189471543e780c20f9a32fc1b5036229ec6968625809e36621f3c1b5035e06cc06b89431246047440742d1836a06cc03383ab074a0ebc1ce8cf31aea361c6908d4105a2080406b895285a30eac1d283af073a33cc6c384051af901861d581b5075e06cc112821f0056005c030407980f2009c49c407985a201e21bec0e10a110b861d581b5035e0e740d982cb05b2269c5488951023e00e458c83e712b508762c488c6819b01bc2c4407980f203340068938827f197c38740cd84ee1cbc11788970c2606ea03cc7d31c8206d40d788c30bce176428680790f9a1fbc066813f113e37941678dfc827f03340da81af118621ec1d5839d05c204fc1568e16827f06d40d984f31c3225744fa8de5006e077a066c1b5035e230c6c88d75019a45dc12c823319ea35e2066c1b5035e230c49e4079836a06bc46187d323820df443e83e507c6118c066800b127a0eac0da81af03620ebc0d9892f0c4a00e401d899b136208742c48a7b000201e409f88df1a4521f649e84f310fa37f249ecd911aea0b346bc437da38206d40d788c307560e74170837d036a06cc4ae89f500720f8a1bed1c1036a06bc46183ab073a0b842ec81b112e617944a3893d07c2118c066837d000216224b9ce511156360a4a3cd6d09e636ca49ec1af036206cc49e897d132604fc2c4493d836a06bc0d880390b1224f409f894692cf162490249198b1224623e9ccf3035e06d44618cff07560e7416c8d0305960b4468482770466034418684630fa633cc26f84f305d2346249cc1b5035e34aa49bc2770d4d24d626f88ec8f9f1f3c8bb493392520772498c1991c1924a68bd86ba873f24a41cf8df4925307e41008dd0924b028c0538aca9243473c313491f89860f1a48bd1810b7d23b647f84ae91d31624624448787560e9424385fc8c071a841dd8611242d121e30184868fd32acc3f448df835e06c40b248dd836206cc26b8a1a8fa71f4c15648cf83f2233642981c4919715146cf48bb881e29c2456c5e70bc213740d881b30226008455546ff8b121fba235c5d908d5109e35c86fe80a3179c2f58051084d22ae27684f31ca522968ed8690913f0b2c1698e1690232044313487d8596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c3f68128927b0ee456b473f8a621cfa255c8ff0955224630988909277323c657840f127316b449249318ca2152436f48b5916a07720eac24d020a08c411781d519b20a543dd492f859a339248dc40312362f22496c50515c21a9a492c02307aa4924248829c92470edc8d9491d923a0fec6d3491d98a641ea212c06500be12842124347868e045a47bc165153a05a246fcb23118d237626f8e3f0789232e2348d12918b45e42ab8325021605a2335c0050cd5052e0a584c09187135c8bc48c1a306044a45ac0a7008519ae0bc80bc868701b4335867682b70d0c2c68181002a056a456c4a1009603c237cc73d06521be46c2437786ee1ce2455c601117647248fa8005061231a464740558c2a01521c9c529036109ae1b3826a871f0d0c0d74109891a04220c4d189071e0e4c0c448a980de0e1a324c5f50bf219243228295114b0c240d7489f864606ba43ec59f08fe1db2438c51b077e4982433c41f14e1218e0398704907716545a346378c6e17f240bc53906161baa091c817107626c409189a69077047408f8b18902f2a644c68121152105ee1b6817a8213148c17781088fbf06fc91347d38d3e13fc26047bb867a0da40d747b188a2344a11fc2710466185c3fa8367047d1ebe34a86828f5b002c00281c5078a0abc6cd4799922e364a3b5d1fd0c4d13a630585ff09d11d261668fea8e3b20ec0fc820321c91c3e75488711d4d1bf636986d99d7a3afc1fd8ec28da7333c201840522251b2e7ff900709d64002361cb4d0ade2cfa32ec5431a7d191e48b83e08c7316fc8c0853f08620f82304c495036111be23781b08bdb07e449945eb894e389c91b45e785de04d211cc591094e144c11c88548bc3080467b45d98a620452000c0f70046135c000427d8c3a09f491d85a7036106d62d3857b099e0e940d881b5194d17061c485fc8b4345dc8ef812a8ae318f46f1886c8427083c10981ae8a2f124420e83d48a1316b41ea8491088112fe25e87af098112e61dd8960896b0e841808ae288e3150c38243c187f60f02235c07308d214ca000c001097911866d181dc88af00242fe4001800212fa0ffc00103fd110600088a8853b000414e43e7800222d215dc00105750ed6000845683a700040e943af8002191a1d5c0010df90e960008470873f00042e0439d800215c2121c00104850cbe000832e86fb00043d64273800209ca19cc0010db10b660008a1c84d7000447b423f80021d22026c001009906ee00087b0836b00043cc41b3800249ca0d8c0010bd906be00083b4829f00042bd85f10bda09ac2d386d500c20fbc17f86390ddd052e00085f107ea169c91d84bd0d7a1682064ccb7047e326a052d18b0c4500060a78000814711a494140918662288203cc60f23dd018630c86ca800317641d285e1073a0f9c0008061003e028a030c00105b20df404884c300c206ec6c580791c8a38dc6d084ef0ea901e60dd8d8b11561aec33b9181239e12ac44d80791abd02466c581bb0bce1764030850d03620294048830d00f2474c06488ab0d76052c8c0889a8193362c03081bb1c8a381c71b8da11ab2032438e40a58d4212e2030c001004600041d2839d0362024419380a5081e0182052c3a5073a06c40488327036600040da87bb03760eac16e83b7075e06bc3048105044a18740188dcb025e02941fa82290cf21c2428b414b8376362c6a98d671a8a052c6af41af873a06ec1d582dd036600040da87bb0bce17641d78227067218740d74339836600040da87bb07560ebc113839d03760b742f385d9067206be1cf81af05b214220d7c441035d0b861db82e0836306c4000444188c2362a1cfc39f1a2233e40fd8cfe835f362c0d781b308811186230812302424842230cd8b035e06cc4d8811d15310f363078c6687030edc302889686fb01e48e94335876e18146e341c9876e0cd20ddc1bb0c0a00020ddc001076e06ec44b846a83770b6400041b18bb2178416c855a81471174051414f80020b6407a886281430fec1c640398136199a000c5e10bd6000401c846080fb03d48f640398002006c25a86c2800300048ee80390002053c03c8d57046a0f346968d8b0bb206d40d785eb1b3e061403e894b072234140508091159e08a44658aa51c4a249407b91ed08f5028601c8e051b3e00040a780791aae01f41e68d2d06f220d411a83911a0a01bc2ec85e10a76156c22180f708d247b470f407d9b1600e4000814f00f2355c6cf8185079a34b403785d9036a06bc2f086bb0efa028403e88c5016202cc12c8463085a11a44a78e1f0ab6349c30a86a10caa17f2050cd8b0cee1e94050414f80720f34696814f007200046c580790a0a355c0c28d9e814706d40d8809680f713b42db403b8b0245fc0344039836a06c401d80390da600e400083ab035e06c41d283af073a01ec2f28867014501ee0d781b100f500e600081af036200e407a807b8bca218a01cc03b000201e4228806f0072362c00080791a8a1ae440c8451029e01ec08f837f1b420f0c1fb8060829f1c3c32e407b836206cc4c181b50366270c03d892c814306140a78381069500ee0dd806d08a200ec1c384c314fd00ee0dd806d000201e422880390fbe1fbc0d881b3004200ec08984c3070d00ee01080a1055e03dc1188e6906f900e63498777036206cc11a8087070e130c08a82af071a) (ReplayFast.packedGroup 6 0x622163c1bf058e3ac47568ea90c5221cc8e080e71d150b1e0d582c6880f3a9c85c8201213105c60b886dd00ee027c203828704c5101e0d582ed17322e845b48b97172a147c39e836308fa167c2b788550e5a215c3b3883d026211b42178385922e039a131c2ed066206fc12087dd0fb6098c64e8c97086225f2131c1ab0e7a1d7c1b18bdf17b62f7428f856f08fa167c3b640e385da274c4e08a0b140628041408363066206fc39e80e3125605c436e8077013e09043ea8b9f0fc2201413185e11b9d038e23e828105da06b4053807f01c6250a163c2ed006e25944ab89550e7a0d8c19887de856b1cf41b184c884bf0bcc19881bf1469081e34c86130bd6175c10f818f0bb219e431085f70be21a3433886570cb219bc33986150c2e0f440e786e70bb6174c29586ad04be2cf45a889af15f62c145768b4d090a1cf41b1859b04fe0bbc1988a21070a170c45f8b170b9a1cac17f86f10ab2157c07c820684bf17ac2eb86ad0cf2188436b82b516022bdc4d58b3b15d22d0c59f82ef04fe11fc198873d06c6170c1c284c90ae62c4c3b38a4505fe097c1a78a9706e206ba15ac4850ade1b0c1638b5515de2bf45838b450e7a0d8c2cf82b4858f15bc2428407058e0f745758b4b15f22c0c198827f05de170a163c3bf227a42d48a090ed1c4218ac43a87c30ec20b1a203c5990b362d2a163c56f077e12141a98857038620a40e28331046e101c1638ce48d8715bc1df8485135a26dc2cf873d24c11ab60d589ad135e26ac4d883bf07ba387233cc51b0a4626ba0c7c6130bae14d432b8615031d087e30986210be20a8c32c8617043d17662ec86571659176630985eb1352175c598851f035618842b786710cb219bc33985d88c430c1437445eb8a720c2c376421f861208946c4821e8bb32b9c5978b3915ea2bfc4d4859f08fa1cf41b182b584fe0bbc15a45c38e7a0d8c2cd880c8b2312142b788708b1b0cc40df8bd486a715bc28d88571072147211dc805173e08ea172d099213e0fec84d42b586622032099cb5103b23152090c121056a1a7409942b581b6061c15a83a1069e176437742b5830e036c39285850b1a0452099c6530bf90486374865307420b94185830506120bfc32b86590bfa073c39886e70bb6144429585310e4a026c1e886f10e021a843838729024204cc15a8c03161a303460b8c2717ea307c611832b06a60a1c2428569077e16442538e2710190ad62f582b5189631346308c550b8631722f5cb4316b62d4459c8b550b8712141df85ea856b0a1c0df82b518fa31cc6448c8118f2129c1df90b6856b0a9c6e082b4826706ac4fc89eb136e27fc0df82a71b7904864c586c3024204cc2e186ad1cc1170e0d589a713e627dc0df84a71b9904ce198859b0e7a04cc14383850b8630e46198c35090a0efc91b45c38e7a0d64310886082671cf4099872b117a22fc510827f0b8617362e685690ade2d3a2e6cb410ace2cf22e1c73d0eda21f42428b3b0cf22bda099c35906be2c3a090c59b0e7a04cc39588bd0b8604845848b010ad212143b645c38356170c2e689dd13c6279c1df898e82430a1c2cd81330e5622fc39e8a210656277c01e812082670d641af8bf08243166c39e872b117222fc3b38a2102660cac0908bf08d871cf436182870df2308460989e917fe16542b4848503560d64195880c8d871cf458c8b3f0d8626c45a9835f090a06ac41d46f986620a1c0df898d186e315c4fa83590b2a06ac37c498d8e7a0d7c4c68c7f18ea27ec2ca8569090a06ac406498d854e42ba4c5c73d1316310c6058a0718d62ccc0d58287037e0ad24c5c73d0b36262c5f98bf715fe27841af832b050e06ac6c2498b931a2c845888b3113162cd24c6c331050e06fc4c9898d188226445024993988a28244c8c1ab070926362cd84a7219e37343568c3106b21be2394c729170e2df45df8bb917562e4c5d08bb5054e129c1df91148e531ca45bf8b9916e62e6c5c4898b17391ca639e872913922ec45778ba7176e2dec0d5803d0ade12142ca8cc90bcd1ca639e859b131a121439484850e7a0efc2b7898f137a2e140d59236931f166c39e835f0d5a38c4396498d974a2ea45c08b8b16ea262e25386ad054e44aa394cb83138e2ecc1af86ad035615a4396436586ca1ca24c4c5d50bc6141a4c2c06f0dbd260e8c884428f5f01bc35d417787760af4901817705d1070630587ae829717cc0a541778bfe17cc0bb81c1164926063008000921705e4485497d885e1d324bdc04f0be625d61fd88dd18b5149e30083f307e2145c3008526927700c424dc6011275110624d844092e71a840004449885e16fa1efc3fd24460f7c22484df0a760f1426184ba92d316c454e42eba49217cc17541cd8352069c0e644718ca211c2237c47308dd24e601591fb12720fc24b3c65108d211c24b0c73705ae328a1a2c345057d09e601682788f771eec1ba816292bb0fec323495b87f6364a4a9c6dd01e2127433449518bc648d24a7c0730b11168e16785a2929701ac06b89690d75251e00380050c32140426084bd128b0fd491d85a70af6374c0d84943850e0cc41ca47658682057452444918b4e12440d84295852a0ea41cd82d88a4f16b422041e38c0200642b68ca90eca078c29385830b5a145c0d841b5881e183c30085010d3e0fcc1f78005001622ec0da84c08253)) (q (ReplayFast.packedGroup 6 0xbce00b8b2685cb003c2e0429f8c02145a132c265053d0b56305863c8423184410840c3802e030a0f6c61703d903f623b80fc858f1a7c4a342bb8afa124215ac61116c10a8e015841885330c445454293804e0ce2144c413073d0a1e1ae82ba85071b442d786cc80b7128402d87a884d7002c00380918c1e0242131c98907cd097e83282cb20ad07b600587f504e22f040f688af04d608ca110c22704420bec6e542418b5a16bc345423b924212ba11cc4950d1504ee28a813a844b1b2c11290ff09da441a112c4ef09e643e210fd02f059a403a103cfd9059a3f92102c589238d0766427880883a3159c11c41cf94420dea0e5cf771f2a3d940938f968357101c76581fb1d69064e30c850107dd063e2a981b08313153426a84ba82e30b5c16a81ae82b71a7c260414d8c0e007209ac06f05a104ce0ff82330e96227a090c06f0e99047e201864681fb00bc69940fb804e03a406540f380de114436040ef80060042071c0310c3a07b206dc17901290316307840f0c02191437085311155029e3b791a72316011409687ac8123103c293408d87761efa033c3bb118a0c94353801102d6031403340818eee462c04483c702da48ba033c375157900f62e98a38806f00f401b800f00120a4c01b83b70776019a03fc5550e29019e033800f007a00240c3811680cf161426e403d806e00242fa8349060a036c1418621030e1bbc29585350cae196401e81d1057d00f628885d30bb61a9437883bb0bf60ee42fc82a3035e1cbc174835106de0d9c4b083710d161c5411289510ab6023404f813d007a019c489859d11e5019e2de85b90512166c477403d801a003c0048067010201fc48780fd122200f446a4081801a003c004890301f6241c01e88d080ff15bc1db8485077e01fc48988f311b6047c6bf848080ff1cf439640679212234c475890d007b047c1b283d7032500de09085f10c2618842eb821f031e081c14c86710cae196433786730c2a185c1e881cf006e01fc0d582f30a4600f4040806701222dd45be8b79014e2dda048c6210bae024401e82f30a4606ac2eb86210bd6045409a87970ece1e7c41b885d01c62eac0778bb481c70ad419480e301e62e2c5c684850ade0b1a079c73d01e62e8c242856f0a3a215403b85950eca2eba079c34f08fe0b1c2b7856702b62ea2071c34f174a2eb45c78485058e15a40ad8bb280cf020431085d7012200f429182f30356038c0df833105ca1c3c03380f3233e0ad2079c5d702660bfc37440e3807a148c17985d70c4217ac0718c11183e306424283630b3e1cf40d58115026a0d3c0e58767072a2154195856917fa056c60e40e38a460bcc0d585d70c4217ac07187970ece1e7c41b885d022a0d3c07982b5065605346078bf908fe0b1c2b38c1502b705744d9414d8e7a12142b7851d058e215403b8bfb0b2a1d9460d40f3982e03be1df856f0999038e01e85230299020631085d7012200f429182f3035602040718bd317a22f345e780a78e7a121405340e3807a148c17981ab0bae06fc387806717c62fac5f284850b3e04d439e8331037e1e5c0e58767173e250c42a824106b215a42bb807717ae2fa43b28a5280cf17ac0338331037e06243cb8b9f02e20902040c52303560202048c03d0a4606ac143828101032dbc5b58b6d16ce2dc40c484850ade1e7c163407f8bd601fc1438281137101fe2eb86210bd601fc4ec89cd13b627544dc89d70a360bb439e8485077e15bc2cf858d03b20d4c1af83590102273c4e8897905fe1da203fc5d70c4217ac04880ef19fa01fc0df89c301c6271a03fc9e700fe278a077c4070e1e10141fe90c280ff12141df840703b2038c0df89eb13ca1cf42cf835300ee01fc079892681c7272c4e2873d0b3e1642048c5d70c4217ac03380911376270c4e389cb138a0bb4242851b077e15bc39e83630b3e07641a9880d00ee0ccc19480ef12ee26fc013815a8123175c31085eb0122279c4f589e313ca0efc39e84850b3e038c1a981d99b8a37a40fd8e2881c705c403340918bd60bb419881bf05ca07641028091142a038c4f9420583b206fc19882ed0bd6283c4f780e38e7a0d8c046823a8123146c2f58485077e15bc6e290b51b9202444fc8a1305fe0f744ac8a1681230d8c2e1880d0b1e167c508852b0a1900de10f85f10c26188414c8659039e063c2eb86570c2e1854339866f0ce2081c2f587170dae00dc01a80e305da097c04889d3138228145058a0314020cc40df856f0b3e11f41028db7011a098a102c3630e7a17ac15a880d0fa21444102918d04c707644f6425f850e0a045b44091835617ac31085d7006a038c1768091192a2e5464b8bdb03120cc43b382b4812306ac2f586210bae00d407182ed04c606243b3809117ba32745cb8331056902460c4879f0ade147c0d5847d01220b1c5f040918a3e06ac1768091058e097c5d042c78e7a167c2e7426380ce2e64131817180ee03bc0138c64812306ac3cf81710312327c5cc83630121062628f85e682e3171c2f340e3981227846068c07180a147c0d582f30e7a11f4053c59f0ade49e201bc037181227845e58c0d16e6301c602851f03560bcc14083630e7a11f42cf856f101a1db419588bd0e5610b421784650bdd00de34680e302e200dc14382c6806f2e644aa8ba116d22e5c5ca851f006e029c23e859f0ade) (ReplayFast.packedGroup 6 0x41233cd18122f60f8c69781de8ce3103c1b744078d3e101a337cf1124363a5220ac02b036211bc20a8d328cc7013c2808cb10cc6187c02785f3097a1954354917c8cc717fc823465788c6122a32ac6130e5e0af4298868e8c8f119c2e44645978623b231ec2cd1f6918ae3288543130918a616980a88c43368c0ef45398a720d1a2d2c4c30c810206157808087cb16cc2d240c989de002c8c0878d22f60f9423180c88bd7112c2618447240e34d2041c0d70105179e3b085ba8bc73adc76d81fb1d55178600f809c8bab124c0d9414b809e052a215c5d508550f56003804f07a90bae01184d705d517662be8583097514ae0d8852b0a6221aa2ebc49d0cc5134e26b84d2883f107c49245cf800a323a269c0f70975116e269845a8b9b00c40e443a3874604622e3c007009e49222e1d00d1f420614830430f80360c3a2e0c60f0971152e350854b19bd009601281d48b7b1bd463187988b73093457245af8c0a25ca2d0c69f000109f630e84bd04fa1302244c60f247616841f944078c3632c4280827d097905fe0bf8488835706ac20385b9040643c22d2c6c51a79114e08c8453022504a626181288917122c5b285ae8857174c2d2842b07dd0f0e05283c28b7307e420345af840218b2229c30308a5168e0fc81c48b43105c0d8434b869607fc371821b021d0d2e94087350e6e378c1a581af061213a22cfc29b114904561808307022916563eb8c631b85163e275889a8b1b17cc2f88061164a1b522c2c04f0be630b22bbc07500e63bba2b8c5b30e7113ee01584fa84fb00c413e41ef83de3d022b7c6510c9d15a64a787cc8acf013c2f991c1163e23741f1451f805208fa224c813194a11240db43ed835e07fc3a5437b85960fec3e78c5b04b220841f6823283df147c0f7837b0ace3cdc38d80731dfd14d61fd855e83df0ffc29a837b0ace3cdc35c8693104a1dbc0f7803100523c347a88e7118b60fec1018b9083df1aec3be86930ede1ae440c858907fe0dec2b38f37058217d42f8804f03e207bc12c81f30b920a3c738840519aa011438d842f1dfe02dc08e8f0c8acf0b2c786437b87fe0dec79b85350eae1f9a2afc46900e621a21bdc37b1ce21c6c77f80730a6a0ffc19d87c10fde1ef45e445358bea17c42f991cb1e5105ce00b81728a5b013c00844fb809e13ea293c04f23d9147e3028f488a3b1e1c6a683f489f714040a544e18be209dc11786550d0d069e0bb872f234213e43558697037505460d381a902a10ffe02785f5071e287c0398491147a0ffc242801302e622cc52581b9147d0ffe1ff838f143e138427d851780e611a41fe886889c3145c0188a4b00561214459838f143e01cc2704517809e17d4248874f147912461c78a1f149e013c28e8a4b0a2e13ec39d87c10f9a47b4248451787fe114428b451d87fe11441d784fb0a2f0e3c50f807307fe11a41bf83870d72133441a88830a23129c22144cd80e6013c2f9837f1c860e1a1c7c38f0e36292a1c7c04f0bea0e3c4af8484871f0e3c27d802f099913864298a4f195608d4118830d151228fa266c04f0bea004400d8a3d00de132c527438f871e0ffc1fe88251032488c32744cb8d261aec8d3917b0b7513263e087cd0b7512864298caa892316ec242437b809e0dea242c5ff1dc5120600d8876871f1d843e18a4f0e3616ec525436986d20e3a23ec3b924b903c602b830701e2178c8f042138a52141a065c39b019502b62ff87f88157084c8ce40a98152168409589b50f1e02b433b40a9815220941f280af01562462054c761247e02a48bb446d8c3a0ce222fc46307dd10661668a2887af0b3427040cb8542032a1c4c6510e99079e2968356809f1814027406983e222bc422839b05b9013e07b81e700d2013c1c481ed21e50e260278389227e181c23683d701ea117c20c804f08fa117c20c804f0902407223ed0bd1fda313c8204465830a168a1ebc0f508be1064303804f00e60f5c10e8fec87af117c20c807308fa002c303846d009e0b2c240904107ae0614328894d08ca42fa240c073107d11f6236804f01ea1514421446d809e11b422f8419009e01cc0f6821d21dd11b630390b688cb0c340fe445f81a6013c1c4913e8833013c7d94069809e258c02784191f3e03d482f900b00d20964119830d0a8a1602034c04f201603d482f84191f3e117c231806886bf0d7c19d87c088bf013c518804f0712444c00585f107ea137c44e8849009e10647cf80730d7110b63e189868833013c1c483e781a6444a1ebc5f10fb107f62f981fc83cf17fc0f3426784ce0f0607486f6873f112c26541e7809e445c0278a5d009e03dc8a18007001e0e2489e834f1f62002c0f3830d0be604f418b8545229e406c0c285a3229a07f6541872f03fa4a220f3c04f0e86013c52e8545009e0e2489e901b001e001c0f6834f21e23ec40f387a7145a445a1cec54304750dee2fa828e86eb100c100885b02c10dc6119848304e509f62bd8dd304f90dbe0118cdc86cb01bc228845e86c70fec1e08e4307c50d7e10181c486b30e6c3dd434b8bf215c20a7c5f3029d0a4e038834a84cf099c1494207956e081a033c55700cd0d4e03a893086a30c24377434f805e2b6a1a4c3c907390ce62088938839b01d40e6423f978a08fa13ec03104f9062607a8188865703d448540db8036036a0eac60703a9))) (q (q (ReplayFast.packedGroup 6 0x1af46e580690d0222bc20a81bb05ba1c8c34b40cb81962112324c1910e1a1a343b2906f2112194483c85c910661924188872c8ecb41cc346870d032242441dd9217212619442368029005a41f42e491c10eca1a5406084631cc51d967448f6108d220521f4c76907d118de01883b904e22cdc31b86848d1b064401883b90e1a1a32395cb5d0b7d1c3638684b90e5641ba396c0a31efd1cae83c81910bd23dfc234864904e20ad443c8e9c8e27253c2e4470d832200c41dc92170d2a32ec13886e7052222bc1168251035d1a5e90687128d1b485c236c46d0fe90d2e16788e8852f18142d041918322416212fc34b2439064614b819120921c5c1bd908a8323097c2b381908bd745ec8c0872f03be0774160825905d228dc345459188ba4b222a0c30d0a81159e34e82e089f31a7c17044cf8a021a7c65884bd099e45f42d4868e887732a42f5811a852f13e412f81910876159c84986510c4e473c8e285bf230214942a18dab1b5e41f434684e5052e16441f0468d88d21a347c045678ace424a331c02f012113e612f81910d2e421225fcf830cc63a8a21dc601076e487212fd07304be12fc849843b0ca213e221dc3b90a8619440cc85c910661b1c1c480731f0210ec78d44f989f241f2380c07312cd1a369208277184a4a0439b8326897f097c0c884bf208241dc328868d20e207ec82f84b30dbb0b2c7ee468d8c5e41ba331d21b1e3912fe12f8191097e421412f819107761a7c2fe804f0856424c328907d0b7e188c8c0918b12f60ffa25fc4bf0c5e422483c865111621cb2324c44b08a21caa317c3bb1a5112fe2ff893d0d3e4212215c5010d3e32c425f84bd128a45f4015842a84bf097c83944e18d3a17fc90b8af10697115c1a5437b8b7e18bc311425f84be064482484e1211607ec83e83fb06f6114478d855f23c609dc7c044e18d3a0ee42fe908b03f61384039866284bf0644324825e8ca701cc03785750aed192634e85ff08ae485c0cc834b9616003434e85ff127a1cbc34a81c1250209dc13a826912a219241a5926689f332147f1446188a22a9a12fc25f21090dee1fd8ca51a26204c231885b1b52468212fc6dd03220dec34680e104be41c40fd906d009e1a743978177034e137c27c846308c2194c355c2591121097e0c886dd06f61a3434e80e1009e1cbc0bb84df09f2069c231865311220964355907b1fc2097c45346ab8d5607a2329c653092a06ec38641a7809e1a740d346ab8f9a470458f897b20f91a360c880e10d3a140402781768cc7419c3ad8fe286f741041bd90468bcf198c070437b87761a742fe804f0cc6410c81f817709be0dec7eb4567881e19443138525239e130c3b280051175064682c81912121104627691c4832310442b38191094a1a8c170452d8ca20e72284c44b1519116e2b7820d8f86179a0c8d0490822159c380908503220834328856f0b7e1d84443836f08421c2474c420d8d1a3a8a0c8c1f901ee008c1b784d707ee424c2b787750f86011410681c4818b47d40c880c519b5026e22e845b04a625ac04d866c882342442b386ab08220b8429685092116419c83e8f1b0d621eba296c56705c2181482483390f32142630287968823159c3d482e087e300641db802b23f610441f8852d0a111ea635090848d571aac848479788ba1b2a355c56720921e5c35587a79952108426c879b89d2335c16a46ab8c021e6c83e879909d61aaa3cdc1e3081e05bc3ccd0671d423c6c0fc806f125239223cbd0850f0f18044b944679082119a3b6c6a105c11bbe8bd86ef1c911d9e2b787611c8e3f723afc6510ebd1d961f984df2389056634a85ff03f232ac0ee823504b202b40ac886c8aff11dc2bf475f89d60e722b3c56721211d5e1fd86390f69159e2b390588e870eec90d86ed1e251cf611a872989d2208c05646af8ec216fc44386ae8ac70fec2b1472199e2478a2b3c5670e521cf4380c7010ca2423c83581fb059a3f9c3ad86cf00de2d22380c5bf22f61c0432787f10dee3f8439090648e7b4134328903f059a1b3c0908f108e53159c394473185a61aba396c5c910663dfc23480a301e6112c395cf1704a602b2394c7170b7e221c8bd87010d5d1c5e32890928e130b34357416790b641940b390608e0f114465246d7846a071a357d17703be09640f99281021e1c9c36b86ae8e030b341698fda89c33e0423b84e08df3114446546ed88a2261472a84b68d87114403780a08acf159c8484435886a10cc1c3843f1191159e36190590ace41f483386ed18da3f8a2b3c6f90dba412484280e120fa422c0fd83fb0ace1f3472490668dbb12e484246c38d86424482c9049211607ec83382cd1fc61d6c36786dc8df341bc42180e08def07ec25946c3a1221b0c83946ef83e613a2361d0590772485c83382cd0dce49044b58f8116b23c6c228880f071a07cc36146e78d2a17fc37346ed8b9246f418692410dd3253c7c046e78e161c248e692808dbb01bc78d46cb84a630044b5451d83f212ca071c60501c511b613883e481c709c430b803108da1474071822184ca08821f2d28107ca21b2362c5b308f51b0e1fb84e88d5b1a541388e630d4a0a7c23d45bd89d616f2355c01f08ba3142354c4630f3508f6274823d021d1a9639a92808cf31b5c33c4699877637ea147c0f7051d1a5e34f92128d1b135c65441058042) (ReplayFast.packedGroup 6 0x45a22ccc1d703f2178a29ac8c7224d113e273860f0d2a03121d1c0af00ea113c3028677239e3d4427385990cee473c320889d098632cc2c487cd07463d02227c0af0c0a01d4227853509ce167c7d38fcb1fa2185419c8e83125224ba2cfc8ff0b3114d622780af0c0a0edc44b866e873f130c1cf444f815e181403a873b0cee1f348e7844f09ce15142cc859f070619042618cb3074719dc3d2853503f6077c46682af054e008c1d14535a2da14d4771459f8cee473c2cc873b118e44ba2ccc641113a130c26f85cf1175139e34e861905c111fe0fd8e48889f1cec3e68605076e113c890915d112e07ec7249160889f1cec3e68605076e33ec32084c3195207de89091610a6a3b5a057c0af228a02bc7a480af1f6602bc03a873b0f821f3489f81f706b7452c88c888f203907de33b91cf113a137c2b681cf82b23b320a8c4e90b3e0b52057c0af039e3d5c03a8151089a113c77f854503de0ee44a786770f9a1fbc3d281cd1a72225c7a08f5b070619047248def235a144c27381f703ea0acc189880c839f073c05742e7802a02060408692839f11440a88fc500ea11440a885e70986073c11bc4a322c9073e1c683f70772183c2ff8cfb05aa13a440b8309068e31a469d415180ea04ee2a286770d720e348e7883507ee12bc22184df08c6397a057c75322ae3d4403a86770f4a054435c8835239e16243e687c108a222a41c68443098a131c23f86470b3204ec46681c303ba0cc411b80af03be356c1ad82e7039d02be0a8880f06b60b9c057880d02aa0a9c704413b8b3211fc1fb81f303f607e409d882910ae13a471e47538a8a455a3a8c2cb0b2d1d0e34e92128e6f0654205c40b104e1eda2dac5b512e1143e166850e8e5b42d40938fee894f128c7d143a38986129c1d14721859a23a238dcb5f18c6364a38bc1f9102a0ff445a470d89e614f2040c0810f411be630985ea8dd3222464d912a8d7b08742c484c91d011aa67de84a322b9170e89185c31b3919be7d08f6b02923efa310c5890831179e03883868ac72224815453d85a6165a251c071043911b630a906c86eb185483c4363805a158c35e802d20920d8c833837508da184c0fd85e708cf13ac35882cd08ce1882236c1fb0b7e12cc35882cb0c263f921bac14121090d8e356907c842f185483041678bee473c3fe4141805a184c01686e90ca6085c0a081670bee17c4236416786ea0d8c07b816686eb187482c43638ca2185c82e41678a7a41f20a0c653042e1ba4324802d0bee17c435680010282425483f90750ca21d5a0a0c1fb02821d9c83b414183f617dc0b382cd0dee194484083fb0282228426f84a2842f00b4354802d0dd2413430a90432096194c2fc85f70be2085c32884a506c61d442798a6686c719444ae85c90b7e11a48e08b1f06ea3dd41b1866e8d5b185401646538c9200b42fb85f10d5a194a379c1f91c8d1ab63748649211e194482384a5005a17dc3098617211a415c52386ac8dd300b4103856288db185c23645638c2e4162224c43d086e344a103c02d0c2600b410385f112e641ca103c02d0c921af4824861503ae059c10381fb0dee077c22487cd0ac641fa224c1fb1c921f348e08b1f110241f20b3d06920c2059c22446bd8c92422a356d065059a16fc376917b0e423c62354c61720791a3630b861520a5194e00090708a7b0fec2fb85c90a7a47042618865097a137c62c86171d2e1d0c7bb436388a20d8a324c60b005914d60fc8e4888db00048284217800241020c8c917102900b60c8802d2092085c38b853486cf0c446d686ad000a11b2113cc2504660c9c1cc839b06ce089c0f5456784e21fd4457922105b9038e01880e30fe9088e138886d250234044f8402d8446159c01642238446064432482170ca50b8e8e0883305c5194e848908520fa3e04275837e8c931db4016453596b22a4a1cec4ed0739104627588ec85ef13cc137ccc10b9104be27791c4805b064401684a505ee04bc54d907704de41b47ee84ed062211ac7bd426fa0ee194410b8f7b00e609ba097c2f70a6a00b40c8812f20da3f7427687630c9104be34e8843025d0bde016865305ee14d40c88217082201bc4498576882319dc8e7868d08221a5e35c88250d26462c1fd92230e991a3613892810e6e27c45e283268823423c2088fe08ca7064429a876305ee0f6c034823f00522474329875310d11a0623182a48a6b00b429a82f68c930dfc7bd4535832214d484845e798da3f9229ac4eb06fe085c7c040ab863e02aa17bc22320f909e6228898484df1c1435488ec84470ebc0c841bb88a208d41c8402d805a4212065c073071101a634e9217001a2c2c56a82f7035e05c4379402d80d206440dd853520ee19442f385c90b12253c0378f7b1e2a00b413c826f044603ec06545358376064403485e7209219243b185348c9303dc215907c8377064403481bb0776210c6e345e78c5e01a20ddc62f03220eec6e3804f080e1c6c0dd907d0a6b194c845836187f62a4c434842f071906ee31785e7077606ec6e34069a10a41cc0c8864900d20d8429a8651211e4204449831116921be47c14535842e1ba42e4436180d21c5c0c885c906c21ba213ec073152501a6324819120e60eec35085fd00d21c6c845907d0a6a3e020ddc71b208e410c29a8f7480d309c435083bb0bfa013c13e84fd0062)) (q (ReplayFast.packedGroup 6 0x8747e188e109d607320a9c0b3009e003c12d855f07ee11a403a923f106a209435d81990a8a19042c784430986112c11b40b380ea02cc0a98075009e003c2a28411043a073644b8fcc816707342af83f708d201d491f8835104a013c00781990a8a129c2c7844308960f54059425d809e2bca0aac03700a201d40aa815300ea013c0cc821d1f763ec403a8641098632cc35e41e98c2a0ce20aac03700a2013c007815503d2096e251894f0fde1f341eb889722cd07a6251894f0fde1f34027800f112e07a40a4916c83d30f5c819415580a205540e6c4a3224d055602880750d221e8c4a788730f9a1bc42a281cd02aa197c1498581065a0bac0fd81e912de097412d82c506321fdc3a0880285d7014401b8289809e003c44b913082ab253c3e687c1116e4042028c03701ee00dc02883a31f8a2b740aa41cf8986171a0aac0750a8a104402781cf1ee102ce44b901e80a300dc0aa805100ea013c00780b303f216243e6828904d63e7c7248cfb1f690a2603a85890f9a013c7d08e491f7e073e3068af081670144059826b1f6502ce7dc8e7d01663eb20aac03700a201d40aa803506761f043e6828904d6167c0e7428980ea1aec3c687710d7220d419d87cd03f20144027800705d644fc14485450c82130c2e383d907ee112c45a844285d7013c007813d223a225c2e14155806e014403a86b91092055413582eb05fe15b476642ff89be1d44470901885d73af488a856d09be22720aac94f02aa44fc1448641098632a476b42898fde1f34027800f19f60f5c8ac41559d7e444c88e80b38b4a32a2028c19900a23ee40018fa280a306644a79157000601442648ec080a3000c0cc804f0c1e2bc4895856d09be14f45354037851202cc01b85e300ea1a841dd8155112e05dc0d384df00a10a2605980371f7a0a2403a86a102aa140432a84bc851300dc05985c11f7905567b7828902aa1d6a144cfa91f4a3d9c0fd89291c8d077e1448192821b181400040b3816601c401b86b90d7620943b8917b021a077c2f182ff0e2e11a444d88650ffe137c1fb82eb22950bfe35d917b0d722094350889b10ca137c1fb84bd05d6195417f82cd1dca06dc76742ff92de3b8a0efc10d00e21aec8bd80b3006e1a841dd85e703be07e472482ff0c2a17f41ff888f19ca0b044fe903685ff01c435d917b0a960eec09e915d03d2339412c82c103ee184c397889711220ba4321868b09fe125429541df83be185407084a30909077e03886bb22f63b544478e8e821b01c435c8825016600dc08683db0bc6226c43284df07ee0bac36983db0db1043603886bb22f600dc05981d70bc6077c0fc85eb119e12841578235021a128c8088e472261077e01b80b30bc601c42c487c10d7645ec0eb8ebf1d8607ec46681c303be3a34157823505a63b1c086c501058e0af417482ff021a0fa411842398d420f32092c72f0c2608e444841098ec21fc41eb40b38c7a01c401b86bb22f6178c084837f0abe137c1fb82eb024a0d6c350837f09be130429d84bd00e211a40db866f01661954819412580e21aec8bd82cd0e1a25bc8184109806e18f42f191ed00e21aec8bd8109111e4572084c4a3204502ce2af846900e21aec3be86770f1e06141658401024a11d4059825b021118f601b863d0bc611a4350837f0946137c80884c10a7600ea337c4511306110c26f882d097a462c48f41b788d206da323c4f305a626d231ed1ed0bce17ae251911e8bcf00dc2f1c6a10d31173e67d8fc68b4f076431e86ce8ae71f1c7234535830a24fa04cc3c90c0a094c22e89530131138e24a847a894f11a4537444d83fe138c0d743d183b24502049c619012502be30a809380561f6201bc0af1f8a0f44049807507b61aec1bf917b09be0e8c309872f05d20af4160917704b222443458495006e11ec2d3840885c70b8c2e4425f8bfe11a48c0825f07ee21921e8c093015e0e8c1e884a322cd0f4604980af00ea1aec8bd83a307a239240fd916487a3024c05783a3094e449a1d1c55f07070fdc0c6425f8c160f6c27482d50d2a0c24375819712a230ba0c6c4e905aa0a541848b0b035e07fc3999280818f07cc39e40af812602bc0c680c700ea1aec30985eb02ab07ec7e540c780ea19dc3d281cd0b121f343e0923f109215142088fcd1ad207ec4b781e9119a070c7d482c3059209fc15982a715ba2274401815509ca031a0c6c1d900ea15142088fd0815f024c03887590d76209441a818d08d2163c2af8545015e0fdc221844b0866130c1df8237846e32b430985eb03f6452a11bccad22a1063604980710eb220d441284690b1e157c2a280af07ee110c225843309860efc0c681d98c1a1a742ff825e831b17fc1e89150815f15143e44093812602bc7e24153843a3f0a057c093015e08dc2ff853522ad024e04980af02a601d410e8fca82a717fc1d1893d1f79024e0578383012504ee30a82e0812702bc04986a900e219dc8e787a50b121fbc2a281cd12d6128c186815302aa16040c68641113a15cc289912f235a452c72b81d9089a04ea049c0930b3f17fc29ac93d07471b9c4b54383803e11742d28520812701c433b87a50b121fbc03b854512d60c342c0815302aa06348908383055646b43208513056615cc27a88510f66024a057c3a3015e455c2738075089e18142c487cd0a6a185419c85991c92) (q (ReplayFast.packedGroup 6 0x11dc2c98d26867301348ae42ff8d4e0d8a12dc25b04c30874496807506c5096e026912e83ef3cfc90d8ec283c712b46378640816b151405a415583561be205ac075016a078c47640d9945a211c52b831a809b03640aa804d04b607dc51d425b82aa0024641835883ef013c0078cfb00ea1aec2c4917b0fde0f5c3c9404d81b200240fb804d063601d42a286410d22130c3d185c707ee493c2318a5a83ef036418d804d02aa07dc004404d82aa036418d819900ea013211ccb2b04c10556004835901b203dc004823900ea0554004911504b60bfa0aac0d900120ce40aa831b009e003c2a2860b04ee49042fe870b0d16118c537415586720364004831b009e003c67d835b04d601d42a2815486b706641f3433981b20ce40044359926e0d8a19cc239067103260648794839f13b42b0875507ee073a19cc19920150cb640b810e863703d41b140d9801224dc06c420580de081218ccc6d19090b9e21e843710f10206037845101010366173878700120b9c0e680d906c618041db8cfb00ea16243e687ef06320f5c76f8ac120590c66760912b0de6403a173c5e301b20d8c173911500ea16243e687ef07ae07648a342e781b20d8c03a82e705ff16242648edc85cf0d8c03a800901b216243f787cd04b60f5c0ec916884b7096c1c1838c84b7112c22883b11e79031e35c88190f42031c46640d981b2002411ccdad0dce49020fbc0750c020edc32088e10b12130c26f87cd195208e467d81f6847300bc64741cd876e1e7206cc0d906c601d42a281cd0c82238420881e303b245420f1c075247e206441a88250a8a14fc56f9222839b03641b1800900ea49041868a8904ee08bc11a84a1039a15fc76b41cd957e40920cac30f1ce505d6654839f023503661b1854500ea036420881d92269059e017849a82ab197c89140d9a24247b403a85890f821f342dd8ec4816b232491f84330e0a212440c84a907ba0f1201bc483113e0dc2004c03706c603d4004405189da0dfa026c04f001e33ec2c487cd0fde0f5c8a8400982aa00dc1b18009009a02d406c82e700a20edc4968605039901463788051016e05d206cc0b5009a00240aa803706c6036430083b702ce019c2e741678de20144037816682eb0b3432787610c69059e033808f1df5036601b80d90c020edc67d8fd081b318043788051016e13ac16691bd0b7e189c395830d02ce19e205bc43f087a47a205ac0b5009a00dc1b180b701b224b4026800909ce3f3206cc92d1f7502de0aa80b5009a00dc1b186a70a0a096411a8fcb03f62ab205ac009009a00dc1b180b5016e08e47e240b780ce3ee205ac1550012013430083b7006e0d8c05a80b70c1e48747e840b78e863efa05ac6f100a201bc31882cd22ee36d43e687cb061a211c3f68def055e0aa477f4051859a162439087cd0fde0acc7249177235a07d41aa831b04c21f8c3fd404d81b200240aa803706c60144039804d129e0dfc3e684df1c660e0405b405181b200241de8155006e0d8c028807308d2157c4a7837f0a2a1f3427286bb0efa1a9c4968259016902de35382590dd240ba05ac5ed22ee02dc05a82c9032a1234205404d929e1f3402640d981b201cc0048155006e0d8c4a787cd009a24b412d817509ce47b477241758d4e0964444902281b300240aa860100e60edc01b8363129e1f3402680d903c6183c12d921d1dcd036630083b719f64582026c2cd0c690026004803706c605d4026892d1f61013601b836305ce10d4261804d0d4e14144968259046a3bf452f806f01b10b9e353850500ce096411a82f51f8505d6004815502ea169c0048155006e0d8c35382591dee01bc4448f6882eb055401b836302ea023c353806704b23bec03788891ed905d601b8363086a130c0ba804d803605e415b878506061a9c2828359009905d60aa803706c60b9c21a84c70d4e141411a831905660ac417f8259046a297c29f923f0b121a4c4998889104a20643e6877703ea488c8bb83bf05920cb47358cef19d605d4044432d846a00540408eec86331e8417fc06f1dfd0b9e04782e71dfe01bc8f6825b1d050b9e77c806f08a2141411a84a105ce39f2175c17905d500260048037011e0d8a175c5571c6617944b48a2285530adc6bb8a2284eb060c154400982aa00dc1b180090d4e096413a894f0f9a3474783427580e6141411a86a704b2019c13a88891e120b162348073086a1ae42af837f106a0efc288427580e612847a891ed1ce1097e33e8714801301ac0aa803706c61a9c282892d04b608d4004914b01b3114404080151dc50026035849104b21cec3e687ef07ae1aec3be800904be0f44234837f0abe45dc44480b5016e145416480d90b3a1cda12fd1ed1d99002603584510102002400a8cfb1dcd0146165805084b7141411a84a0846f0c943538a231b7e1554344415582aa00dc1b18237125a3e9211bc073043a44bc0aac03706c608dc0ec83db064a1a9c28287c504b209d40a883f702aa07047d386950bfe01cc234894104be060c417816b0a761c0c8d24237806e0d8c34a83250d4e14143e2827502a2448424b8413082e06c42a7817d02d10556249847b0aaa16d2033c0671c65014627680a8806f00dc07b805081671fbc3e683d7112e40ca028c051006e02cc0aa415388ba478c12986cb05c219cc33440b3816601d4027800f02a6) (ReplayFast.packedGroup 6 0x36205ec059018a002405e8feb1fee050e4a78418817b01640628009017a137c0a58143040d052e062917909860164039861501c20bac23081ee817b01cc30a80e1009e1a847198cc5097a052c103853b098600ac3ac8293070e20640b6844b08a20f140a783f7017a0fba0c3c4df02871d4429e90b0826b1704062412380de3bc2062c61500b2129406281df0a021a7c09a81431f4a3eac7c28f670ca207ec32785cb0966207416084bd0da21b5439f818706a2062c0914143826a077c34f8501011a0b8402784fb097a130c0a181932166429c7528651164617220c9c5010d3e013c25e84c309f6016438986512236237c764414383be140434f808d009e12f42618cb10a76052c062814309f60b840398135058e44cc88b86510fca09b422581ef0cd605e418a80970326095612a88ac826b077c34f850100b20234170804f097a130c1308fb30aea04d40f7426180e6253c13085c90ca206e47fc426180e608741ff41e999963d9a0efc0c500b2077c0f48fa91f4a3eac7c281fb0ade1d847238f6683d303140ef805900e607a41c490b283d307a40fd87130ca2405489c85691c8d07a603983892265077e062805903be09847b741df80e6077c133874c83bf01cc4a787cd0e9a194486d888f22dd03160c480590d2a03140ef82631fd6405432882891d1a00ac20d81e90f350a2632787610f86317c2b5815884c7077c02c9037059a098c133c6512071098e357864e83bf01640ef82631f523eac328856f0b7e1d84443873084c7077c02c80730e9a194489c894f0f9a223439841df80b2077c130c2610ca23f4a130c2cb0e9a193c03787610fe21b3c1eb8f0083bf0164039894f0f9a0b2c3ad917703e60964274810f250221b420b86eb08e60e6439c40618a0215b434f804f029632c425e857b03be48cc23786e10e7e01841b986750c99077e0278cb10d3e140425e857b03bd07a62ed85d309ee12220a7c1ef00a9050e267842a8277114466a4059875e016413040d98d3e225c0f4804f0979016602c86a10c0e015202cc26100b2140430c814f0215016613080590d4204ec87940599f3a439c06c826100b2137c886900500ce0b3c2cb836280b31a8403983b900b2013c30a85fc80b31ae440c84bd09860e1c0a1845107723ae402c8f3681b303648854261a21e19442e4894f1f39036606c825d8042075206cc61f0b82036211bc0f5046d096e308863683d31a7432a409b8be6026a0e7c5ff0b1906d618384b480d3184403441a781ea1e1205ec00501790626306862e82fb01bc2bb417781ea36fa078c2a101e1056e2588262829f013c5784009837a0022085c69f02ed03ee20786010882338a06cc67101b103160da860f0189036606c81a71f3903660d3910f00e6194406c80fb0ca6152434f85010ca2183c1dd870508c6064c1fa8413082e002c0ad84bd029e480a07dc50101f2056c29d855301f618940c940d98ca2069c0be80d90ca60c5c364900481b301cc879810b1fd2428c33b87ed1c320c3406c860f039e062407c84bb02d613440c5846f0381042e039860f01b219dc3f69005221a38641868231046a073c07c84bb02d2288c08580811e6d05f632881a71ff6437c0be86530a921d643648835061a1b1c4b58f2e82fb437c039860f01f203640be84bb039f14ec2a9870501f6117a0bec4c3070e112c1a640d989fa05f42a680d881f7104c20b80fa81b3183c27b80d882fb03e430784f709fa23dc0be80d988de06c434d80d8834f00c430781ed080e159a07ec34d097503ee0d880f90a9a12ec2c388f681b31a1c1bb8682819f0ee43a7408b80124332029c61507720d3c23b80fd04ee00bc34380cf045e127c029808b248902d60c286468167013c00480f506c602d40cc80d919063fb407d8e8b016607a47f740b38012151403a8411016503ee0048c8300ea16243e6892f016503662a2819900ea00247f590a7039e197c854825d216102d607a836300ea002485581b91fe102ce027800f11cd01361dd80f712bd0026004804d00cf03d4033404d8012098412d80b5009a1a9c12c856300de023c7aa400981b20d8c03a825b04c2013400480b301b203dc00483bb009a098412d836300ea257c2c487ef0f9a0f5c3ad81f91dca0e3c44b40d9809a02d412d826106c6002406c8075034e40ac444875b04b216640df8233002a0734191914301f602047aa41a780ea16245168a4c816716241dd838f0165036603a85890f8209dc36b822e81a7069c04640c99e76486c75f40b58672032406980d90169034e05a831b0672032416580b5009a0024069888f02931f2c3f6887b0559034e0a480d306b1032605a831b0672099c05a804d00120324130828884cf098405a804d04ce00221adc7cd10e6122a1acc04f001e225c8af4339816a0c6c1ac8339016a013400482610a8a013c0079241112e0c3442f903286b3002402680b506720d6406981fb009e003c13b9241112e08bc1869027046a46b48d481c286b3034c8114339809a0984808426781a6447a08ac71118de1b7a05ac261016a096c0268319206102d61308009016a01340e4802f22b902d613080b5009a452a05ac26104b600240268339016a0c6421a836309861a9c2828259046a297c7718505046a1a9c192801501023c2c0bc8371022a099a19cc009067200bc18791ed04ee))))) (q (q (q (ReplayFast.packedGroup 6 0xc00b803f01c5010e02180310402010c018800b000a033c03e404380060f6c0218045000601f41ed8129027a151432f9004808b000c1ed8045008701d40214045800601f41ed8129027a151432f8ab0807f00fc1704043825204f201fc2710572211414d82650e1608b2001c07d07b602940018005001600bc021804501de07e4004803f1faa40ec039875a808b01f400b82cd086a130c12482cd0012011432891bd0e9a0bc4259831700e601bc157878b0c920adc73540459d2607947434043800600bc052807d002e010c7678fb5203e07e44a781da808700bc0048017035607e472487cd108e253c650812f1f6d000e052800900fa00ec1dc83db008a000c06e80ef007e1d3c7af806f0b12010c3e087cd02b100fe21a84c503f219442a186230a3a1724313877f0ede469c16482cb0586211c3f985a31956471415982a704fe1dac37d859b09ea21443cf8a21026206b401f404380121d3425088cf0d72162434986510662206443a87c10ede010c8b840ef8076000c00480171dd619442a185c91066253c36381951d09037616682490076000c004801707721884039807500de082c25f875d1ce901160528009008a455432883b907b61d3403a806f01de073a022c07d014a00241dc81470c1e06ec0fc8e490f9a1f2c3b98847129e16243f6807500de37bc32482b1040608ac69a91c50a26137c27783f307ea0fdc20b83a5008a159406e813084571d747a642038eba3bda0ddc0a5002e014c0d5c0091da219443898e7a828f029400b81d70356014c0048e490f9a1d844a7856f1f6d02961d7807d0076051c00180a5000a00bc8868f9d019f079480240a5828e005c1d780a51d72033c0dd820180a63e720ddc61f07fe3cdc14681bb02ad07f60908f3683cb01cc05e41678c8a1c12077c75d1e9502961d780ef028e014c88580a51f39051e1d790f2828701d42c440ef875e005c75c40cf8076000c06740a580e60cec1af86b90d261f0443982b310321dbc021c203080a2f2466a80430c5a051c8f981e480fb01f401d822b040202940b38f8a814b03bc01d807d0456050c86782011fe20b2c1dc86190c02487456490d1081e005c7558073014a1ae454481fd106a0c346498231089608d422383910a76288c7924201807601f400b8eab01de432c0458201159212cc1658ff0828700ec00b807d1d5603bc115823904d6050c7c5802f155e3c94037862084730b34865808b04022b24259422b80fa00ec11580531f1508ae01d807d00e608ac564874c845700ec03e90b7002e3aac077822b129e1f3444682390006076211cc03b00fa1c24867422ba196022c1008ac90efe1d3412c806f23c63c92077c07d01dd076e16581da80fb08ac0298009002e00ec03e82391cfd01f601d894f00fa07e40ed82cb2059076e3e681db04b204d203ec07303ae005c01d838900f9055e34a8157015908e622d8fc884570ebc01d9104842f01bc549407d9d6e0024770402b80c2005c01583db00fa085c01641c980e601bc77a412981ea072205ec2cf09de19dc09484aa802f02f400b41fd80760f6c1ba802c827b1a34016401780fa04f401580170d5904f603e813d00560f6c0e786dd0ab9073e236802c827b01f409e802b20b104f6293861d00560bcc03e802c81df00ec1d7909c815f01cc0378efa81270abc2dc402b817a014c0308092802f00ec1dc8017005603ba049c13d01260ebc0e7802b015e44da0e7c03b21c644b47d18651120103164498f3c8127024c09e802b018a073c30c83a7024e40e20e7c13d018a00ac0578093027a0ebc0e790a521ba050c7c941cf818a049c7b980c5024e151403a81cf126a15b20e7d009129e1f3481d847f20690316561803b22d5024e01d813d00562ae41d781fd0126446c057c6510c2a1f62049c093217e3e1c84c81cf1fd9024e0fe80af012619448a940af815e3e5c7da80c51f6d02be0fe8075015e19448aa90f7059a1b3c7a688ed101e137c0fd856d229d02be05781fd807645247d7911521de40640e7c0750596029209ec22b027a0ee444b82a30e5e151403a8935039d02ae19180aa827b08ac30c813d005600ec1dc82610116427444b823903f9098611582a3027a00ac01d83b90012225c54181fd082a0c3439184090a7609847cd85812001098630c8239a41a02ae13880aa8457098411582392026151403a865f226908e6093854500ea3fd40cc861500560ee400490050fea09c415c8d43058222bc0f98f0d05ba04d4228873310661a04221422b807644a401d902d007600ac866803b001245a41679105045608e2130d11904c240742a28fb308ca4542130c03b228908e613882b903e604d2115c94f1f89081e569867683bf10b42b7419380de06e20c3c06f1e41053e07b81c88077014c01d414b90da0ddc0e041358f821fbc0e1822b0559029e1018405014d036637f8e18818b194418b91bc817b18541f840a5830a0c5c2a4894c80c3005c0ea4059814a0f1201dc25d018a185402c800900763d8c07081d71f0a02f47c8806101b102f60048d4b1a8e019c103807511121c843ad8a8905020d5419482ed047100ee02c8135018a002406c86150d4202f401d82e11fd900ee06c80730012019c10381870c2a038402780090d42331425e853b00761604231830d07de08cc1e782591112429a06cc3b90a02) (ReplayFast.packedGroup 6 0x437403587ff21ae07e412c886d07ca1a940a2c1f108f6001414f413b802e11a403983b701060f6c09d8eab1e4a01ac3ff825921964a2c436928108aa1b1209dc01700e62ca410181ce81f30b8c2f9804f0179037635c80dc818b0edc07c40838a3e020c0628fa68203007c22e834d0a41031604180c5002e04042348145044208ac09d819107fa194440a88931036056c7a2413b88d23b24328895d02763b0a115c3db1c6645e430184df09861bf4709422188d23af4033911b0ca2047c09d911681fb112c26f853b01f9051600b82210106051428b807307123b22110c01708d201cc0808083018a445459484712235038630b87c504e203820b8c61704e22f141e480e184660c8407040dd904a0372080c0c502e20404108c60501c600042d085f7178209c432d82330d0a398c1908570820305c40628017020238ca0b8c083028a05c4065912c82e3051400b808308d201cc1ed861705c22f04351823506ce05c4028891b202105c67648e8d09da14ca0a2cb29018903860b88745035d02f6234807304de0514382408381c2020c06280671fa6194431387ed0c46469c05e415ba316334a041c01701c2020c7e240d988d21ffa062c1cf018a005c06c807502b6379c7cf838d08a2224c77a415b81b2005c0ad8fa300ea083c1c48faa82b72b747b340c5802e0364062821100e21d6441a8469025a0884115911b03da056a115c46900e21ffc3ac8819106a20940f683df0c06445a110cebd1d9208ac2668451112639ba108c0c501b201c400b8759106a0844234812d0ffe185c27c861705c21a84111913284231d6441a812d1d92083e35081f8818b036400b820f0eb220647628211222a0ff466980c4841f0edc03880d9002e1d644128835041e0884234812d0ffe44b489386011b8e44ac060900e8443005c06c8759041e20d40388221066a151433d812d202908860388759104a163c41a84690a8a19043ff84430986142489842118eb220d4412807108d2163c09681ed0ffe44d489b81d9225d083e7608add1d19080e011816c81b3073c03a858901b1065611a830d11c505fe217886882db11a43ac88350c821514261844307a6157a096c4691131020e18c8f6e802f147c09683af21523e247548017047e002c0028073129e1a4c3f787770c2e09c45e08233046a0c3419082ad05560b0415781eb05b20c1c19581111e4605b40414017825a005c1d790c921523e2482183170d923fba0abc28d02ad05ae00d817e826b0fdc0a8412d826a0ebc0968fa1002e05aa0bfc1a707d60ada0b5c07307760a3c75f8bc1046a080c88f813b8312088a09ac3af025a005c88e8fa1224a150c3288073129e1c14451846304e20a942a08232825b147c1d7801701c23f0409a812d1df104d6328812081f303e433f413182f2006c098412d80362b54129896b090205fc3c040e1929e03663f787c1017b185c1388bc1046608d41868661038502ae1d482dd0421010e1ff8042810b3b040cc8ebc802f005c1d79120806300a430b8271045602ac3fa82b904ca08b4107825102e1005e0f68017075e3e2401890b5010a43040d280bd0052185c138822b0fea3fbc13282c10b2e137c08540bd834a3aa405e822a810b0ebc01882710d4e021205ecf8906f2206455a8893027607ba042c72d208500c61d780310b5e4302018c3af1fde09c4353823320860c342a28abb0702431a00bc0170b9a03848ab8fbd049240942a28a610b01005e0708017010a47b40eb8030810b021406c8fad1e8e006c80b823720da01c405e914111c2137c17482d7069103661309024810b224c7a74041864a05aa01fc4c30232045c0b6812d010a0efc020401783ae036400b8031807e1a74018872f04e20ae412d822081b3038430b806f0472409409a913b228213bc16780d911c20c340ca8362826b04d47dc8261824e092209ac45100de253c124838d070e146c3488779024e061471c9159059e0d2c06c8271026a0d0c1598313037e0a2c0434239a04a44fc11c824996520d8a11cc4510d3a01bc0938fb9030a1d6441a872f054a118c4a584431da614ec0558714834b019c1b140e1847201dc2a586a10076098c07088c30046135c1d984bd118215440d2850c81c3098c124861700760384133827104ca00a4119858904c20c343f78e192281099601d86bf0522099413d426781c200ec133802904c2405a133c2710fea0ae416081f30b1204d2132c58509c5098e30d854b007603843978271054a1a144a885850c11098601d869307fe029c76b4249807601cc03a80671ef908e6115889303dd08ae30b80e08407214c5e4420190221aca0edc4ed0b921bd48e081da83f3185c17041e58a8604520edc4c318f6171a0e7c617005906ee03e90aa835b429c7528f1f06ca42b20d5c0e90026017a0cac4ef040e09d432f419387fa1c3a098c4d70262468a091cf2b1fee064c85140ef80e6048a04cc01f013101ae03580ee82b7209441a881907bd01661fe85bf23020f8c721805882b316243f78e19059e13cc186838b040d051e0ad850d0b62059209ec0db017205da098c1a706060d12077c0d707961aea071c4d725910376424871a819f100c32b83e0814b091411740558ad61dfa022c403084d010e90e916e800700fc0048003007618143518054807f010c88680031276010c88680310c3a)) (q (ReplayFast.packedGroup 6 0x640228ac91fe2490418691bf21550116011804501de181400f85430ca2047c04181151e45047e782811580de0452083c277020d01161db8023003243447fc80ef219213b413b924123c60c34796806f020e435c0228eb3230a03d48598a811a7d041e0568605004621b49408479053e107c0d940ef80a60062070c5bf0c4e473c8c0859481b30c840d740b5876e02d2065c0270355000e0de80028157006c0d3406b8622005a00ccf8f003201ac05581bb218102ae0558017214102b630280ac815701ac05590c4816b1d740b7845d02f2025c12a8314815702d4065802b00e60ee4077894f0d7221240708363113a137c06c87cd00560ee444b82e901560b0451481ac81c301cc1928505046a03f40708f2908a20e4475740fd8d3a1cbc09f889681df02d4039823706c6151424183c9089a0e6447684df06920362070d0a70c4242f206ccff509de4362065c0b5002e032c22784e70c0a02b40158615004601cc4a786b90f9a1fbc42480d906c6190444e84c309be1034237927b00162c2c0c0845281b300ac353825903ba03641eb812281b31c7475240cb813202d2062c543087502d606590da815b116426d8a8e815314ec2a28363064a097c353408d863a2a1a035c019002e01ac054808d058a42ea046c06b011a006400b80a981164272046c017011a428204cc60502a502360468099216201ac275858f104220948e78761113a0d8c353825919363faa04cc38100d502362348ff50596290c405401f8c0a007c22e896b04a60f642f0866d0b0e0d04392406b8032433438090da80d30a7443381b0803300642d78068803301a414b80190076432400b909b218e00ec035401980d218144b980690c0a023400c80170e2602b432890dd059a000603984690c0a008c26b800101c621bc2fb844b08aa11641fb88650fd6207c12c91db088614ec269824107250066034860512e602a4302807308d20b8c13786c10e0a001c00c84df089614ec25d834d01323a92034c06900e300ec862406b841642a2034c06900d6069403880d308c61a8430982e50216137c2db40ab85d20af416086330d5645da035c06900d602ac85e806708d2050429a8fec815701ac00b806901ee019c0a080ab08d20eec3508dfb00ce050403883790d2e16dc41a90d509be0b3466286cf0a762f1c22140ab88d2428c29a8fe880d701a40d2801708d2425c85880b51fd501a6055806b00d202ac1dd869f1bf601cc328869721ad02b632890a4815701a434f8613018901ae32890be80d301a4035865121b901ae03480d9015619440358ff8815701a4054c651216501ae16684f3015101a685d80ab08d201cc4ae806b21aa00e403486c080d702ac2f980d900760384077869501fa112c056866504a201aa07ec0a3020e20bc1fb86ee80731a542f9896b04a620c401c40ef88d2257417b8ff281c30bdc7f540d9802e429432880f7002e4264234807312ba427c137870501fa1b02062c2e5017902ae07b80bc810719441ce406b8e4a17442ee847b029500c664280b70cbe10e403d402983c6192200bc083005201ac7c28017006242cc05590ad0ca211a413882b503223a92055d0b30ca211a44ae4031802e020c0148f8500d600c42348603112642b43d88f1e80d7020c01480171f0a01ac0184099a1661944234811f215901ae2348073214e1a448ed806b216604b481f80c51d4a1ffc7f58487215a0624858406b841e429a018c017010600a48558feb09da0dfc7c24029802e02640188083047e00a473b83fd1ec6002c035827104660c3406c8f910d3e02ac7c9865100b102ae03581a500ea0264041801700d600c430b86a105ca1ae40a286031f1901ae04180311f1600c4041823f00523d8c0358e76813300c4041823f1f0e3d8c0148e77013202ac7c986510e9a01d40778131039d02ae01880831f0e08fc7b180291cee083c04cc08300623e2c035c0830062005c56e81cf09da09c459482331f260c342a191c50cf62aec42080ef1f2246040b88c591f1901a62288f2a8063005c041806900d600c411f8029031205640398098806309c414c81ed0c2e04ec0188bbb04660c8405581af042a08f40f54031802e020c01881cf06f220d4234812d01c104ee041801704e201ac11f802904660c3409d81598abe0f6c0c9413ba17a42e47f68ea708060362070cff9209a14d486e4069802e020c0f68069006204ec564807308d2257438290cb0a762a047f88159219e2b54070413b802e020c0348031047e00a428b813a81b313cc3f48e1880d3020c03590b7002e020c03580310e0242fa018c0690c0601a4033806b00d2005c04180d90c2e1a8417281cf00e20de441288351032051423483df00623ab20a2c819104a25d206cc017010601cc018809880d301a45948017010601ac06c90b7039e0de441285ff0d2a11a430b855f102a0fdc2ef8eaa80d301a4162801680d3005c041806b01b20924234854523d201a485e40d98a3e2ca400b81cf00e201ac0418099058a1a5c8654099a1720364753406b8a3e02640358211013201ac302808d0c2e09c411182268133083c035c09900d504ee759846b09da3a2a035c0830276056c7558f25002e11a403980830c2e0f6c03587ff04b2432c0fc886d25020f942d9814482b7005c23480730106185c1ed86bb2302163c2388f2d1d66) (ReplayFast.packedGroup 6 0x1dc42ff83bd0012458c49e802b00723ba47ae80d709420b4401f8235000a055a08ac11506f619440048053024a3f4a08ac37b0ca2045408f8009000204947db411f8ca200240918fc9036e047a091c6510012048c7e0812580e60872091c65100120c641628f72822b200411a865103f600243f382f503860b2c12c87c10b1201bc8f18f0e81c319444008e8680831ac444540238082000401140a9a4820654400407b844a0dfa011c0410c2e048c08a812b0132184c79b806f0be202a4011900701c201ec21c867a8153048c0958125022a04b427585f7015208ea096c123025613ac09281150bee02dc05488ec8257045402080990246049408a86170c2a04ac79941299e6601bc094412b80de185c30a861321fe17dc05481298cbe3ffa08ac1230082185430b85f10252440429284c30ca20452094c0410046048c02086130c2e17c409491110ca2038480341298246010430b85f1025200c480441298ca216f2092c0250081048e09186170c26441c30a90f920020894092910902520dfc7cd412984ee4904353830d21c6415470c80750dfd049630a81230c26185c11290010c16440c88390f9008219442b7838504de17242e584031f36470482a8eb704ee49040e680270182057c52c41238002010208fc65122b5022e12e808a8083185c020811f21de185c30a90f90c16440c1fd855f1f36200412986c31e69047e020811f0246184c30b90f500623ff2091c6130c2e4434275860b22160fec4ad881b1042462c8e7875f19a622748878f37011e416208fc0410c2e185487e40418c2a010489f804104ba42ec0049153023e19442df411f8082097485d860b229607ec3099151228a45ec3588e4720160106305825d0c2a184c020915722d2459486683fb001207ec8b586510c4616fc42c816080831854305811f22ba184c8b0825d218a00248b181fb0082409208fc25d0c26182c08f8123024a006486c90db09d6256c41091cf04ee227417f412582460fec00481fb22e6111481c412384ba434c004916e823f047c3af916c823f1d7c12e81df21b1046e4ae84310f690456011859103ca01bc799410d84a60c52084c54321ad03ae00090bc817302e4075818f02c9041e12e81018002429a07dc3411129018e2df84b3230245ec0f9917700c609641fb871881f319447d540dda22600ac75e40499c2a012404a406d80da0372067c64f0c4616fc3b088592302033a071c305021d03363289028815b11a4431409b80e601bc7804083862a036c2eb822e80d32f640d7404588a218aa020c573025d00ce0fb8fa48053066451d401f8e5e1a74092868b12a211ec2d6868e800300042d780010012009400c80530052000400480250032007c01183b7218602cc8c290a91fde3aa4165814919c900a60008009004a006400f80230cc6430485480010012006401186630c020edc67d8fef218e0b2c53c8109145221243c8889d095e04ac8248a730a76060c020401f804a00a40008009003e09dc7f586a721562b748244029803e000449b801f00020024012904924820c341c0808b0a8a217c69f8ff6803f0004004802500310006012801f09ae03dc01d8023076e00a4000803300310006014801f09ae03dc01d8023076e0004019d185015a038c22a886f0852174c294853709a621ac089815d24810006011801f021a026c01d80290066000402285bf22f601a407c9120808b00ec02281211ea1000600f803b0ca2458c5348651003e020c16680011fa5020e328801f1faa40ec165800080d33ea40f48fa4808b16fc8bd80f90a1e3f344478f7080670a5c00f4029803e00a401189810bee18042d0836f083a135c546833701ee00ec13b80330bb2134c03482bb0b521a2a019c2410a1900a600f803b09ae32a40eb8033029d007e0128029008a007c04186510c9e10b48b240c586420cac09b81ae810745ac00fc0830052011406281df0ca2189c8e7801f238a13b480882051e15031601183b7018a007c066901515ba03ec562918481f73eac0e4846900f5033618c9038818b007c8b781fb019a17c430980c501f609dc11782350202045207dc1fb004603ec0be8107022b3b242338eea820f100c08a40cd803e45bc06280cd04ee08bc11a8ee90203128421e891a819b008c07d817d005a03340b68e86819b100c066855f1e0503ee1ed81d7006604a2062c64f041a3ba2041c029008a020c01591630ca2193c216915c810700a4022801f018a3ba432880830c9d031622d91630992014c8b7894f043a01bc7814083885a3b8a03cc86d0b664a02014c02900f2020c8b586510236112c300802306a60b8c32480f5039a3f12041c029008a45ac32886230c9e469c3b085bb1db901e60148dad0d4601e48ab40299b5a0114351860b0c02008c0628029084232a426184db01061a5416a80690d6a1b8c35281c104b207fc23187c5032e192442083ac805336b403c802303ae00a432880ad020e020c080803300d204a439a86a50c9205f40e082590a8a17b42318a6f1d2500a66d68079005103166d686a300f2047c07d81750c9203d40e69163018a01cc7de411f805203ee32891628053180401181d7020e00cc094802880f3008c45d84d909b611bc03c85030d6e03ec0d0411581ba157c7ea4069804601a2066c4030ffe0334231835a8107115420e85c4808b))) (q (q (ReplayFast.packedGroup 6 0x414c026c18312e1010e013800521fa0ef40188005002a014c02180190c0e0534197824d0a0a055c0268f2f06ca4392026c01f000a0054026910306ca3cd2026c005200a049c82c404380a60ee4021804f002a00147ce83ff00e60d9434981ef014e1d3a021c0310772001444b800321cd00c6328800500f6443a00fc0270ca2001401d801f00f6440200fc03b004e001400f90fc804f018403d8651000a009c018900918da43aa018c027000a00c4047814d06c62b7404c8ffc8063009c00280311ffa3cc4276806f0b6e10e447640318c0a0edc002889700623fec0219006806300140188c6d21d1009e3288005221e001401390010b5e3ff2013c015000a009c87783bb0d42019c6fd905121e201d42e584030ffe209423180e701a643d2013c0050b5e441200fc01f00d500160008081004e002400a80050992470458f804d002a0ff491140818ca2009c0048015099203340138015099200140048053129e03e2013c25d007e0014328801904ee02048248075000242a401390a681031a9c8594079a1da014c7cb4061804e0b9c00a4027804e0052026c6512235009e1fe817f0a8d005600a80270ca20204002804d00564492026c081000a19440138061009a006400a80890116446c80a8051225a06dc899818900f1022e0138061009a00543288081000a3eaa044c0010103005403d8651221d009e01380150ca20014764402780f60054013407b97ce01aa03cd13909e618a2026c06b002a490413b8c25009a478c3288ec921663d14875805d00de0874899405da5020db41f6821b00b901b61b6808080bb043c3718080809b014c03580150ca200148808ebb201231b40269108804f194475d401f803e0824082401f86ba090c18f889e802b097402e801f001202240048019009a000413b86a700a620040628253002a02cc04390ac802b04dc00a80270151007e035805d00f200ac03d8363002a01b404583bb01ee461405b8ffd21da437c7cb84690a6a43d4309810b003e137c12c8285113502de1b1802b0776005407b9185016e0062062cb0b026502de87e807506c2442a045c08b00d64282045c06b00f601b41b1802b011643e488190ef00ea0d82045c06b00f601b400a802b0116009c4008b0b048e094c226813721e60664054d185036a3194212852f1bda2302045c06b00f601b401581cb011643f2036c06b076e181444b910d0c0a25cc03591050c0a0264035801512e602a403d836300da3cda054c06b00f60edc302889701320d8c01590ff21f21514094409f81fa08c203dc06b005643f403386a700d609dc03d8f951f3631b47b2407b80d6019c882806b00ce1414192802b01160edc07e807a81170b14879407980f20c4475c4079802e3ae202ec07900ba3ae402e80090113001475240798bd2005a02ec09f0f4e027c03c860b0bfe12e434a80a90112108c02e808b016d017602e832c816f00541a381170436038a054c0150016003c5858dfb0dce00e4119826903fe086c09b8a2e813f182c27040798c1617fc34a880104ee49043a58b0b04a61a1c448928100f20c8c373817b035e054471d84570cca086c21185d5001e162c24c810f102e044a045c4dd0b06027a044c01509d20b543cd8219043614c429c4087800a002412e801904ee1a9c56c9048808300047f64005800a010412e80090032014c40082531e4601bc0dc8fee80830104002800104ba002400c82770d4e412403a80870112063443683f708c6493a044c25d03723fca043c25d00120064045804d0c3e0974004801904ee1a9c824807503ae188434b86bb02aa42f2020c00501120104004825d094a008c00c827724821a9c18690490a8a217c00090bd09c242e2020c089000a1294004825d003202cc13b92410d4e0c3482480410a8a021c07540898112001204fc7230cc902260cc800904ba006440082772482094412986a7061a0c8c82480750a8a217c0438f2b0d86114486a81350719021e13b86a710021294011869d0e5e22440ec868b0cb2118c23c840923ce156c26f85db0d1d010e05b84eb1545001606380430009020603c87392501010e328825d0086006406b880104ee4904361806f08a2094486b838d25020fdc1b6815080871944054880104a63d740548043100208d404f808105660ac432886c300de11442c48691071a1f04514877907ee0fe40e182c90112021c0f981f50352039427487891cba0e52054c08101521b0c037845105a248fc2c48691071a20d43e0877907ee0fe40628235037e0b6c49940c580de19440e1808903e606a42748e5d1f9e11a41bf81d1088502a632880a904a63d72054c081055e194405483611eba48fc40c91e303c2096449981f30e5240d2054c65105ce01cc03a8231045e03847818f83063a09a406240818ca20974040807300ea01bc22480d701523f3c7c18f030bfe1a543e282530cd2286433340d7803213c4796408184ba2c7400c80df24810016063800504ba194486480811db21324066c589129e01bc7e084f11ea502063288081210201d4066408184ba194486480811f8201cc066c1b90199020607a8015100208d412980811ea5031e328800122a5010e17384ca800b014c1dc825d00fa1944000803f000600ec08a802307b6454c32881991fa60014021403f84ba03ba002c073018e0abc34887790d76) (ReplayFast.packedGroup 6 0x9740148199020200ac01484a50002013404240478002444a01ec063003900a6014803d004e007201ec1ed01262952014c09312fd00961bc80148043019c0668588803b097400e8021004a01d44154025804201d4014402180d60074010805f1ff900860cc806b00be299200ec00703aa01ac000809314c5006e871819921bd005e0008025002301ac00e400f811600c2006c00f001a006c05a400f81760036047800d0156003c2c1810c801f00340558011001e05e407a825301b6478c05f84dd007a0592008c00f001a006c0bc801101561e0c07a801680230034055800f02f203d40098011002f034c26e40118ba215ec47b400d801e03d400b800d0026350c0088137046e02340308046802f094c06d831523c620042eb400f803605e407a8e15001e135426880170172025c010819b0769008600d817901ea385400784d509a2005c05c8097012a05dc0b282bb0452034200bc253010600640108017001e134426a84d70986006c70a803b02f203d406d83150022033c02480d50096112c19581b10aa61f4c5118165028e0cf40c184c1057e17dc2f9830523c6192c12c80b100aa00d402b81fb23b644f403f8fb0816300c403980b10ef61df48c5882f078e01fc8764083804205e400d824b0092040a030c24501b100861298082802f0eec07a801700c2008412b839b0901033e06d849d0629003e0a680cf001d034e2ed85d30ab223da023c179003603d451181770b5615642ed857b0afa02ac04b80471099033e15b80ab06060eec3ae816b24320cf409e401181ea036c0238010801f05ac07a8179056e0e5c19e800e8007000c1bd40cd8006046a065c003042d031e00180ce818b000c09040ad800602b2061c0030a1d02f600180bc8153000c10040a58006076a02cc00300b1028e0018166813f000c37b409d8006078a04cc0030dd90226001851c8103000c4ae407f8006028a03bc0030d8d01a600180f280cb000c31c4063800646fa02fc0030a7d016e00187b480af000c25b40378006189a01ac0030bdd0076001801d0e2600c200ec00309e207f200ac0030c9d004e006921a8023004c0068010801f05a45508162801b17d400e8035026e003c00a800d002600dc03283bb076e02ac297857b09b900de00a80630069003e2788015006a0eec00783b7026e02ac0bc88f70ba2174c26e4015806a0e841cc8037002a0eec04485f9005a03fc5288327248200c4802819d0db500d61e483bb0112005402f803714a203fc2fc802d002601dc01a8069049e30941e0823106d200641a0833d122a025447288fb015215e402d8057120a236429182ef010101a600681ff018e23c44b6808900620614802405f811a0f240ff8068806f120c01b83c9026e113201bc483006e1134006801301da0a5402f4037802a0eec0449005006e00c42fd83b90bf2004c1cc807f013200b40c2809d09be142c062872f0d9a0b042cb409d87760ee41a4822511dd026601b823680ff17ec0ce818b03460c9403f4037802a0eec04483b9006e0e6404c809f200a0274285822511fa04dc065835711ae086c08e8ddd11de0cac0cf40378186029401b40c7984a08cc1b581ae80c70c04195405580061dfa00ac0030026005403180c5077600342fd83b90bf2031c36882830f7211f409c837d03e60152063c01505fa018c04e82f9003217e419580b70059031600683b707720c2418586e50dc6109204ec3bb0bf60ee42fc809d013e1b4414185070426079a04ec3090616032a031c3bb01120ee428582df00c6031c03183bb01120b7c04e821f0ad6029a04ec00307760ee428585f9013a40347f782cd0012212c17890290c4e0c3418b82af239e0aa4016409d89d6033447e80090e91018e00185f900c63fdc004809d15b203a4069802c80c7000c1dd808905be0ee4285801500c6007c89190c705961bdc00488fd22be031410d81370195018e00183bb0772456489590cf05962a4c03180731f8d034e12980da819b13ac47e82cd0ebe4052063c00307760ee416988fd09e613bc287911c818b000c1dd809d018a09f47e340c580060ee4276827d1f7d02761dd83b9204e3dc481d8701205d00568f180130186005404e808d03fd030e0098273049e03ec118409d84a617e401680750462123c1a0833d013a02542258019077603fc2fc802d0776003c1db8111023203c426180a9070e2ae205bc0030c7d02a647d88f5037e23e2053c0030f55027e17e82fb0195026618183010195024e0018ad88117000c38940898bea17e4061806a81030ccc40340218042181c143407d80060f0a03dc0030b7d01e6001862280cf000c2e4406182e6005a026c0030c75010e0018278806309747b780171f3a3e9c013c0030a31007e0018c84802b09740048018800b1d34001c07b00060014802400380c2014c0218031003e00140018f9b21de01cc273910721c60d2c049807c8007005403080530062001400180270132139c5638f2f21d23e5435c84ef0cbe212444e853b0872413c026894a804f010c00290de800701840218031000a000c27390f280070184029800300320eac197892300ce010c013800500f243d4627905080cf00c403083b90a0a0c94126809f000603ba030c0430062007c01380051ffe43e487683b70c0a026444b8f3321fe0894870806f059e197c47082070a76)) (q (ReplayFast.packedGroup 5 0x4044019800d1cdd00ce008880124820cfc13b800900b900a60018025000e0044004802901163e8a014c029003e3d9a014c70100a24052012c0530056022c73c401b8092006c01f8006803b031478f401b87fa0044032807c800f0044000800704ba012c00380b700ce097400681432085001e00380c51e76006c0018011004e408200dc01b006a476c2a180771ea1006e008801d0012006a00ec01104ba007404390c8803b09740228f22803703147a94007812641b400680c51e8d001600e8ebc8007006c00b8005000e11a4001825d203a01a4012804b1e19006e0088001223200140038047000a001c234808100d23d0401c912e800f00c41dd801d0066000c0248e90800b00ec8128003802200dc3f6807b22f6001400180330076001c04f917704b206241198aa9223d001e0088079234e0014001803300760b2c00381c303f6006a003c011000e00cc11a81bf05b60152003c01100f2469c0028003006600ec0e281fb000e0b2c00dc189223d001e03c91a70066071c11a80110e3e01ea002c00500061a7c019825d0776005402385cb06c6001c01e801b001a3bd48f58e6e800f004412e80150b960d8c001869f008e0014019804900020eec7cf91eb1d7900160138010800700140018011018600a2002c00300764582001c00500de01cc01980030092001c2ba809a800f0044920830d00c63d0c0098ec680070014019806f00e60eec279801105a6000c03d80c30152029c04491810e4e096400380c10c16388a014c00500de01cc019801100760eec8918fa105a6022401440338022013412e801924820c340318033008101360198107002100ce1dd825d009a006413b9241006600740278067163e015c75687071cd9015e008825d009a006413b92410066013c1fe803d00fa17dc22880c71e4d013e12e84f10031013612e8070809700341b14049809a004612e80108067182c25c818900da4a02003c0070065011e00380bc807b001c02c4029800e032200ec00712bd006e00380988027001c009400b861e001e00383ab0021001e0058007003a0b2c8bb82590e8e00f4003400ba2f601ea003c029094a001c0cc825d214e012400d800b2226013401580848017019c00e802909da0664003825d214e1294024801b0012252488d40078052007405280470016001c048804900024382023c049008e00a40cc90e50002445a024c0290332011c005800700d6074c88b804f013a2212023c04b008e001c0ea806b0091012e0238029094a07b400d40498052013c003809d15a1011e00e8029008e13b4252825d01660664024852d2235012600e8029014a011e0148199008e) (q (ReplayFast.packedGroup 4 0x19c423925b2015001600980170002007c00b801100020024009911b0a8602b402480051f3d0006008800104ba005400990410006004412e8013216e429c00c800d0036001c0178619030e021c0518543217d006e00180130022097485390b7003224dc92090bf061a19747f640158026004412e8001002a410400680030022097400990b7217a429c04390bf0a86061c32f8fec802b004c0088001002a006c00e905e803f012406e401d80060044000800d00263ce4004911b222a01bc2a1865f2015006e00880c3002b0044000801320ea0044000800d002603147a540138036004400e8013001200540338021129e007c0038053005639ac0228e86803f007c0658f0c8043000c008801d002a0084057805e8043000c0089241061a018c02f806f1e11005600a825d001a172c1b140138006004412e80191002490419f8053000e09dc04380211d56004c792845100b60174865402180220974043801924820c34029800700423acc2a18d3f1d15008612e801900a6001c00980230042114403780a10212010a010c0211e4d008e12e80192482200419f827700b9007612e802300323a94009801c8047000c014880124820cfc13b80110012005421680231d820174893402380060044012800700520054216802304ba0314049801f005a) (ReplayFast.packedGroup 2 0x24c0018011002e004c0009115004e4062000c00f002a00140038619002200040048013002e00bc8a98543014601bc0058f48800b00140098017203900160028011002e0004004801309da454c235854310fe00c2002c0170002004c0088009223600141dc80070a86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31964 : (runProg 6 (evenMask 217) (s31964,get4 s31964 0) p31964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h58 h69 h74 h75 h85 h89 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s31964 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R Z7325 u75 75),(R u1 Z13 1)⟩,⟨Z999,Z5012,Z999,Z999⟩,⟨Z1826,Z5603,Z1826,Z1826⟩,⟨(R u113 Z2551 113),Z6446,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,Z3830,Z7460,Z267⟩,⟨(R u32 Z1206 32),Z5184,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),Z5742,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2833 119),Z6742,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 Z491 74),Z4536,Z7604,(R u74 Z491 74)⟩,⟨(R u96 Z1450 96),Z5343,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z5980,Z2229,Z2229⟩,⟨Z3132,Z6899,Z3132,Z3132⟩⟩,⟨⟨Z721,Z4911,Z721,Z721⟩,⟨(R u32 Z1630 32),Z5445,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2378 112),(R Z6260 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,(R (R Z7079 u58 58) u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3647,(R Z7363 u75 75),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1038,Z5055,Z1038,Z1038⟩,⟨Z1860,Z5638,Z1860,Z1860⟩,⟨Z2645,Z6535,Z2645,Z2645⟩⟩,⟨⟨Z302,Z3870,(R (R Z7498 u58 58) u122 122),Z302⟩,⟨(R u96 Z1244 96),Z5217,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z5778,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2936 113),(R (R Z6790 u58 58) u122 122),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z522,Z4734,(R (R (R Z7702 u58 58) u89 89) u122 122),Z522⟩,⟨(R u85 Z1506 85),Z5363,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2259 48),(R Z6038 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3184 u54 54) u58 58),Z6949,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z774,Z4934,Z774,Z774⟩,⟨(R u96 Z1648 96),Z5472,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),Z6314,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3443,(R Z7119 u89 89),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3699,Z7401,(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1121 u54 54),Z5072,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5665,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2673,(R (R Z6590 u58 58) u122 122),Z2673,Z2673⟩⟩,⟨⟨Z335,Z3977,Z7532,Z335⟩,⟨Z1360,Z5264,Z1360,Z1360⟩,⟨Z2135,Z5849,Z2135,Z2135⟩,⟨Z3034,(R Z6832 u89 89),Z3034,Z3034⟩⟩,⟨⟨Z621,Z4763,Z7739,Z621⟩,⟨(R u96 Z1548 96),Z5385,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u37 Z2310 37),(R Z6106 u75 75),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z6989 u58 58) u89 89) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z905 u50 50),Z4956,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5504,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z6359 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3495,Z7144,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z189,Z3764,(R Z7435 u89 89),Z189⟩,⟨(R (R Z1172 u21 21) u55 55),Z5138,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z1972 u101 101),Z5701,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u118 Z2779 118),(R (R Z6701 u58 58) u122 122),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z375,Z4148,(R Z7579 u89 89),Z375⟩,⟨(R Z1411 u75 75),Z5310,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2193,Z5879,Z2193,Z2193⟩,⟨Z3086,Z6868,Z3086,Z3086⟩⟩,⟨⟨Z663,Z4848,(R (R Z7794 u58 58) u122 122),Z663⟩,⟨(R u32 Z1580 32),Z5415,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2346 u101 101),Z6148,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3328,(R Z7053 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4981,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5550,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6398,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3536,(R Z7301 u75 75),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R Z7331 u75 75),(R u65 Z23 65)⟩,⟨Z1017,Z5016,Z1017,Z1017⟩,⟨Z1843,Z5610,Z1843,Z1843⟩,⟨(R u113 Z2558 113),(R Z6499 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z272 u2 2),Z3854,Z7473,(R Z272 u2 2)⟩,⟨(R u32 Z1215 32),Z5189,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),Z5746,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6764 u75 75),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u74 Z499 74),Z4600,Z7617,(R u74 Z499 74)⟩,⟨(R u96 Z1457 96),Z5347,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2238 u75 75),Z5994,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3138,(R Z6925 u75 75),Z3138,Z3138⟩⟩,⟨⟨Z737,Z4918,Z737,Z737⟩,⟨(R u32 Z1635 32),Z5454,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2388 112),(R Z6272 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,Z7086,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R Z7369 u75 75),(R u65 Z117 65)⟩,⟨(R u85 Z1070 85),Z5059,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1869,Z5648,Z1869,Z1869⟩,⟨(R (R Z2649 u50 50) u51 51),Z6545,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z314,Z3875,(R Z7513 u89 89),Z314⟩,⟨(R (R Z1278 u9 9) u57 57),Z5242,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5785,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3006,Z6797,Z3006,Z3006⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4740,(R (R (R Z7715 u58 58) u89 89) u122 122),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5371,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),Z6050,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,(R (R Z6956 u58 58) u122 122),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4942,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z5476,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),Z6328,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3449,(R Z7126 u89 89),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z173,Z3706,(R (R Z7408 u58 58) u122 122),Z173⟩,⟨(R u85 Z1126 85),Z5086,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z5669,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2677,Z6632,Z2677,Z2677⟩⟩,⟨⟨Z345,Z4013,Z7538,Z345⟩,⟨Z1371,Z5272,Z1371,Z1371⟩,⟨(R Z2158 u10 10),Z5861,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3044,(R Z6838 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z633,Z4773,Z7753,Z633⟩,⟨(R u96 Z1558 96),Z5394,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u37 Z2315 37),Z6114,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6998 u58 58) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z920,Z4960,Z920,Z920⟩,⟨Z1749,Z5508,Z1749,Z1749⟩,⟨(R u48 Z2467 48),Z6363,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3501,Z7157,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z193,Z3771,(R Z7442 u89 89),Z193⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5143,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u37 Z1990 37),Z5707,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z6708 u58 58) u122 122),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z380,Z4216,(R Z7586 u89 89),Z380⟩,⟨(R u32 Z1419 32),Z5318,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2202,Z5951,Z2202,Z2202⟩,⟨(R Z3100 u122 122),(R (R Z6882 u58 58) u122 122),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R Z669 u69 69),Z4888,(R (R Z7830 u58 58) u122 122),(R Z669 u69 69)⟩,⟨(R u96 Z1600 96),Z5421,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),Z6163,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R Z7058 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z979,Z4985,Z979,Z979⟩,⟨Z1798,Z5567,Z1798,Z1798⟩,⟨(R u112 Z2484 112),Z6409,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3555,(R Z7307 u75 75),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3632,(R (R Z7347 u75 75) u89 89),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1022,Z5030,Z1022,Z1022⟩,⟨Z1848,Z5618,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R Z6510 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z3859,(R (R Z7486 u58 58) u122 122),Z289⟩,⟨(R u32 Z1221 32),Z5196,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z5750,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2865 u55 55),(R (R (R Z6776 u58 58) u75 75) u122 122),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u74 Z506 74),Z4672,Z7632,(R u74 Z506 74)⟩,⟨Z1476,Z5353,Z1476,Z1476⟩,⟨Z2242,Z6006,Z2242,Z2242⟩,⟨(R Z3155 u117 117),Z6932,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z741,Z4924,Z741,Z741⟩,⟨(R u32 Z1639 32),Z5459,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2402 48),(R Z6286 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3428,Z7093,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R (R (R Z7385 u58 58) u75 75) u122 122),(R u65 Z130 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5063,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1875 37),Z5653,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2664,Z6561,Z2664,Z2664⟩⟩,⟨⟨(R Z321 u3 3),Z3879,(R Z7520 u89 89),(R Z321 u3 3)⟩,⟨Z1309,Z5253,Z1309,Z1309⟩,⟨Z2110,Z5815,Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),Z6804,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4746,(R Z7721 u89 89),(R Z588 u10 10)⟩,⟨(R u32 Z1530 32),Z5375,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),Z6074,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u119 Z3251 119),Z6961,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4946,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z5488,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),(R (R Z6340 u58 58) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3456,Z7131,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z177,Z3724,Z7413,Z177⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5104,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u37 Z1931 37),Z5683,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R Z6644 u58 58) u122 122),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨(R Z350 u69 69),Z4084,Z7551,(R Z350 u69 69)⟩,⟨Z1378,Z5287,Z1378,Z1378⟩,⟨(R u74 Z2166 74),Z5865,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3049,Z6847,Z3049,Z3049⟩⟩,⟨⟨(R Z640 u9 9),Z4787,(R (R Z7766 u58 58) u122 122),(R Z640 u9 9)⟩,⟨Z1572,Z5402,Z1572,Z1572⟩,⟨Z2333,Z6120,Z2333,Z2333⟩,⟨Z3319,(R (R Z7006 u58 58) u122 122),Z3319,Z3319⟩⟩,⟨⟨(R Z932 u81 81),Z4968,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1759,Z5514,Z1759,Z1759⟩,⟨(R u112 Z2472 112),Z6378,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,(R (R Z7170 u58 58) u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3794,Z7447,(R u1 Z205 1)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5147,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2010,Z5715,Z2010,Z2010⟩,⟨(R u119 Z2819 119),(R (R Z6728 u58 58) u122 122),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z404,Z4236,Z7591,Z404⟩,⟨(R u32 Z1426 32),Z5322,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2207,Z5960,Z2207,Z2207⟩,⟨Z3105,Z6887,Z3105,Z3105⟩⟩,⟨⟨Z680,Z4903,Z7842,Z680⟩,⟨(R u96 Z1604 96),Z5430,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R Z6238 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,(R Z7066 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R Z988 u81 81),Z4994,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1814,Z5587,Z1814,Z1814⟩,⟨(R u113 Z2506 113),Z6422,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3561,(R Z7313 u75 75),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3641,(R Z7355 u75 75),(R u65 Z65 65)⟩,⟨Z1031,Z5047,Z1031,Z1031⟩,⟨Z1853,Z5625,Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R Z6528 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3863,Z7491,(R Z296 u69 69)⟩,⟨(R u96 Z1236 96),Z5202,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z5764,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z6782 u89 89),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R u74 Z510 74),Z4720,(R (R (R Z7694 u58 58) u89 89) u122 122),(R u74 Z510 74)⟩,⟨(R Z1488 u21 21),Z5357,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2249 48),Z6022,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3179 u54 54) u58 58),Z6940,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z749,Z4928,Z749,Z749⟩,⟨(R u96 Z1644 96),Z5466,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),Z6300,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,Z7098,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3675,(R (R (R Z7396 u58 58) u75 75) u122 122),Z159⟩,⟨(R Z1116 u21 21),Z5068,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1885 37),Z5658,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2668,Z6575,Z2668,Z2668⟩⟩,⟨⟨Z331,Z3883,Z7525,Z331⟩,⟨(R (R Z1333 u10 10) u58 58),Z5259,(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,⟨Z2130,Z5836,Z2130,Z2130⟩,⟨Z3029,(R (R Z6815 u58 58) u122 122),Z3029,Z3029⟩⟩,⟨⟨Z611,Z4750,(R Z7732 u89 89),Z611⟩,⟨(R u32 Z1534 32),Z5381,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),(R (R Z6091 u58 58) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,(R Z6982 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4952,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2456 48),Z6350,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3465,Z7138,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z185,Z3760,(R (R Z7420 u58 58) u122 122),Z185⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨(R u118 Z1967 118),Z5694,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2775 118),(R (R Z6664 u58 58) u122 122),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z357,Z4104,(R (R Z7564 u58 58) u122 122),Z357⟩,⟨(R (R Z1407 u75 75) u89 89),Z5304,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u74 Z2177 74),Z5869,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3074 u58 58),Z6855,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z648,Z4821,Z7780,Z648⟩,⟨(R u32 Z1576 32),Z5410,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2342 u101 101),Z6134,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3323,(R (R Z7024 u58 58) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z941,Z4972,Z941,Z941⟩,⟨Z1763,Z5537,Z1763,Z1763⟩,⟨(R u112 Z2476 112),(R (R Z6391 u58 58) u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3530,(R Z7294 u75 75),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z249,Z3826,Z7454,Z249⟩,⟨Z1191,Z5173,Z1191,Z1191⟩,⟨(R u119 Z2023 119),Z5724,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2823 119),(R Z6737 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u65 Z450 65),Z4352,Z7598,(R u65 Z450 65)⟩,⟨(R u96 Z1440 96),Z5332,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,Z5974,Z2218,Z2218⟩,⟨Z3121,Z6892,Z3121,Z3121⟩⟩,⟨⟨(R u74 Z702 74),Z4907,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1608 96),Z5436,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),(R (R Z6250 u75 75) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,(R Z7071 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z992,Z5001,Z992,Z992⟩,⟨Z1819,Z5599,Z1819,Z1819⟩,⟨(R u113 Z2513 113),(R (R Z6437 u58 58) u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,(R Z7319 u75 75),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3614,(R Z7326 u75 75),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1005,Z5013,Z1005,Z1005⟩,⟨Z1828,Z5607,Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z6448,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z268 u2 2),Z3831,Z7468,(R Z268 u2 2)⟩,⟨(R u32 Z1209 32),Z5185,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),Z5743,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R (R Z6745 u58 58) u122 122),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u74 Z492 74),Z4568,Z7612,(R u74 Z492 74)⟩,⟨(R u96 Z1451 96),Z5344,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,(R Z5986 u89 89),Z2232,Z2232⟩,⟨Z3134,Z6900,Z3134,Z3134⟩⟩,⟨⟨Z724,Z4912,Z724,Z724⟩,⟨(R u32 Z1632 32),Z5447,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2385 112),(R Z6266 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,Z7081,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3649,(R Z7364 u75 75),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1039,Z5056,Z1039,Z1039⟩,⟨Z1864,Z5642,Z1864,Z1864⟩,⟨Z2646,Z6536,Z2646,Z2646⟩⟩,⟨⟨Z308,Z3871,Z7499,Z308⟩,⟨(R u96 Z1245 96),Z5224,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),Z5781,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2942 u89 89) u122 122),Z6792,(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨Z531,Z4735,(R Z7703 u89 89),Z531⟩,⟨(R u85 Z1507 85),Z5368,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2260 48),Z6042,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u118 Z3192 118),Z6950,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z775 u75 75),Z4935,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1649 96),Z5473,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),Z6316,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3445,(R Z7121 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3701,Z7402,(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1122 85),Z5077,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5666,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2674,(R (R Z6592 u58 58) u122 122),Z2674,Z2674⟩⟩,⟨⟨Z336,Z3981,Z7533,Z336⟩,⟨Z1362,Z5265,Z1362,Z1362⟩,⟨Z2136,Z5851,Z2136,Z2136⟩,⟨Z3035,(R Z6833 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z622,Z4768,Z7748,Z622⟩,⟨(R u96 Z1549 96),Z5389,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u37 Z2312 37),(R Z6108 u75 75),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6990 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4957,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5505,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2464 48),(R Z6360 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3496,Z7152,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z190,Z3765,(R Z7437 u89 89),Z190⟩,⟨(R Z1173 u55 55),Z5139,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1977,Z5702,Z1977,Z1977⟩,⟨(R u118 Z2780 118),(R (R Z6704 u58 58) u122 122),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z377,Z4153,(R Z7581 u89 89),Z377⟩,⟨(R (R Z1412 u75 75) u89 89),Z5311,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2198,Z5930,Z2198,Z2198⟩,⟨Z3087,(R (R Z6871 u58 58) u122 122),Z3087,Z3087⟩⟩,⟨⟨(R Z665 u69 69),Z4854,(R (R Z7795 u58 58) u122 122),(R Z665 u69 69)⟩,⟨(R u32 Z1581 32),Z5416,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2347 u101 101),(R (R Z6158 u58 58) u122 122),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3331,(R Z7054 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z967,Z4982,Z967,Z967⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5552,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6400,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3540,(R (R (R Z7304 u58 58) u75 75) u122 122),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R (R Z7343 u75 75) u89 89),(R u65 Z25 65)⟩,⟨Z1018,Z5020,Z1018,Z1018⟩,⟨Z1844,Z5611,Z1844,Z1844⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6500 u89 89),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z285,Z3855,(R (R Z7476 u58 58) u122 122),Z285⟩,⟨(R u32 Z1216 32),Z5190,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),Z5747,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6765 u75 75),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u74 Z503 74),Z4617,(R (R Z7620 u58 58) u122 122),(R u74 Z503 74)⟩,⟨(R u96 Z1458 96),Z5350,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2239 u75 75),Z5996,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3144,(R Z6926 u75 75),Z3144,Z3144⟩⟩,⟨⟨Z738,Z4920,Z738,Z738⟩,⟨(R u32 Z1636 32),Z5455,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z6282 u58 58) u75 75) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,Z7088,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3658,(R Z7377 u75 75),(R u65 Z118 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5060,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1870,Z5649,Z1870,Z1870⟩,⟨(R (R Z2650 u50 50) u51 51),Z6546,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z315,Z3876,(R Z7515 u89 89),Z315⟩,⟨(R (R Z1279 u9 9) u57 57),Z5247,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5787,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z6799,Z3009,Z3009⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4741,(R Z7716 u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5372,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),(R Z6058 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3235 u55 55),Z6957,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4943,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z5480,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),(R (R Z6337 u58 58) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,(R Z7127 u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z174,Z3708,Z7409,Z174⟩,⟨(R u85 Z1127 85),Z5091,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨Z2678,(R (R Z6641 u58 58) u122 122),Z2678,Z2678⟩⟩,⟨⟨(R Z347 u69 69),Z4025,Z7546,(R Z347 u69 69)⟩,⟨Z1374,Z5277,Z1374,Z1374⟩,⟨(R (R Z2159 u10 10) u58 58),Z5862,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨Z3046,Z6842,Z3046,Z3046⟩⟩,⟨⟨Z634,Z4775,(R (R Z7756 u58 58) u122 122),Z634⟩,⟨(R u96 Z1559 96),Z5396,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,Z6115,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6999,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z927,Z4965,Z927,Z927⟩,⟨Z1750,Z5511,Z1750,Z1750⟩,⟨(R u48 Z2468 48),Z6364,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3503,(R (R Z7160 u58 58) u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3773,(R Z7443 u89 89),(R u1 Z195 1)⟩,⟨(R u119 Z1181 119),Z5144,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u37 Z1992 37),Z5711,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6713,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z383,Z4220,(R Z7587 u89 89),Z383⟩,⟨(R u32 Z1420 32),Z5319,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,Z5957,Z2203,Z2203⟩,⟨(R Z3101 u122 122),Z6883,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z670 u69 69),Z4893,(R (R Z7831 u58 58) u122 122),(R Z670 u69 69)⟩,⟨(R u96 Z1601 96),Z5422,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),Z6164,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R Z7059 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R Z984 u81 81),Z4990,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1800,Z5571,Z1800,Z1800⟩,⟨(R u112 Z2485 112),Z6410,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3557,(R (R Z7309 u75 75) u89 89),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3633,(R (R (R (R Z7350 u58 58) u75 75) u89 89) u122 122),(R u65 Z62 65)⟩,⟨Z1023,Z5035,Z1023,Z1023⟩,⟨Z1850,Z5619,Z1850,Z1850⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6512 u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z293,Z3860,(R (R Z7487 u58 58) u122 122),Z293⟩,⟨(R u96 Z1229 96),Z5197,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),Z5751,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2866 u54 54),(R Z6778 u75 75),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u74 Z507 74),Z4692,(R Z7688 u89 89),(R u74 Z507 74)⟩,⟨Z1478,Z5354,Z1478,Z1478⟩,⟨(R u48 Z2243 48),Z6008,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u117 117),Z6933,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z746,Z4925,Z746,Z746⟩,⟨(R u32 Z1640 32),Z5463,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2403 48),(R Z6288 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3430,Z7094,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3668,(R Z7386 u75 75),(R Z139 u75 75)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5064,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1879 37),Z5654,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2665,Z6564,Z2665,Z2665⟩⟩,⟨⟨(R Z322 u3 3),Z3880,(R Z7521 u89 89),(R Z322 u3 3)⟩,⟨Z1312,Z5255,Z1312,Z1312⟩,⟨Z2115,Z5816,Z2115,Z2115⟩,⟨(R (R Z3025 u51 51) u57 57),Z6805,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z4747,(R Z7722 u89 89),Z590⟩,⟨(R u32 Z1531 32),Z5376,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),Z6076,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u119 Z3252 119),Z6962,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4947,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z5489,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),Z6342,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3458,(R (R Z7134 u58 58) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z180,Z3756,Z7414,Z180⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5108,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R Z1950 u54 54),Z5684,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2771 118),Z6646,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z352 u69 69),Z4088,(R (R Z7554 u58 58) u122 122),(R Z352 u69 69)⟩,⟨Z1380,Z5293,Z1380,Z1380⟩,⟨Z2167,Z5866,Z2167,Z2167⟩,⟨Z3050,Z6849,Z3050,Z3050⟩⟩,⟨⟨(R Z643 u9 9),Z4789,(R (R Z7767 u58 58) u122 122),(R Z643 u9 9)⟩,⟨(R u32 Z1573 32),Z5403,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,(R Z6126 u89 89),Z2334,Z2334⟩,⟨Z3320,Z7008,Z3320,Z3320⟩⟩,⟨⟨(R Z933 u81 81),Z4969,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1760,Z5520,Z1760,Z1760⟩,⟨(R u112 Z2473 112),Z6380,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3514,(R (R Z7171 u58 58) u122 122),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3799,(R (R Z7450 u58 58) u122 122),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1188 85),Z5152,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u119 Z2020 119),Z5716,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2820 119),Z6729,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z405,Z4252,(R (R Z7594 u58 58) u122 122),Z405⟩,⟨(R u32 Z1430 32),Z5325,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2209,(R Z5966 u75 75),Z2209,Z2209⟩,⟨Z3108,Z6888,Z3108,Z3108⟩⟩,⟨⟨(R Z692 u10 10),Z4904,(R (R Z7852 u58 58) u122 122),(R Z692 u10 10)⟩,⟨(R u96 Z1605 96),Z5433,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),(R Z6240 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3357,(R Z7067 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z989,Z4995,Z989,Z989⟩,⟨Z1815,Z5588,Z1815,Z1815⟩,⟨(R u113 Z2508 113),Z6425,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,(R Z7314 u75 75),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3642,(R Z7356 u75 75),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1035,Z5048,Z1035,Z1035⟩,⟨Z1854,Z5627,Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R Z6530 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3866,Z7492,(R Z297 u69 69)⟩,⟨(R u96 Z1238 96),Z5203,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z5765,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2872 119),Z6784,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u74 Z511 74),Z4728,(R Z7696 u89 89),(R u74 Z511 74)⟩,⟨(R Z1490 u21 21),Z5359,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2253 48),Z6024,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R Z6943 u58 58) u122 122),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z765,Z4931,Z765,Z765⟩,⟨(R u96 Z1645 96),Z5467,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),(R Z6306 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,Z7100,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z160,Z3680,(R Z7397 u75 75),Z160⟩,⟨(R (R Z1117 u21 21) u54 54),Z5069,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u37 Z1886 37),Z5661,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2670,Z6576,Z2670,Z2670⟩⟩,⟨⟨Z332,Z3884,(R (R Z7528 u58 58) u122 122),Z332⟩,⟨(R u74 Z1347 74),Z5260,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2131,Z5837,Z2131,Z2131⟩,⟨Z3030,Z6817,Z3030,Z3030⟩⟩,⟨⟨(R Z616 u75 75),Z4751,Z7734,(R Z616 u75 75)⟩,⟨(R u32 Z1535 32),Z5382,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,(R (R Z6092 u58 58) u122 122),Z2295,Z2295⟩,⟨Z3264,(R Z6983 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4953,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5499,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),Z6352,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3467,Z7139,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z186,Z3761,Z7421,Z186⟩,⟨Z1154,Z5127,Z1154,Z1154⟩,⟨Z1968,Z5695,Z1968,Z1968⟩,⟨(R u118 Z2776 118),Z6668,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z359,Z4120,(R (R Z7565 u58 58) u122 122),Z359⟩,⟨(R Z1408 u89 89),Z5305,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u74 Z2180 74),Z5870,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3075 u58 58),Z6863,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z650,Z4839,Z7781,Z650⟩,⟨(R u32 Z1577 32),Z5411,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2343 u101 101),Z6135,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3325,(R (R Z7034 u58 58) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R Z958 u51 51),Z4978,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1765,Z5542,Z1765,Z1765⟩,⟨(R u112 Z2477 112),(R (R Z6392 u58 58) u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3531,(R (R Z7296 u75 75) u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z261,Z3827,Z7455,Z261⟩,⟨(R u119 Z1192 119),Z5177,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z2025 u101 101),Z5727,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u119 Z2830 119),Z6738,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u74 Z486 74),Z4452,Z7599,(R u74 Z486 74)⟩,⟨(R u96 Z1444 96),Z5333,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,Z5976,Z2223,Z2223⟩,⟨(R Z3127 u57 57),Z6894,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4908,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1627 32),Z5437,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2375 112),(R (R Z6252 u75 75) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3382,Z7072,Z3382,Z3382⟩⟩,⟨⟨Z993,Z5006,Z993,Z993⟩,⟨Z1821,Z5600,Z1821,Z1821⟩,⟨(R u113 Z2518 113),(R (R Z6440 u58 58) u122 122),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3594,(R (R Z7321 u75 75) u89 89),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R (R (R Z7329 u58 58) u75 75) u122 122),(R u65 Z19 65)⟩,⟨Z1010,Z5014,Z1010,Z1010⟩,⟨Z1834,Z5608,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6494 u89 89),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z269 u2 2),Z3832,(R (R Z7471 u58 58) u122 122),(R Z269 u2 2)⟩,⟨(R u32 Z1210 32),Z5186,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),Z5744,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6746,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u74 Z495 74),Z4572,(R (R Z7615 u58 58) u122 122),(R u74 Z495 74)⟩,⟨(R u96 Z1452 96),Z5345,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2236,Z5990,Z2236,Z2236⟩,⟨Z3135,(R Z6918 u75 75),Z3135,Z3135⟩⟩,⟨⟨Z735,Z4915,Z735,Z735⟩,⟨(R u32 Z1633 32),Z5449,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),(R Z6268 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R Z7084 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R (R (R Z7367 u58 58) u75 75) u122 122),(R u65 Z71 65)⟩,⟨Z1040,Z5057,Z1040,Z1040⟩,⟨Z1865,Z5644,Z1865,Z1865⟩,⟨Z2647,Z6542,Z2647,Z2647⟩⟩,⟨⟨Z309,Z3873,Z7500,Z309⟩,⟨(R u96 Z1247 96),Z5226,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨Z2999,(R Z6795 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4736,(R Z7704 u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u85 Z1512 85),Z5369,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2261 48),Z6046,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3207 u122 122),Z6952,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z777,Z4936,Z777,Z777⟩,⟨(R u96 Z1650 96),Z5474,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z6322,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,(R Z7122 u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3703,Z7404,(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1124 85),Z5079,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z5667,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2675,Z6594,Z2675,Z2675⟩⟩,⟨⟨Z343,Z3984,(R (R Z7536 u58 58) u122 122),Z343⟩,⟨Z1368,Z5266,Z1368,Z1368⟩,⟨Z2138,Z5852,Z2138,Z2138⟩,⟨Z3038,(R (R (R Z6836 u58 58) u89 89) u122 122),Z3038,Z3038⟩⟩,⟨⟨Z628,Z4769,(R (R Z7751 u58 58) u122 122),Z628⟩,⟨(R u96 Z1556 96),Z5391,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2313 37),Z6110,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6991 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4958,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5506,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z6361,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3498,(R (R Z7155 u58 58) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z191,Z3767,(R Z7438 u89 89),Z191⟩,⟨(R u85 Z1175 85),Z5140,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1978 37),Z5704,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z6705 u58 58) u122 122),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z378,Z4172,(R Z7582 u89 89),Z378⟩,⟨Z1413,Z5312,Z1413,Z1413⟩,⟨Z2200,(R (R Z5942 u58 58) u122 122),Z2200,Z2200⟩,⟨Z3088,Z6872,Z3088,Z3088⟩⟩,⟨⟨(R Z666 u69 69),Z4867,(R (R Z7820 u58 58) u122 122),(R Z666 u69 69)⟩,⟨(R u32 Z1582 32),Z5417,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2348,(R (R Z6160 u58 58) u122 122),Z2348,Z2348⟩,⟨Z3333,(R Z7055 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z968,Z4983,Z968,Z968⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5559,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6406 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3542,(R Z7305 u75 75),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R (R Z7344 u75 75) u89 89),(R u65 Z27 65)⟩,⟨Z1019,Z5023,Z1019,Z1019⟩,⟨Z1846,Z5616,Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R Z6506 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,Z3856,Z7477,Z287⟩,⟨(R u32 Z1218 32),Z5191,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),Z5748,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,(R (R Z6768 u75 75) u89 89),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z504 74),Z4620,(R (R Z7630 u58 58) u122 122),(R u74 Z504 74)⟩,⟨Z1466,Z5351,Z1466,Z1466⟩,⟨(R Z2240 u75 75),Z6002,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3152 u117 117),(R (R (R Z6929 u58 58) u75 75) u122 122),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z739,Z4921,Z739,Z739⟩,⟨(R u32 Z1637 32),Z5456,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z6283 u58 58) u75 75) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3424,Z7089,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R (R (R Z7380 u58 58) u75 75) u122 122),(R u65 Z126 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5061,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u37 Z1873 37),Z5650,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6548,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z316,Z3877,(R Z7516 u89 89),Z316⟩,⟨(R (R Z1280 u9 9) u57 57),Z5250,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5788,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z6800,Z3018,Z3018⟩⟩,⟨⟨Z565,Z4742,(R Z7717 u89 89),Z565⟩,⟨(R u32 Z1522 32),Z5373,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z6062,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3236 u55 55),Z6958,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4944,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z5481,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),(R (R Z6338 u58 58) u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,Z7128,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z175,Z3710,Z7410,Z175⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5097,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1925 37),Z5679,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2679,(R (R Z6642 u58 58) u122 122),Z2679,Z2679⟩⟩,⟨⟨(R Z348 u69 69),Z4052,(R (R Z7549 u58 58) u122 122),(R Z348 u69 69)⟩,⟨Z1375,Z5279,Z1375,Z1375⟩,⟨(R (R Z2162 u10 10) u58 58),Z5863,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨Z3047,(R (R Z6845 u58 58) u122 122),Z3047,Z3047⟩⟩,⟨⟨Z638,Z4778,Z7757,Z638⟩,⟨(R u96 Z1560 96),Z5397,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,Z6116,Z2328,Z2328⟩,⟨Z3317,Z7000,Z3317,Z3317⟩⟩,⟨⟨(R Z930 u81 81),Z4966,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1751,Z5512,Z1751,Z1751⟩,⟨(R u48 Z2469 48),Z6373,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3505,Z7161,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3774,Z7444,(R u1 Z199 1)⟩,⟨(R u85 Z1185 85),Z5145,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2002 u55 55),Z5712,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6717,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z391,Z4228,Z7588,Z391⟩,⟨(R u32 Z1424 32),Z5320,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2204,Z5958,Z2204,Z2204⟩,⟨Z3103,(R Z6885 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z671,Z4900,(R (R Z7840 u58 58) u122 122),Z671⟩,⟨(R u96 Z1602 96),Z5423,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),(R Z6234 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,(R Z7061 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R Z985 u81 81),Z4992,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1809,Z5583,Z1809,Z1809⟩,⟨(R u112 Z2487 112),Z6412,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3559,(R Z7310 u75 75),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3635,(R (R Z7352 u75 75) u89 89),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1024,Z5041,Z1024,Z1024⟩,⟨Z1851,Z5620,Z1851,Z1851⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R (R Z6524 u58 58) u89 89) u122 122),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R Z294 u69 69),Z3861,Z7488,(R Z294 u69 69)⟩,⟨(R u96 Z1232 96),Z5198,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),Z5754,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z6779,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨(R u74 Z508 74),Z4704,(R Z7690 u89 89),(R u74 Z508 74)⟩,⟨Z1482,Z5355,Z1482,Z1482⟩,⟨(R u48 Z2247 48),(R (R Z6018 u58 58) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3157 u117 117),Z6936,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z747,Z4926,Z747,Z747⟩,⟨(R u32 Z1642 32),Z5464,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),(R Z6290 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3432,(R Z7096 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3670,(R Z7387 u75 75),Z141⟩,⟨Z1095,Z5065,Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z5656,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2666,Z6566,Z2666,Z2666⟩⟩,⟨⟨(R Z323 u3 3),Z3881,Z7522,(R Z323 u3 3)⟩,⟨(R Z1328 u10 10),Z5257,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2116,Z5832,Z2116,Z2116⟩,⟨Z3026,Z6808,Z3026,Z3026⟩⟩,⟨⟨(R Z591 u10 10),Z4748,(R (R (R Z7730 u58 58) u89 89) u122 122),(R Z591 u10 10)⟩,⟨(R u32 Z1532 32),Z5377,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),Z6080,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u119 Z3254 119),Z6964,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4950,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z5493,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),Z6344,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3460,Z7135,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z183,Z3758,Z7416,Z183⟩,⟨(R u118 Z1137 118),Z5110,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1962 118),Z5692,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2773 118),Z6648,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z353,Z4096,Z7555,Z353⟩,⟨Z1395,Z5298,Z1395,Z1395⟩,⟨(R u74 Z2169 74),Z5867,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3051,Z6850,Z3051,Z3051⟩⟩,⟨⟨(R Z644 u9 9),Z4803,Z7768,(R Z644 u9 9)⟩,⟨(R u32 Z1574 32),Z5407,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2337,(R Z6128 u89 89),Z2337,Z2337⟩,⟨Z3321,Z7016,Z3321,Z3321⟩⟩,⟨⟨(R Z934 u81 81),Z4970,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1761,Z5526,Z1761,Z1761⟩,⟨(R u112 Z2474 112),(R (R Z6389 u58 58) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3527,Z7172,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3800,Z7451,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5160,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2021,Z5719,Z2021,Z2021⟩,⟨(R u119 Z2821 119),Z6730,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4296,Z7595,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u32 Z1431 32),Z5330,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2214,(R Z5968 u75 75),Z2214,Z2214⟩,⟨Z3109,(R Z6890 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R Z694 u10 10),Z4905,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1606 96),Z5434,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),(R Z6242 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3359,Z7068,Z3359,Z3359⟩⟩,⟨⟨Z990,Z4996,Z990,Z990⟩,⟨Z1817,Z5597,Z1817,Z1817⟩,⟨(R u113 Z2509 113),Z6426,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3568,(R (R (R Z7317 u58 58) u75 75) u122 122),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3644,(R (R (R Z7359 u58 58) u75 75) u122 122),(R u65 Z67 65)⟩,⟨Z1036,Z5052,Z1036,Z1036⟩,⟨Z1856,Z5633,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6533,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3868,Z7494,(R Z298 u69 69)⟩,⟨(R u96 Z1241 96),Z5211,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z5767,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2930 113),Z6786,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z518,Z4732,(R Z7698 u89 89),Z518⟩,⟨(R u85 Z1500 85),Z5360,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2254 48),Z6026,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3181 u58 58),Z6945,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R Z771 u75 75),Z4932,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1646 96),Z5468,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),(R Z6308 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,(R (R Z7104 u58 58) u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3684,Z7398,Z161⟩,⟨(R (R Z1119 u21 21) u54 54),Z5070,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u37 Z1887 37),Z5662,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2671,Z6579,Z2671,Z2671⟩⟩,⟨⟨Z333,Z3885,Z7529,Z333⟩,⟨(R u74 Z1350 74),Z5262,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2133,Z5842,Z2133,Z2133⟩,⟨Z3031,(R Z6829 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z618,Z4756,Z7735,Z618⟩,⟨(R u96 Z1546 96),Z5383,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2302,Z6096,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6985 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z883,Z4954,Z883,Z883⟩,⟨Z1712,Z5500,Z1712,Z1712⟩,⟨(R u48 Z2458 48),(R Z6357 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3488,(R (R Z7142 u58 58) u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z187,Z3762,Z7422,Z187⟩,⟨Z1165,Z5133,Z1165,Z1165⟩,⟨(R u118 Z1969 118),Z5697,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2777 118),Z6671,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z365,Z4124,Z7566,Z365⟩,⟨(R (R Z1409 u75 75) u89 89),Z5306,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2183 u122 122),Z5871,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3077,(R (R Z6866 u58 58) u122 122),Z3077,Z3077⟩⟩,⟨⟨Z654,Z4843,(R (R Z7784 u58 58) u122 122),Z654⟩,⟨(R u32 Z1578 32),Z5413,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,Z6136,Z2344,Z2344⟩,⟨Z3326,(R (R Z7035 u58 58) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4979,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1770,Z5543,Z1770,Z1770⟩,⟨(R u112 Z2478 112),Z6396,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3533,(R Z7297 u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z262,Z3828,(R (R Z7458 u58 58) u122 122),Z262⟩,⟨(R u119 Z1193 119),Z5178,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2032 48),Z5737,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2831 119),Z6739,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u74 Z488 74),Z4492,(R (R Z7602 u58 58) u122 122),(R u74 Z488 74)⟩,⟨(R u96 Z1445 96),Z5334,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,Z5977,Z2226,Z2226⟩,⟨(R Z3130 u57 57),Z6895,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4909,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1628 32),Z5442,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),(R Z6254 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,Z7073,Z3384,Z3384⟩⟩,⟨⟨Z996,Z5007,Z996,Z996⟩,⟨Z1822,Z5601,Z1822,Z1822⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6442,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3595,(R Z7322 u75 75),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7330 u75 75),(R u65 Z21 65)⟩,⟨Z1015,Z5015,Z1015,Z1015⟩,⟨Z1840,Z5609,Z1840,Z1840⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6498 u89 89),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z270 u2 2),Z3852,Z7472,(R Z270 u2 2)⟩,⟨(R u32 Z1212 32),Z5188,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),Z5745,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6747,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u74 Z496 74),Z4588,Z7616,(R u74 Z496 74)⟩,⟨(R u96 Z1456 96),Z5346,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2237 u75 75),Z5992,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3137,(R Z6922 u75 75),Z3137,Z3137⟩⟩,⟨⟨Z736,Z4916,Z736,Z736⟩,⟨(R u32 Z1634 32),Z5453,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2387 112),(R Z6270 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,Z7085,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R Z7368 u75 75),(R u65 Z115 65)⟩,⟨Z1041,Z5058,Z1041,Z1041⟩,⟨Z1866,Z5646,Z1866,Z1866⟩,⟨Z2648,Z6543,Z2648,Z2648⟩⟩,⟨⟨Z310,Z3874,(R Z7512 u89 89),Z310⟩,⟨Z1255,Z5230,Z1255,Z1255⟩,⟨Z2084,Z5784,Z2084,Z2084⟩,⟨Z3005,Z6796,Z3005,Z3005⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4738,(R Z7712 u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5370,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2269 112),Z6048,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,Z6953,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4940,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z5475,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z6324,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3447,(R (R (R Z7125 u58 58) u89 89) u122 122),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z172,Z3704,Z7405,Z172⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5083,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z5668,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2676,Z6596,Z2676,Z2676⟩⟩,⟨⟨Z344,Z3989,Z7537,Z344⟩,⟨Z1369,Z5267,Z1369,Z1369⟩,⟨Z2141,Z5859,Z2141,Z2141⟩,⟨Z3041,(R Z6837 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z632,Z4772,Z7752,Z632⟩,⟨(R u96 Z1557 96),Z5393,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,Z6113,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6992,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4959,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5507,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),Z6362,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3500,Z7156,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z192,Z3769,(R (R (R Z7441 u58 58) u89 89) u122 122),Z192⟩,⟨(R u85 Z1177 85),Z5141,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1988 37),Z5706,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z6706 u58 58) u122 122),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z379,Z4212,(R (R (R Z7585 u58 58) u89 89) u122 122),Z379⟩,⟨(R u32 Z1414 32),Z5317,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2201,(R (R Z5943 u58 58) u122 122),Z2201,Z2201⟩,⟨(R Z3099 u122 122),(R (R Z6881 u58 58) u122 122),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z668 u69 69),Z4878,Z7821,(R Z668 u69 69)⟩,⟨(R u96 Z1599 96),Z5418,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),Z6162,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R (R Z7057 u75 75) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z972,Z4984,Z972,Z972⟩,⟨Z1796,Z5561,Z1796,Z1796⟩,⟨(R u112 Z2483 112),(R Z6408 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3553,(R Z7306 u75 75),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R (R Z7346 u75 75) u89 89),(R u65 Z32 65)⟩,⟨Z1021,Z5028,Z1021,Z1021⟩,⟨Z1847,Z5617,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z6508 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z288,Z3858,Z7478,Z288⟩,⟨(R u32 Z1219 32),Z5192,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),Z5749,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z6770 u75 75),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u74 Z505 74),Z4652,(R (R Z7631 u58 58) u122 122),(R u74 Z505 74)⟩,⟨Z1472,Z5352,Z1472,Z1472⟩,⟨(R Z2241 u75 75),Z6005,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3153 u117 117),(R Z6931 u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z740,Z4922,Z740,Z740⟩,⟨(R u32 Z1638 32),Z5457,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2401,(R (R (R Z6284 u58 58) u75 75) u122 122),Z2401,Z2401⟩,⟨Z3427,(R (R Z7092 u58 58) u122 122),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R Z7381 u75 75),(R u65 Z127 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5062,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1874 37),Z5652,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6560 u58 58) u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3878,(R (R (R Z7519 u58 58) u89 89) u122 122),Z320⟩,⟨Z1307,Z5252,Z1307,Z1307⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5813,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6803 u58 58) u122 122),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4745,(R (R (R Z7720 u58 58) u89 89) u122 122),(R Z586 u10 10)⟩,⟨(R u32 Z1523 32),Z5374,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),Z6066,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u119 Z3248 119),(R Z6960 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4945,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z5483,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),(R (R Z6339 u58 58) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3455,Z7130,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z176,Z3716,(R Z7412 u89 89),Z176⟩,⟨(R u85 Z1129 85),Z5100,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1929 37),Z5681,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2680,(R (R Z6643 u58 58) u122 122),Z2680,Z2680⟩⟩,⟨⟨(R Z349 u69 69),Z4056,Z7550,(R Z349 u69 69)⟩,⟨Z1376,Z5280,Z1376,Z1376⟩,⟨Z2164,Z5864,Z2164,Z2164⟩,⟨Z3048,Z6846,Z3048,Z3048⟩⟩,⟨⟨(R Z639 u9 9),Z4779,Z7758,(R Z639 u9 9)⟩,⟨(R u96 Z1561 96),Z5398,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2331,Z6118,Z2331,Z2331⟩,⟨Z3318,Z7002,Z3318,Z3318⟩⟩,⟨⟨(R Z931 u81 81),Z4967,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1752,Z5513,Z1752,Z1752⟩,⟨(R u48 Z2471 48),Z6377,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3506,Z7162,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3793,Z7446,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1186 85),Z5146,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u119 Z2009 119),Z5713,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2818 119),(R Z6720 u89 89),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z403,Z4232,Z7590,Z403⟩,⟨(R u32 Z1425 32),Z5321,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2205,Z5959,Z2205,Z2205⟩,⟨(R Z3104 u122 122),Z6886,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z679,Z4902,(R (R Z7841 u58 58) u122 122),Z679⟩,⟨(R u96 Z1603 96),Z5424,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),(R Z6236 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,(R (R (R Z7065 u58 58) u75 75) u122 122),Z3351,Z3351⟩⟩,⟨⟨(R Z986 u81 81),Z4993,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1812,Z5586,Z1812,Z1812⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6416,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3560,(R Z7311 u75 75),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3639,(R Z7353 u75 75),(R u65 Z64 65)⟩,⟨Z1025,Z5046,Z1025,Z1025⟩,⟨Z1852,Z5624,Z1852,Z1852⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6526 u89 89),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z295 u69 69),Z3862,(R Z7490 u89 89),(R Z295 u69 69)⟩,⟨(R u96 Z1235 96),Z5199,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),Z5760,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6780,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R u74 Z509 74),Z4717,(R Z7691 u89 89),(R u74 Z509 74)⟩,⟨Z1485,Z5356,Z1485,Z1485⟩,⟨(R u48 Z2248 48),(R (R Z6020 u58 58) u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,Z6939,Z3158,Z3158⟩⟩,⟨⟨Z748,Z4927,Z748,Z748⟩,⟨(R u96 Z1643 96),Z5465,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z6293,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,Z7097,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3672,(R (R (R Z7395 u58 58) u75 75) u122 122),Z158⟩,⟨Z1107,Z5067,Z1107,Z1107⟩,⟨(R u37 Z1881 37),Z5657,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2667,Z6574,Z2667,Z2667⟩⟩,⟨⟨(R Z326 u3 3),Z3882,Z7524,(R Z326 u3 3)⟩,⟨(R (R Z1330 u10 10) u58 58),Z5258,(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨Z2121,Z5834,Z2121,Z2121⟩,⟨Z3028,Z6811,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z605 74),Z4749,(R (R (R Z7731 u58 58) u89 89) u122 122),(R u74 Z605 74)⟩,⟨(R u32 Z1533 32),Z5379,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),(R (R Z6090 u58 58) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3255 119),(R (R Z6968 u58 58) u122 122),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4951,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2437 112),Z6349,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3463,Z7136,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z184,Z3759,Z7417,Z184⟩,⟨(R u118 Z1140 118),Z5116,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1966 118),Z5693,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2774 118),(R (R Z6663 u58 58) u122 122),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z354,Z4100,Z7556,Z354⟩,⟨Z1404,Z5303,Z1404,Z1404⟩,⟨(R u74 Z2171 74),Z5868,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3052,(R (R Z6853 u58 58) u122 122),Z3052,Z3052⟩⟩,⟨⟨Z647,Z4816,(R (R Z7779 u58 58) u122 122),Z647⟩,⟨(R u32 Z1575 32),Z5409,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2340,Z6130,Z2340,Z2340⟩,⟨Z3322,(R (R Z7019 u58 58) u122 122),Z3322,Z3322⟩⟩,⟨⟨Z936,Z4971,Z936,Z936⟩,⟨Z1762,Z5535,Z1762,Z1762⟩,⟨(R u112 Z2475 112),(R (R Z6390 u58 58) u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3528,(R Z7293 u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z247,Z3823,Z7452,Z247⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5167,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u119 Z2022 119),Z5720,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2822 119),Z6734,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4333,Z7596,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1432 32),Z5331,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,Z5973,Z2217,Z2217⟩,⟨Z3115,Z6891,Z3115,Z3115⟩⟩,⟨⟨(R Z697 u10 10),Z4906,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1607 96),Z5435,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),(R Z6244 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3372,Z7069,Z3372,Z3372⟩⟩,⟨⟨Z991,Z4997,Z991,Z991⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨(R u113 Z2512 113),Z6428,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R Z7318 u75 75),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3645,(R Z7360 u75 75),(R u65 Z68 65)⟩,⟨Z1037,Z5053,Z1037,Z1037⟩,⟨Z1858,Z5637,Z1858,Z1858⟩,⟨Z2628,Z6534,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3869,Z7495,Z300⟩,⟨(R u96 Z1242 96),Z5213,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),Z5773,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2933 113),Z6787,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z519,Z4733,(R Z7699 u89 89),Z519⟩,⟨(R u85 Z1501 85),Z5362,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2255 48),Z6030,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u54 54),(R Z6948 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z773 u75 75),Z4933,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1647 96),Z5470,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),Z6310,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,(R Z7118 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3697,(R Z7400 u89 89),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1120 u21 21) u54 54),Z5071,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u37 Z1891 37),Z5664,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z2672,Z6580,Z2672,Z2672⟩⟩,⟨⟨Z334,Z3886,Z7530,Z334⟩,⟨(R (R Z1355 u89 89) u122 122),Z5263,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2134,Z5846,Z2134,Z2134⟩,⟨Z3032,(R Z6830 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z620,Z4757,(R (R Z7738 u58 58) u122 122),Z620⟩,⟨(R u96 Z1547 96),Z5384,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2307,Z6098,Z2307,Z2307⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6986 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z894,Z4955,Z894,Z894⟩,⟨Z1723,Z5502,Z1723,Z1723⟩,⟨(R u48 Z2460 48),(R Z6358 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3489,Z7143,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z188,Z3763,(R Z7434 u89 89),Z188⟩,⟨(R Z1169 u21 21),Z5137,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u118 Z1970 118),Z5700,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2778 118),Z6672,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z374,Z4129,(R Z7578 u89 89),Z374⟩,⟨(R (R Z1410 u75 75) u89 89),Z5309,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨(R Z3078 u58 58),Z6867,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z656,Z4846,Z7785,Z656⟩,⟨(R u32 Z1579 32),Z5414,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2345 u101 101),Z6142,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3327,Z7036,Z3327,Z3327⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4980,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5544,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2479 112),Z6397,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3534,(R Z7300 u75 75),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z263,Z3829,Z7459,Z263⟩,⟨(R u32 Z1203 32),Z5183,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),Z5738,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2832 119),Z6741,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u74 Z489 74),Z4512,Z7603,(R u74 Z489 74)⟩,⟨(R u96 Z1446 96),Z5342,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,Z5978,Z2227,Z2227⟩,⟨(R Z3131 u57 57),(R (R Z6898 u58 58) u122 122),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4910,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1629 32),Z5444,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),(R Z6255 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,Z7075,Z3385,Z3385⟩⟩,⟨⟨Z998,Z5011,Z998,Z998⟩,⟨Z1824,Z5602,Z1824,Z1824⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6444,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3596,(R Z7323 u75 75),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31964 ok31964)
