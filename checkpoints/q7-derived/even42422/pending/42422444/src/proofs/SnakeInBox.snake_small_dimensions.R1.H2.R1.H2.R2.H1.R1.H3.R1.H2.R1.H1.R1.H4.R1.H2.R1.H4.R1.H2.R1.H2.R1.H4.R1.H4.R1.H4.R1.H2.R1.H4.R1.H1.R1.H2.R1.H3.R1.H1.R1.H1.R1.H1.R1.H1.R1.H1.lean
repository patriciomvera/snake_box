import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36566 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 918823944382414872) (lf 1071965570347876390) (lf 1204357)) (node (lf 1433647) (lf 8855148809891132719132) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 141304022384714) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727731871803) (lf 1098962979258581012) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 43433863553039) (lf 92369916461096) (lf 135247849668658) (lf 43433863553039)) (node (lf 31339772796967) (lf 9371864819434403758126) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 74770146476040) (lf 1761367) (lf 1761367)) (node (lf 3391755) (lf 1126034055449444372) (lf 3391755) (lf 3391755))) (node (node (lf 819742003801809042) (lf 1144014371850010678) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107741) (lf 738678858970333196) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 9002749775282748817420) (lf 6241869909) (lf 6241869909)) (node (lf 3522875) (lf 9003083047152732979222) (lf 3522875) (lf 3522875))) (node (node (lf 105014031999119) (lf 1144046259834699888) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459212463857270853) (lf 141297579540506) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1957999) (lf 738668407570071566) (lf 1957999) (lf 1957999)) (node (lf 3277175) (lf 1125990074983694372) (lf 3277175) (lf 3277175)))) (node (node (node (lf 40134926082057) (lf 810737553593761820) (lf 1108019656671526950) (lf 40134926082057)) (node (lf 130853696299150) (lf 6420223629252828135454) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436465229) (lf 6051171642093026263048) (lf 5436465229) (lf 5436465229)) (node (lf 1135045110511911098) (lf 107756703236116) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 26939175854089) (lf 1144008874291871788) (lf 1098986069003157572) (lf 26939175854089)) (node (lf 135252279746710) (lf 9371864823832450269238) (lf 135252279746710) (lf 135252279746710)) (node (lf 119311441649815) (lf 9076680864566774104072) (lf 119311441649815) (lf 119311441649815)) (node (lf 3408153) (lf 738672807227195414) (lf 3408153) (lf 3408153))) (node (node (lf 972865490711134344) (lf 963880282359513160) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309039) (lf 141296773971982) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 1125976880844193804) (lf 6376054815) (lf 6376054815)) (node (lf 3342663) (lf 84667361706010) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 6862900443329807499280) (lf 1351717) (lf 1351717)) (node (lf 963883583378350274) (lf 1125990074983677985) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1144045712696787118) (lf 882783596853936142) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3416479) (lf 1125990074983792676) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900812294652502148) (lf 878297595452440606) (lf 1107993268392067114) (lf 900812294652502148)) (node (lf 11879702697) (lf 7527055295275178770462) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 1098953083653881864) (lf 14027432081) (lf 14027432081)) (node (lf 115457138711704186634747966) (lf 107756703334420) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7674638256168252850316) (lf 95668451344430) (lf 9224480031222948347974) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 8043735291414593568844) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 9224470989938833129480) (lf 5973385289) (lf 5973385289)) (node (lf 3178789) (lf 891795194289405974) (lf 3178789) (lf 3178789))) (node (node (lf 102814874558611) (lf 963883583041880142) (lf 102814874558611) (lf 102814874558611)) (node (lf 9371806279240076607646) (lf 107756703195156) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2105553) (lf 1125976880844455948) (lf 2105553) (lf 2105553)) (node (lf 3195219) (lf 84667361804314) (lf 3195219) (lf 3195219))) (node (node (lf 26940786663461) (lf 9371648634557661675544) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399367) (lf 107762944606250) (lf 14027399367) (lf 14027399367)) (node (lf 8389599349) (lf 9076680867865308987406) (lf 8389599349) (lf 8389599349)) (node (lf 756694357259911184) (lf 9002956954059747770404) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 42334217805837) (lf 1134996726899245086) (lf 1126030756914511914) (lf 42334217805837)) (node (lf 33538661834773) (lf 9372026945722454507560) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 9076491713382424199176) (lf 1744981) (lf 1744981)) (node (lf 1056881) (lf 1098987168514752532) (lf 1056881) (lf 1056881))) (node (node (lf 30238650343447) (lf 1135006073083625524) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001528610971) (lf 1144046255204139120) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398212635) (lf 1098955282677137420) (lf 51133398212635) (lf 51133398212635)) (node (lf 3359023) (lf 7748515298953851863062) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280076) (lf 981902377450422358) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 882787994900373526) (lf 2105533) (lf 2105533)) (node (lf 1958123) (lf 7748308128972945932302) (lf 1958123) (lf 1958123)) (node (lf 3440993) (lf 1098962979258974234) (lf 3440993) (lf 3440993))) (node (node (lf 3959808043) (lf 7896026202248525037592) (lf 3959808043) (lf 3959808043)) (node (lf 1486237360290627659) (lf 141303753916466) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69827109511223) (lf 82465922400276) (lf 69827109511223) (lf 69827109511223)) (node (lf 89619862323216) (lf 137447141097510) (lf 89619862323216) (lf 89619862323216))))) (node (node (node (node (lf 1597587) (lf 981874339165716504) (lf 115454224449574) (lf 1597587)) (node (lf 61026184060967) (lf 9371765730346996776988) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 1157562559563251828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13946306041455445753914) (lf 90162772344852) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 43433863667727) (lf 810742501865848876) (lf 1126015363751493682) (lf 43433863667727)) (node (lf 30239992635415) (lf 9298140893534214635566) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 945830694041763848) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457297) (lf 693636809342795798) (lf 3457297) (lf 3457297))) (node (node (lf 1253401) (lf 954865386523361338) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 882782497342234636) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 891789696731234316) (lf 6241820749) (lf 6241820749)) (node (lf 3440961) (lf 9224480004834669281302) (lf 3440961) (lf 3440961))) (node (node (lf 855771900802187406) (lf 1144052856904466556) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 117111747289221) (lf 90162772344865) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438094895) (lf 9002749776382260445198) (lf 69826438094895) (lf 69826438094895)) (node (lf 3424633) (lf 90164919877668) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1188989886728962057) (lf 918823944650850332) (lf 108856349179946) (lf 1188989886728962057)) (node (lf 1450033) (lf 7895963155152276619294) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 7231763262812585050120) (lf 5436448841) (lf 5436448841)) (node (lf 14020102025499227619388) (lf 134148203528212) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 82209907429036952849072140) (lf 900815593925050414) (lf 9224317900536851087428) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 9372080996614564446262) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 9002902895471056437256) (lf 135804116164759) (lf 135804116164759)) (node (lf 3522841) (lf 82466190966806) (lf 3522841) (lf 3522841))) (node (node (lf 1269787) (lf 1135017068199903304) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 88520216100878) (lf 8523341871) (lf 8523341871)) (node (lf 778333) (lf 1107962482066341900) (lf 778333) (lf 778333)) (node (lf 3490121) (lf 1125984577425555482) (lf 3490121) (lf 3490121))) (node (node (lf 99517413531813) (lf 7895918111459421437968) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 17247322150) (lf 1646665) (lf 1646665)) (node (lf 13577380161132323012656) (lf 1071934784022069262) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3539325) (lf 891802891139465252) (lf 3539325) (lf 3539325)))) (node (node (node (lf 614413) (lf 878304192522305566) (lf 1098987168514752554) (lf 614413)) (node (lf 11879686289) (lf 7600869293167915466782) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 675614713715015688) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204578889967) (lf 130849266090004) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 14161207443) (lf 819754099167117364) (lf 1099009158747635786) (lf 14161207443)) (node (lf 833265998702641304) (lf 1144026463994839116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973286937) (lf 639588115719241740) (lf 5973286937) (lf 5973286937)) (node (lf 3309863) (lf 1098960780235456534) (lf 3309863) (lf 3309863))) (node (node (lf 120409073868947) (lf 1135020366734786638) (lf 120409073868947) (lf 120409073868947)) (node (lf 499745) (lf 134148203487252) (lf 499745) (lf 499745)) (node (lf 1925283) (lf 78068144308238) (lf 1925283) (lf 1925283)) (node (lf 3342675) (lf 1107970178647736346) (lf 3342675) (lf 3342675))) (node (node (lf 10920724719606218145800) (lf 6641539518842936737816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512009) (lf 17247584298) (lf 13490512009) (lf 13490512009)) (node (lf 66528305913909) (lf 9076689875064563744782) (lf 66528305913909) (lf 66528305913909)) (node (lf 810737552788455440) (lf 9076870031144286797860) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 112711552868493) (lf 783718705078321192) (lf 945863679390810162) (lf 112711552868493)) (node (lf 64324987412501) (lf 9371729710346070769708) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 738665109035188232) (lf 64327135043605) (lf 64327135043605)) (node (lf 3219847) (lf 130849266286612) (lf 3219847) (lf 3219847))) (node (node (lf 1252030385236410391) (lf 918834390481076278) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 137451571470490) (lf 1157502079175065608) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072694859) (lf 7231799293808627335180) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162419) (lf 7748524306153106620438) (lf 3162419) (lf 3162419))) (node (node (lf 103364831715482) (lf 117658683899990) (lf 103364831715482) (lf 103364831715482)) (node (lf 1450145) (lf 1157555956185153558) (lf 1450145) (lf 1450145)) (node (lf 16175161517) (lf 6051225688587089690638) (lf 16175161517) (lf 16175161517)) (node (lf 3539297) (lf 9224317877447106904090) (lf 3539297) (lf 3539297))) (node (node (lf 33538124898341) (lf 9371909843336049639448) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052440094493458444) (lf 107762944655428) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140204310192311) (lf 891795194289242132) (lf 140204310192311) (lf 140204310192311)) (node (lf 734173610880778264) (lf 115454224252966) (lf 734173610880778264) (lf 734173610880778264))))) (node (node (node (node (lf 13221568645) (lf 1134996726496591896) (lf 137447141359654) (lf 13221568645)) (node (lf 61026049810447) (lf 9298077833243826683932) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 6051162634893771505672) (lf 131405666967695) (lf 131405666967695)) (node (lf 140204713140443) (lf 90164919828500) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 113811198828687) (lf 918828892922937388) (lf 1126034055449444402) (lf 113811198828687)) (node (lf 65425170161703) (lf 8043618184630142189620) (lf 65425170161703) (lf 65425170161703)) (node (lf 103366625961301253300994070) (lf 1125974681820938248) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3195157) (lf 8781343815899115896854) (lf 3195157) (lf 3195157))) (node (node (lf 84628054252200188107210772) (lf 981891933633462330) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 1157540562351046668) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 76969169731596) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 738675006250450970) (lf 3547567) (lf 3547567))) (node (node (lf 270365) (lf 6420151563962208682000) (lf 270365) (lf 270365)) (node (lf 954873085387358340) (lf 882795691481792545) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 140203907735727) (lf 891790796242862094) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539321) (lf 1107975676205809700) (lf 3539321) (lf 3539321)))) (node (node (node (lf 92919001325701) (lf 89620667629596) (lf 134148203626538) (lf 92919001325701)) (node (lf 7583703087) (lf 7379472335485979164702) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 693629111150739464) (lf 5436416017) (lf 5436416017)) (node (lf 16980599029) (lf 107756703268884) (lf 16980599029) (lf 16980599029))) (node (node (lf 97316511015053) (lf 954858789453594670) (lf 1071965570347909190) (lf 97316511015053)) (node (lf 3825639465) (lf 9371909862027747311674) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270019068054) (lf 1098953083654324232) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3473693) (lf 82468338450454) (lf 3473693) (lf 3473693))) (node (node (lf 50031738724379) (lf 963882481382768716) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 1157555955648282638) (lf 12819325087) (lf 12819325087)) (node (lf 1056861) (lf 9076680866765797359628) (lf 1056861) (lf 1056861)) (node (lf 3375437) (lf 84667361738778) (lf 3375437) (lf 3375437))) (node (node (lf 774711505958748292) (lf 9372026932528314974224) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 48933166964745) (lf 17247584294) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194289) (lf 882783596854001678) (lf 16175194289) (lf 16175194289)) (node (lf 3473791) (lf 9076689887159191650340) (lf 3473791) (lf 3473791)))) (node (node (node (lf 614427) (lf 954852741804097566) (lf 130849266286634) (lf 614427)) (node (lf 16174686353) (lf 7527109338470707314718) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 8781325793804024987656) (lf 185823505580115) (lf 185823505580115)) (node (lf 1153061709118619886) (lf 891820483057057812) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 46731190542357) (lf 927840490224205876) (lf 1126034055449444426) (lf 46731190542357)) (node (lf 34638576115755) (lf 9372081013107238862932) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384921) (lf 9002650696090946486284) (lf 14564384921) (lf 14564384921)) (node (lf 3457321) (lf 891795194289471510) (lf 3457321) (lf 3457321))) (node (node (lf 981886983818403986) (lf 981901277938794580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564861) (lf 141304022384660) (lf 1564861) (lf 1564861)) (node (lf 958501) (lf 1098956382188765198) (lf 958501) (lf 958501)) (node (lf 3473751) (lf 9076680874462378754074) (lf 3473751) (lf 3473751))) (node (node (lf 12416524453) (lf 7600770210677578252312) (lf 12416524453) (lf 12416524453)) (node (lf 119310502109321) (lf 141303216980010) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104664330421) (lf 1098956382189207566) (lf 139104664330421) (lf 139104664330421)) (node (lf 918823943845543952) (lf 3355787302) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 774704907479523460) (lf 837761900606865448) (lf 108856617779250) (lf 774704907479523460)) (node (lf 134702859460773) (lf 9371765739143089799212) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771155) (lf 9224110701968642834440) (lf 134704738771155) (lf 134704738771155)) (node (lf 3449251) (lf 1071972167417741332) (lf 3449251) (lf 3449251))) (node (node (lf 87421443301523) (lf 954870335600754742) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094124077) (lf 141296371580936) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 693631311784656908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309875) (lf 945838390623420438) (lf 3309875) (lf 3309875))) (node (node (lf 17044242358287) (lf 1080983768276009050) (lf 17044242358287) (lf 17044242358287)) (node (lf 1614019) (lf 1157560354231730198) (lf 1614019) (lf 1614019)) (node (lf 16980517037) (lf 7305604285601620901902) (lf 16980517037) (lf 16980517037)) (node (lf 3408241) (lf 9224480007033692536858) (lf 3408241) (lf 3408241))) (node (node (lf 97318390243469) (lf 6198817663272125448220) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432077) (lf 1157562556342026308) (lf 14027432077) (lf 14027432077)) (node (lf 139654554370230) (lf 1098960780235292692) (lf 139654554370230) (lf 139654554370230)) (node (lf 878296495538143256) (lf 107757106135078) (lf 878296495538143256) (lf 878296495538143256))))) (node (node (node (node (lf 1122313) (lf 756694358065217564) (lf 1126015363751493670) (lf 1122313)) (node (lf 131403519221903) (lf 9371909845535072895004) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855844044942) (lf 630578719588712456) (lf 130855844044942) (lf 130855844044942)) (node (lf 138004481663163) (lf 1107975676205760532) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 113261375897743) (lf 981879287706239020) (lf 8781541999571487998020) (lf 113261375897743)) (node (lf 135802505322647) (lf 9372026952319524274228) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 1098953083654127624) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277079) (lf 738672805079711766) (lf 3277079) (lf 3277079))) (node (node (lf 119307280507017) (lf 1144016570873266234) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341815) (lf 693632416597884942) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 945832893065019404) (lf 8523604059) (lf 8523604059)) (node (lf 3211591) (lf 9224110711864247484442) (lf 3211591) (lf 3211591))) (node (node (lf 1319069) (lf 6198817656675055681552) (lf 1319069) (lf 1319069)) (node (lf 179225630408775) (lf 141298250629156) (lf 179225630408775) (lf 179225630408775)) (node (lf 1144046262788374734) (lf 1098956382188912654) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3244411) (lf 90164919943204) (lf 3244411) (lf 3244411)))) (node (node (node (lf 110512261243017) (lf 878294296917508126) (lf 107757106135082) (lf 110512261243017)) (node (lf 3288670225) (lf 8043555122140730982430) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 74770146295816) (lf 16174948559) (lf 16174948559)) (node (lf 1153060609606975676) (lf 130849266024468) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 97316510998665) (lf 981880387217866798) (lf 9076743949046417866822) (lf 97316510998665)) (node (lf 8120639529) (lf 9372080998813587701818) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 9003083039456151584776) (lf 5973401685) (lf 5973401685)) (node (lf 3440927) (lf 1107967979624382486) (lf 3440927) (lf 3440927))) (node (node (lf 6107389979) (lf 1135019267223158860) (lf 6107389979) (lf 6107389979)) (node (lf 17114325175) (lf 90168610816020) (lf 17114325175) (lf 17114325175)) (node (lf 663585) (lf 945832893065281548) (lf 663585) (lf 663585)) (node (lf 3359055) (lf 1107970178647670810) (lf 3359055) (lf 3359055))) (node (node (lf 161631296618535) (lf 6420169582758764707864) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912455614661) (lf 3355787297) (lf 114912455614661) (lf 114912455614661)) (node (lf 1974449) (lf 1098956382189010958) (lf 1974449) (lf 1974449)) (node (lf 878285499884830736) (lf 1098968476817113124) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 1946296333) (lf 981874339568369694) (lf 1098993765584617514) (lf 1946296333)) (node (lf 168229171806259) (lf 9372026940224896368670) (lf 168229171806259) (lf 168229171806259)) (node (lf 981902380739748034) (lf 7305604282303086018568) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2105473) (lf 1107993268392067092) (lf 2105473) (lf 2105473))) (node (node (lf 1243039678521868309) (lf 963877534721294388) (lf 9224480037820018114642) (lf 1243039678521868309)) (node (lf 67623924883483) (lf 9298239996915272777818) (lf 67623924883483) (lf 67623924883483)) (node (lf 977398781112287384) (lf 76969169551372) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244331) (lf 1098960780235522070) (lf 3244331) (lf 3244331))) (node (node (lf 51129237020685) (lf 116559172272212) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105535) (lf 82466190925846) (lf 2105535) (lf 2105535)) (node (lf 1966248) (lf 675618012249899022) (lf 1966248) (lf 1966248)) (node (lf 3490139) (lf 9076689881661633511450) (lf 3490139) (lf 3490139))) (node (node (lf 828759099802157192) (lf 9297870665461944008728) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7969930299079227113608) (lf 141300398063666) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 138554908508340) (lf 9003083042754686468110) (lf 138554908508340) (lf 138554908508340)) (node (lf 963859940119330832) (lf 115454224187430) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 7527046286980976582788) (lf 954855490918711336) (lf 1126008766681628722) (lf 7527046286980976582788)) (node (lf 134152768102564) (lf 9372026947921477763116) (lf 134152768102564) (lf 134152768102564)) (node (lf 118761551708356) (lf 74771757056008) (lf 118761551708356) (lf 118761551708356)) (node (lf 3178761) (lf 1099009158747635732) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 981891933365026870) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074909) (lf 639588115115261964) (lf 4094074909) (lf 4094074909)) (node (lf 14698561690) (lf 738667307521572876) (lf 14698561690) (lf 14698561690)) (node (lf 3359031) (lf 1125982378402594838) (lf 3359031) (lf 3359031))) (node (node (lf 86441664369572614550765582) (lf 1144034163059310682) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 141297579343898) (lf 46734412161093) (lf 46734412161093)) (node (lf 138554573144236) (lf 9076491716680959082510) (lf 138554573144236) (lf 138554573144236)) (node (lf 3506545) (lf 945846087204519972) (lf 3506545) (lf 3506545))) (node (node (lf 12684992677) (lf 7526983236581629083676) (lf 12684992677) (lf 12684992677)) (node (lf 44535523139655) (lf 115459526115402) (lf 44535523139655) (lf 44535523139655)) (node (lf 13872528070710125068344) (lf 891797393312530452) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 819744752580083736) (lf 1107993268392067110) (lf 819744752580083736) (lf 819744752580083736)))))) (node (node (node (node (node (lf 1335429) (lf 927831143637172248) (lf 1098987168514752550) (lf 1335429)) (node (lf 26941189349415) (lf 711654511084814364) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556239) (lf 1098993765584617505) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827243499579) (lf 1107970178647539732) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3154370575) (lf 1134999476013858856) (lf 137447141359666) (lf 3154370575)) (node (lf 31339772698647) (lf 8043708253324154880046) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 882780298319052808) (lf 65426915254295) (lf 65426915254295)) (node (lf 3375377) (lf 6051225692985136201750) (lf 3375377) (lf 3375377))) (node (node (lf 963857191877664914) (lf 900822190994817082) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685107381) (lf 1157515273583230988) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 9076536751577721241612) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 9076870023447705403414) (lf 3350935) (lf 3350935))) (node (node (lf 7010483411371519295630) (lf 138549404860536) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111747322053) (lf 1157540563290570778) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826572574799) (lf 7305649321597894688782) (lf 69826572574799) (lf 69826572574799)) (node (lf 3309943) (lf 90163309264932) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1188972293469110281) (lf 819744752848519196) (lf 1126034055449444390) (lf 1188972293469110281)) (node (lf 1071961176731410574) (lf 6862945487022662680606) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 639585916427550728) (lf 5436465225) (lf 5436465225)) (node (lf 1144052309766652090) (lf 4966367252) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 44531361882121) (lf 810743601377476654) (lf 1107993268392116292) (lf 44531361882121)) (node (lf 1107989974287310998) (lf 9371900852629469298742) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415255) (lf 9224254817156718952456) (lf 135804250415255) (lf 135804250415255)) (node (lf 3424537) (lf 7748371183765775745046) (lf 3424537) (lf 3424537))) (node (node (lf 972878685320454294) (lf 981894680869027912) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228309023) (lf 78073983025166) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 882782497342373900) (lf 8523604047) (lf 8523604047)) (node (lf 3375433) (lf 945840589646381082) (lf 3375433) (lf 3375433))) (node (node (lf 29140078370853) (lf 7379409277394614468624) (lf 29140078370853) (lf 29140078370853)) (node (lf 113263121064130) (lf 1157562554194542628) (lf 113263121064130) (lf 113263121064130)) (node (lf 1974385) (lf 891790796242894862) (lf 1974385) (lf 1974385)) (node (lf 3441021) (lf 882795691884707876) (lf 3441021) (lf 3441021)))) (node (node (node (lf 122893) (lf 810737553727979550) (lf 1126007667169984554) (lf 122893)) (node (lf 11879702673) (lf 7822203200455068467230) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 1125974681820758024) (lf 16174948553) (lf 16174948553)) (node (lf 115457138711704186634616894) (lf 108856349179924) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7674638256168252850312) (lf 1135002774548742190) (lf 1071972167417741386) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 9298113888429124780108) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 9224479997138087886856) (lf 8120901717) (lf 8120901717)) (node (lf 3162407) (lf 82468338483222) (lf 3162407) (lf 3162407))) (node (node (lf 120407060603027) (lf 981897979403911246) (lf 120407060603027) (lf 120407060603027)) (node (lf 516157) (lf 10805133332) (lf 516157) (lf 516157)) (node (lf 1712289) (lf 9076897039547911536652) (lf 1712289) (lf 1712289)) (node (lf 3227987) (lf 945840589646479386) (lf 3227987) (lf 3227987))) (node (node (lf 22542605918217) (lf 6198817661073102192664) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 108862456250410) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727597867093) (lf 9224254820455253835790) (lf 68727597867093) (lf 68727597867093)) (node (lf 774708755769425936) (lf 9076743930354720194596) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 86321394720901) (lf 1135014319085289502) (lf 1108019656671526954) (lf 86321394720901)) (node (lf 64325524299827) (lf 9372080988917983051816) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 9224065665972369047560) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105599) (lf 1107994367903711252) (lf 2105599) (lf 2105599))) (node (node (lf 47830836387863) (lf 1144013272338382900) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466222637210) (lf 9372081028500401651824) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232909905995) (lf 1107962482066096140) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457327) (lf 9002893895968383074326) (lf 3457327) (lf 3457327))) (node (node (lf 85837127663781805736230924) (lf 981902379597906006) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 1157533965952270358) (lf 1515697) (lf 1515697)) (node (lf 2056427) (lf 8781325797102559870990) (lf 2056427) (lf 2056427)) (node (lf 3473761) (lf 1107970178647932954) (lf 3473761) (lf 3473761))) (node (node (lf 1342104577880981547) (lf 7822257240352062128152) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 141304022384690) (lf 1679437) (lf 1679437)) (node (lf 66528440148023) (lf 82466190835732) (lf 66528440148023) (lf 66528440148023)) (node (lf 1144003925214478352) (lf 107756703334438) (lf 1144003925214478352) (lf 1144003925214478352))))) (node (node (node (node (lf 106663500726404) (lf 981891931351760920) (lf 130849266286630) (lf 106663500726404)) (node (lf 34637770743847) (lf 9371783744745506291740) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 5239505895649074839560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1702428837122097210) (lf 90163309215764) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 96217938927759) (lf 819749701120606252) (lf 1099009158747635762) (lf 96217938927759)) (node (lf 65424633258023) (lf 9372026949020989390894) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 1071931485487185928) (lf 65426781003799) (lf 65426781003799)) (node (lf 3490065) (lf 7305604289999667413014) (lf 3490065) (lf 3490065))) (node (node (lf 13745439023113) (lf 963872585778118714) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 891789696731193356) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 76970780311564) (lf 8389369941) (lf 8389369941)) (node (lf 3473729) (lf 738675004102967322) (lf 3473729) (lf 3473729))) (node (node (lf 855771900802154638) (lf 5756068777307456864272) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 954875284611965122) (lf 90170758348836) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1648386740299874350) (lf 78068144455694) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3449251) (lf 945846087204552740) (lf 3449251) (lf 3449251)))) (node (node (node (lf 84122371432581) (lf 927831143905607708) (lf 4966465578) (lf 84122371432581)) (node (lf 3288719405) (lf 8043537107742221467678) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 8781289765007005958152) (lf 7583965261) (lf 7583965261)) (node (lf 114852675792889672658288700) (lf 135247849373716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 82209907429036952849072136) (lf 918829992434565166) (lf 9076870048736472842308) (lf 82209907429036952849072136)) (node (lf 3825655849) (lf 9371864826031473524794) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 9224263824355973709832) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375389) (lf 82466727837718) (lf 3375389) (lf 3375389))) (node (node (lf 2080612379) (lf 1144024267454660680) (lf 2080612379) (lf 2080612379)) (node (lf 8523341855) (lf 141296774234126) (lf 8523341855) (lf 8523341855)) (node (lf 778329) (lf 7305793435686459179020) (lf 778329) (lf 778329)) (node (lf 3539273) (lf 84665751126042) (lf 3539273) (lf 3539273))) (node (node (lf 99517413499013) (lf 8043492064049366286352) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 17247387686) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657395039200477232) (lf 1098956382188945422) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3359103) (lf 7748524313849688014884) (lf 3359103) (lf 3359103)))) (node (node (node (lf 352271) (lf 900809546275553310) (lf 1107994367903711274) (lf 352271)) (node (lf 16174686381) (lf 7896017198347805163550) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 675614714251886600) (lf 1728595) (lf 1728595)) (node (lf 140204578889919) (lf 134148203626516) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 14161240211) (lf 837768497676632116) (lf 1108016358136594506) (lf 14161240211)) (node (lf 1531963) (lf 9372081008709192351820) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 7305550241306580729868) (lf 8120901657) (lf 8120901657)) (node (lf 3326247) (lf 1107967979624415254) (lf 3326247) (lf 3326247))) (node (node (lf 837756402579759250) (lf 1144027565989544014) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 466977) (lf 134149076582420) (lf 466977) (lf 466977)) (node (lf 1597603) (lf 78068681179150) (lf 1597603) (lf 1597603)) (node (lf 3391829) (lf 1125984577425653786) (lf 3391829) (lf 3391829))) (node (node (lf 10920724719606218129416) (lf 6862900447727854010392) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399365) (lf 115454224187425) (lf 14027399365) (lf 14027399365)) (node (lf 8389566517) (lf 9224263827654508593166) (lf 8389566517) (lf 8389566517)) (node (lf 819744752043212816) (lf 9224443983734231646244) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 95118293049477) (lf 878297596123529256) (lf 1098986069003108402) (lf 95118293049477)) (node (lf 64324987297813) (lf 6862999537914772619308) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 738665110645800968) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3285391) (lf 134148203823124) (lf 3285391) (lf 3285391))) (node (node (lf 1252047977422454807) (lf 927841589735833654) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 137451705688218) (lf 141296371138568) (lf 137451705688218) (lf 137451705688218)) (node (lf 50033349713947) (lf 675616914885754892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195187) (lf 9002902903167637831702) (lf 3195187) (lf 3195187))) (node (node (lf 846764701413228684) (lf 1135024764781297750) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105521) (lf 1157559254720086038) (lf 2105521) (lf 2105521)) (node (lf 16980467917) (lf 693632410490978318) (lf 16980467917) (lf 16980467917)) (node (lf 3244399) (lf 9076870025646728658970) (lf 3244399) (lf 3244399))) (node (node (lf 24741897609229) (lf 9372026936926361485336) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052440094493409292) (lf 945863679390810145) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 17047675094) (lf 82468338319380) (lf 17047675094) (lf 17047675094)) (node (lf 878288798956634136) (lf 130849266090022) (lf 878288798956634136) (lf 878288798956634136))))) (node (node (node (node (lf 11074117765) (lf 1144003925751349272) (lf 1071972167417741350) (lf 11074117765)) (node (lf 61026049777679) (lf 9371864809538799108124) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532684431) (lf 630578717172793352) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204713140411) (lf 945846087204503572) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 95668115996815) (lf 927836092177694764) (lf 1126035154961088562) (lf 95668115996815)) (node (lf 65424633159703) (lf 9297996781644673400884) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 891787497708077064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293461) (lf 9076491721079005593622) (lf 3293461) (lf 3293461))) (node (node (lf 84628054252200188107210760) (lf 1080966176089964602) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 1157559254048997388) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 882782497342308364) (lf 8389369885) (lf 8389369885)) (node (lf 3178821) (lf 7748371185964799000602) (lf 3178821) (lf 3178821))) (node (node (lf 270361) (lf 6862873421732043227152) (lf 270361) (lf 270361)) (node (lf 954875284410613892) (lf 891802890870751265) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507191861423) (lf 78070291939342) (lf 132507191861423) (lf 132507191861423)) (node (lf 3187075) (lf 1125990074983727140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001391241) (lf 1134996726765027356) (lf 135247849472042) (lf 92919001391241)) (node (lf 3288703017) (lf 7527046288075924013086) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 738665108095533064) (lf 7583965201) (lf 7583965201)) (node (lf 139105067245757) (lf 108856349114388) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 114908697059469) (lf 954870335063883822) (lf 1098987168514785350) (lf 114908697059469)) (node (lf 3825639449) (lf 8855419042361449857082) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270018969750) (lf 1107960283043282952) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3490077) (lf 945838390623125526) (lf 3490077) (lf 3490077))) (node (node (lf 3959676955) (lf 981896879892283468) (lf 3959676955) (lf 3959676955)) (node (lf 17114325179) (lf 1098956383061966862) (lf 17114325179) (lf 17114325179)) (node (lf 761889) (lf 9224254819355742208012) (lf 761889) (lf 761889)) (node (lf 3391821) (lf 945840589646413850) (lf 3391821) (lf 3391821))) (node (node (lf 810740302977712260) (lf 9372080975723843518480) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12101460469257547055112) (lf 141303619682342) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175194321) (lf 891790796242960398) (lf 16175194321) (lf 16175194321)) (node (lf 3506559) (lf 9224263839749136498724) (lf 3506559) (lf 3506559)))) (node (node (node (lf 614443) (lf 954870333990141982) (lf 134148203823146) (lf 614443)) (node (lf 32439284441139) (lf 7822257243650597011486) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505596499) (lf 9076473698983914684424) (lf 185823505596499) (lf 185823505596499)) (node (lf 1153061709118619838) (lf 107757106135060) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 46732801155093) (lf 954862087988478004) (lf 1126035154961088586) (lf 46732801155093)) (node (lf 32439015923739) (lf 9372026971011221946454) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 738667307118788620) (lf 14564368585) (lf 14564368585)) (node (lf 3506473) (lf 82468338548758) (lf 3506473) (lf 3506473))) (node (node (lf 981886983952621714) (lf 981901280086278228) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564857) (lf 725164212468531222) (lf 1564857) (lf 1564857)) (node (lf 565285) (lf 5682272792713718054926) (lf 565285) (lf 565285)) (node (lf 3539287) (lf 9224254827052323602458) (lf 3539287) (lf 3539287))) (node (node (lf 11342749833) (lf 7822131139562495524888) (lf 11342749833) (lf 11342749833)) (node (lf 13490495625) (lf 141303619682346) (lf 13490495625) (lf 13490495625)) (node (lf 16913440980) (lf 1107963581578166286) (lf 16913440980) (lf 16913440980)) (node (lf 927831143100301328) (lf 107756703268902) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 918820095555379332) (lf 900812295390167080) (lf 1071965570347876402) (lf 918820095555379332)) (node (lf 103366442524836) (lf 8855364991469339918380) (lf 103366442524836) (lf 103366442524836)) (node (lf 134704470319301) (lf 74769609572360) (lf 134704470319301) (lf 134704470319301)) (node (lf 3482023) (lf 1098993765584617492) (lf 3482023) (lf 3482023))) (node (node (lf 100615582834835) (lf 963870386754863158) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124061) (lf 1157540562082611208) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 693631313395269644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326259) (lf 1071939182068842518) (lf 3326259) (lf 3326259))) (node (node (lf 86440483642843358226989070) (lf 119857707155546) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1630403) (lf 1157562553255018518) (lf 1630403) (lf 1630403)) (node (lf 16174915757) (lf 693632412906897422) (lf 16174915757) (lf 16174915757)) (node (lf 3441009) (lf 90162772361252) (lf 3441009) (lf 3441009))) (node (node (lf 11879686309) (lf 6346391615862070296604) (lf 11879686309) (lf 11879686309)) (node (lf 13758931085) (lf 141300532330566) (lf 13758931085) (lf 13758931085)) (node (lf 13872528070710259515480) (lf 1107967979624251412) (lf 13872528070710259515480) (lf 13872528070710259515480)) (node (lf 783715955561054232) (lf 945863679390810150) (lf 783715955561054232) (lf 783715955561054232))))) (node (node (node (node (lf 22541666230281) (lf 774708756574732316) (lf 1099009158747635750) (lf 22541666230281)) (node (lf 131404458745999) (lf 9371927859933582409756) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416623758) (lf 8781280757807751200776) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1144052860663447770) (lf 1125990074983677972) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1187857) (lf 1080958479508570156) (lf 9076689904751377694788) (lf 1187857)) (node (lf 104465954168982) (lf 9372080995515052818484) (lf 104465954168982) (lf 104465954168982)) (node (lf 135804250415315) (lf 1107960283043086344) (lf 135804250415315) (lf 135804250415315)) (node (lf 3293463) (lf 738672805616582678) (lf 3293463) (lf 3293463))) (node (node (lf 119309428007063) (lf 927851485340483656) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228341807) (lf 738668412871671822) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 1071933684510441484) (lf 6376087583) (lf 6376087583)) (node (lf 3227975) (lf 84665214222362) (lf 3227975) (lf 3227975))) (node (node (lf 1319065) (lf 6346391609265000529936) (lf 1319065) (lf 1319065)) (node (lf 179226167279687) (lf 1098968476816801825) (lf 179226167279687) (lf 179226167279687)) (node (lf 1144046262788374702) (lf 1107963581577871374) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3342715) (lf 945846087204618276) (lf 3342715) (lf 3342715)))) (node (node (node (lf 756688309946753156) (lf 774708756708950046) (lf 945863679390810154) (lf 756688309946753156)) (node (lf 7583703081) (lf 6641611579735509680158) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 882780298318872584) (lf 14027448465) (lf 14027448465)) (node (lf 2089087) (lf 134148203560980) (lf 2089087) (lf 2089087))) (node (node (lf 114908697043081) (lf 981891932828155950) (lf 9224317901636362715206) (lf 114908697043081)) (node (lf 8120639513) (lf 9372026963314640552008) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 9076870015751124008968) (lf 5973401673) (lf 5973401673)) (node (lf 3473695) (lf 1125982378402299926) (lf 3473695) (lf 3473695))) (node (node (lf 87421711769747) (lf 1144026466477916236) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819226783) (lf 2818842644) (lf 12819226783) (lf 12819226783)) (node (lf 106390194915959185433296928) (lf 1071933684510703628) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457359) (lf 1125984577425588250) (lf 3457359) (lf 3457359))) (node (node (lf 161631833489447) (lf 7379400274593406222360) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502125765) (lf 10804936746) (lf 119310502125765) (lf 119310502125765)) (node (lf 16174948529) (lf 882783597256802318) (lf 16174948529) (lf 16174948529)) (node (lf 734172510832263184) (lf 1107975676206071844) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 24740957921293) (lf 981891931754414110) (lf 1108000964973576234) (lf 24740957921293)) (node (lf 1482805) (lf 9372080983420424912926) (lf 1482805) (lf 1482805)) (node (lf 963886882651390098) (lf 693629114372014088) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1056895) (lf 1126007667169984532) (lf 1056895) (lf 1056895))) (node (node (lf 1243039680132481045) (lf 981883685752750132) (lf 9224471046013926146158) (lf 1243039680132481045)) (node (lf 94905178124558541550665754) (lf 9372026973210245202010) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 882782497342128140) (lf 1794139) (lf 1794139)) (node (lf 3391789) (lf 1107967979624480790) (lf 3391789) (lf 3391789))) (node (node (lf 85835946946058649289785356) (lf 1135023665269669972) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548473) (lf 88520752709654) (lf 1548473) (lf 1548473)) (node (lf 16107765928) (lf 675618012786769934) (lf 16107765928) (lf 16107765928)) (node (lf 3318163) (lf 9224263834251578359834) (lf 3318163) (lf 3318163))) (node (node (lf 32438747504683) (lf 7822194189957278826520) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 10805133362) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554908508340) (lf 9076870019049658892302) (lf 138554908508340) (lf 138554908508340)) (node (lf 963877532305375248) (lf 130849266024486) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 1171471) (lf 954870334661230632) (lf 115454224449586) (lf 1171471)) (node (lf 134153036538020) (lf 9372080991117006307372) (lf 134153036538020) (lf 134153036538020)) (node (lf 134154915848402) (lf 1071931485487153160) (lf 134154915848402) (lf 134154915848402)) (node (lf 3211529) (lf 1108016358136594452) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 1080963977066709046) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107765) (lf 141296639574028) (lf 8389107765) (lf 8389107765)) (node (lf 137453652033690) (lf 738667308058443788) (lf 137453652033690) (lf 137453652033690)) (node (lf 3359035) (lf 9002956946363166375958) (lf 3359035) (lf 3359035))) (node (node (lf 87421577519247) (lf 131952335061104) (lf 87421577519247) (lf 87421577519247)) (node (lf 5167980613) (lf 891797393312587802) (lf 5167980613) (lf 5167980613)) (node (lf 131957100478636) (lf 9224065669270903930894) (lf 131957100478636) (lf 131957100478636)) (node (lf 3539313) (lf 1071946878649942052) (lf 3539313) (lf 3539313))) (node (node (lf 11611185293) (lf 7600770212876601507868) (lf 11611185293) (lf 11611185293)) (node (lf 61028331806791) (lf 130849266286625) (lf 61028331806791) (lf 61028331806791)) (node (lf 2056315) (lf 84667361607700) (lf 2056315) (lf 2056315)) (node (lf 837759151089598488) (lf 1126007667169984550) (lf 837759151089598488) (lf 837759151089598488)))))) (node (node (node (node (node (lf 1597573) (lf 954852741401444376) (lf 1107994367903711270) (lf 1597573)) (node (lf 26941189349391) (lf 9297870667660967264284) (lf 26941189349391) (lf 26941189349391)) (node (lf 61029271330887) (lf 1157562557281550418) (lf 61029271330887) (lf 61029271330887)) (node (lf 1702429936701104218) (lf 1125984577425457172) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 5301854223) (lf 1144006675268616232) (lf 1098993765584617522) (lf 5301854223)) (node (lf 65424767508519) (lf 9298086850338686091310) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641470535) (lf 891787497708011528) (lf 52232641470535) (lf 52232641470535)) (node (lf 3408145) (lf 693636808537489430) (lf 3408145) (lf 3408145))) (node (node (lf 963870386017198226) (lf 918836589504331834) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685107373) (lf 88520081621004) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 76968632827916) (lf 8389369947) (lf 8389369947)) (node (lf 3375425) (lf 9076897045045469675542) (lf 3375425) (lf 3375425))) (node (node (lf 720663361889681550) (lf 139648916504696) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 112713432342661) (lf 1157562553523453978) (lf 112713432342661) (lf 112713432342661)) (node (lf 69826572574767) (lf 738668409180684302) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375481) (lf 882795691481841700) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188989885655154697) (lf 837759151358033948) (lf 1126035154961088550) (lf 1188989885655154697)) (node (lf 1071961176731410574) (lf 7379454321087469649950) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 639585916695986184) (lf 7583965263) (lf 7583965263)) (node (lf 2072701) (lf 115454224154644) (lf 2072701) (lf 2072701))) (node (node (lf 82208726765350394861289480) (lf 819750800632234030) (lf 1126007667170033732) (lf 82208726765350394861289480)) (node (lf 135252682399894) (lf 9372026953419035902006) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804116164807) (lf 891787497976676360) (lf 135804116164807) (lf 135804116164807)) (node (lf 3473689) (lf 9002749780780306956310) (lf 3473689) (lf 3473689))) (node (node (lf 7969822190145161576584) (lf 1080973872671359048) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341879) (lf 882783596853862414) (lf 8523341879) (lf 8523341879)) (node (lf 6375989279) (lf 76970780409868) (lf 6375989279) (lf 6375989279)) (node (lf 3424585) (lf 1071941381091803162) (lf 3424585) (lf 3424585))) (node (node (lf 3557105701) (lf 7526983229984559317008) (lf 3557105701) (lf 3557105701)) (node (lf 117661167575234) (lf 2818883617) (lf 117661167575234) (lf 117661167575234)) (node (lf 1657395039200723024) (lf 78070291972110) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3473789) (lf 7748515306650433257508) (lf 3473789) (lf 3473789)))) (node (node (node (lf 221197) (lf 819744752982736926) (lf 108856617779242) (lf 221197)) (node (lf 16174686383) (lf 6862999530218191224862) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 5682272789415183171592) (lf 14027399313) (lf 14027399313)) (node (lf 115457138711704186097745982) (lf 4966465556) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7674638256168252833928) (lf 1135014320159031342) (lf 1108000964973576266) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 9371927886321861476428) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 6051171644292049518604) (lf 5973385241) (lf 5973385241)) (node (lf 3211559) (lf 945838390623158294) (lf 3211559) (lf 3211559))) (node (node (lf 120409073885339) (lf 1080977171206242382) (lf 120409073885339) (lf 120409073885339)) (node (lf 516145) (lf 115454224113684) (lf 516145) (lf 516145)) (node (lf 140751985574048) (lf 9224470992137856385036) (lf 140751985574048) (lf 140751985574048)) (node (lf 3277139) (lf 1071941381091901466) (lf 3277139) (lf 3277139))) (node (node (lf 26940786663433) (lf 6346391613663047041048) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270279) (lf 141300532297770) (lf 14564270279) (lf 14564270279)) (node (lf 68727597867061) (lf 7748524301755060109326) (lf 68727597867061) (lf 68727597867061)) (node (lf 783715955024183312) (lf 9224317882944665042980) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 95118293082253) (lf 1144003926154002462) (lf 891820483057057842) (lf 95118293082253)) (node (lf 29140480991253) (lf 7600842279266732589100) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 738665108229881864) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105597) (lf 1126008766681628692) (lf 2105597) (lf 2105597))) (node (node (lf 47832447000599) (lf 837769597188259894) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705696443) (lf 1144052852273938552) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626341195859) (lf 1125976880844013580) (lf 67626341195859) (lf 67626341195859)) (node (lf 3506479) (lf 9076680872263355498518) (lf 3506479) (lf 3506479))) (node (node (lf 103914386186381) (lf 1080981569252753494) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515681) (lf 88520752971798) (lf 1515681) (lf 1515681)) (node (lf 16846282987) (lf 9076473702282449567758) (lf 16846282987) (lf 16846282987)) (node (lf 3490145) (lf 1125984577425850394) (lf 3490145) (lf 3490145))) (node (node (lf 1417261) (lf 9371783742546483036184) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 891820483057057825) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826975031351) (lf 82466727706644) (lf 69826975031351) (lf 69826975031351)) (node (lf 734172511369134104) (lf 108856349179942) (lf 734172511369134104) (lf 734172511369134104))))) (node (node (node (node (lf 9463472261) (lf 1080953530968047640) (lf 134148203823142) (lf 9463472261)) (node (lf 25841409253391) (lf 7822338307344378200092) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 630578715964833800) (lf 131405666967751) (lf 131405666967751)) (node (lf 1702429936633724986) (lf 882795691481792532) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 113810124972175) (lf 837764099630121004) (lf 1108016358136594482) (lf 113810124972175)) (node (lf 65424633258007) (lf 9372080992216517935150) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907479) (lf 1098953083654062088) (lf 65427317907479) (lf 65427317907479)) (node (lf 3522833) (lf 693636810953408534) (lf 3522833) (lf 3522833))) (node (node (lf 31337759301653) (lf 963877535123947578) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 88520081883148) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1098955282677284876) (lf 6241820701) (lf 6241820701)) (node (lf 3506497) (lf 738675004639838234) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 5829855753602429288464) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 90168610865188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203907735787) (lf 78068681326606) (lf 140203907735787) (lf 140203907735787)) (node (lf 3473785) (lf 1071946878649974820) (lf 3473785) (lf 3473785)))) (node (node (node (lf 92918464454789) (lf 954852741669879836) (lf 115454224252970) (lf 92918464454789)) (node (lf 3288719401) (lf 9297915704756752678942) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 9002650693891923230728) (lf 5436448785) (lf 5436448785)) (node (lf 14020102025499227422780) (lf 137447141064724) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 82209907429036952849055752) (lf 927837191689322542) (lf 9224480030123436720196) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 8043735281518988918842) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270019068102) (lf 945830694042025992) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3391773) (lf 882787994900414486) (lf 3391773) (lf 3391773))) (node (node (lf 32437673631771) (lf 927853684363739212) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 1071934784021995534) (lf 12819325111) (lf 12819325111)) (node (lf 778273) (lf 882782497745174540) (lf 778273) (lf 778273)) (node (lf 3195211) (lf 882790193923702810) (lf 3195211) (lf 3195211))) (node (node (lf 6641602578041397330052) (lf 9297870661063897497616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 141300398063654) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974511) (lf 1107963581577904142) (lf 1974511) (lf 1974511)) (node (lf 3383707) (lf 8781541981979301953572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 614415) (lf 918823944785068062) (lf 1126008766681628714) (lf 614415)) (node (lf 11879653521) (lf 6863008537417445982238) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 7231799291609604079624) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204578824383) (lf 135247849472020) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 115459056910483) (lf 900818892459933748) (lf 1126030756914511946) (lf 115459056910483)) (node (lf 33539064487979) (lf 9372081009808703979598) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384981) (lf 639588117866725388) (lf 14564384981) (lf 14564384981)) (node (lf 3375401) (lf 1125982378402332694) (lf 3375401) (lf 3375401))) (node (node (lf 981871590655615122) (lf 963886879429279828) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 401441) (lf 141303619682324) (lf 401441) (lf 401441)) (node (lf 15705063586) (lf 78070291791886) (lf 15705063586) (lf 15705063586)) (node (lf 3359063) (lf 882790194326568986) (lf 3359063) (lf 3359063))) (node (node (lf 11879653541) (lf 7379409281792660979736) (lf 11879653541) (lf 11879653541)) (node (lf 114912455598217) (lf 115459526115370) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727329169461) (lf 945833992576909326) (lf 68727329169461) (lf 68727329169461)) (node (lf 837759150552727568) (lf 9224471005331995918372) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 112710479093893) (lf 810740302842593320) (lf 1107993268392067122) (lf 112710479093893)) (node (lf 93091568025198314593222676) (lf 7822230229749414133804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 9002749773083725561864) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3350935) (lf 135247849668628) (lf 3350935) (lf 3350935))) (node (node (lf 1252047979033067543) (lf 927848737836482614) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1548349) (lf 141296371384328) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 9076473701182937939980) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227955) (lf 9076689879462610255894) (lf 3227955) (lf 3227955))) (node (node (lf 103364831715468) (lf 1144031964036055126) (lf 103364831715468) (lf 103364831715468)) (node (lf 2105505) (lf 1107967979624341526) (lf 2105505) (lf 2105505)) (node (lf 15772262573) (lf 693632410759413774) (lf 15772262573) (lf 15772262573)) (node (lf 3285391) (lf 9224443978236673507354) (lf 3285391) (lf 3285391))) (node (node (lf 11068316686594672508940) (lf 1143997876692516888) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027432133) (lf 1098986069003108385) (lf 14027432133) (lf 14027432133)) (node (lf 17047675062) (lf 945838390622994452) (lf 17047675062) (lf 17047675062)) (node (lf 756694357796782104) (lf 134148203626534) (lf 756694357796782104) (lf 756694357796782104))))) (node (node (node (node (lf 13221601413) (lf 734173611149213724) (lf 1098993765584617510) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 8043735265026314502172) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130855844044998) (lf 630578717441228808) (lf 130855844044998) (lf 130855844044998)) (node (lf 139105067032763) (lf 1071946878649925652) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 113260302041231) (lf 954857689941966892) (lf 891820483325509700) (lf 113260302041231)) (node (lf 93696104730989123407757334) (lf 9371864822732938641460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511405016791359471638) (lf 74771757154312) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326229) (lf 9224065673668950442006) (lf 3326229) (lf 3326229))) (node (node (lf 84628054252200188107194376) (lf 102265521111098) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 141296773791758) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 891789696731267084) (lf 6376087639) (lf 6376087639)) (node (lf 3293509) (lf 9002749782979330211866) (lf 3293509) (lf 3293509))) (node (node (lf 270353) (lf 9371630615761105649680) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 1157533966891794468) (lf 1630279) (lf 1630279)) (node (lf 140203773485263) (lf 945833992576614414) (lf 140203773485263) (lf 140203773485263)) (node (lf 3195259) (lf 882795691481907236) (lf 3195259) (lf 3195259)))) (node (node (node (lf 110511187435657) (lf 1144003926019784732) (lf 137447141163050) (lf 110511187435657)) (node (lf 3288702993) (lf 7822194193255813709854) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 74769340989448) (lf 14027448525) (lf 14027448525)) (node (lf 16980598973) (lf 4966400020) (lf 16980598973) (lf 16980598973))) (node (node (lf 97316511015049) (lf 963865988708352046) (lf 1107994367903744070) (lf 97316511015049)) (node (lf 8120639541) (lf 9371927876426256826426) (lf 8120639541) (lf 8120639541)) (node (lf 1108003719927611542) (lf 1125974681821200392) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3359007) (lf 1071939182068547606) (lf 3359007) (lf 3359007))) (node (node (lf 6107160603) (lf 1080976071694614604) (lf 6107160603) (lf 6107160603)) (node (lf 12819292335) (lf 141297310679060) (lf 12819292335) (lf 12819292335)) (node (lf 729169) (lf 891789696999931916) (lf 729169) (lf 729169)) (node (lf 3457357) (lf 1071941381091835930) (lf 3457357) (lf 3457357))) (node (node (lf 810742502000967812) (lf 5829873772398985314328) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101460473106039095304) (lf 141303753916454) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175194289) (lf 78070292037646) (lf 16175194289) (lf 16175194289)) (node (lf 3539327) (lf 945846087204814884) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9814001136677396004876) (lf 963859941058854942) (lf 135247849668650) (lf 9814001136677396004876)) (node (lf 168228903354419) (lf 9297996769550045495326) (lf 168228903354419) (lf 168228903354419)) (node (lf 120410953392339) (lf 693629112224530440) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153061709118554302) (lf 1071964470836232212) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 46732801187861) (lf 954870335466537012) (lf 9076870056433054236754) (lf 46732801187861)) (node (lf 67623924949035) (lf 1144031961552978006) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368537) (lf 76968364245004) (lf 14564368537) (lf 14564368537)) (node (lf 3522857) (lf 945838390623223830) (lf 3522857) (lf 3522857))) (node (node (lf 1286173) (lf 1080980469741125716) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 1157509776696098838) (lf 1564849) (lf 1564849)) (node (lf 16174882985) (lf 6051207674188580175886) (lf 16174882985) (lf 16174882985)) (node (lf 3359067) (lf 891797393581326362) (lf 3359067) (lf 3359067))) (node (node (lf 11879653513) (lf 7895918115857467949080) (lf 11879653513) (lf 11879653513)) (node (lf 14027399305) (lf 141303753916458) (lf 14027399305) (lf 14027399305)) (node (lf 16913440948) (lf 1125977980356083726) (lf 16913440948) (lf 16913440948)) (node (lf 954852740864573456) (lf 108856349114406) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 918828891648401540) (lf 918826693899681832) (lf 1098987168514752562) (lf 918828891648401540)) (node (lf 1098981675520925860) (lf 9371873825534146887724) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 74770146443272) (lf 134704738771141) (lf 134704738771141)) (node (lf 3514795) (lf 1108000964973576212) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879251) (lf 963877534855512118) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107771) (lf 1157559253780561928) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 9002704739286475030540) (lf 138003407855771) (lf 138003407855771)) (node (lf 3391797) (lf 1098960780235718678) (lf 3391797) (lf 3391797))) (node (node (lf 86441664369572614550798358) (lf 119859854639194) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1728707) (lf 88521021145114) (lf 1728707) (lf 1728707)) (node (lf 16980222125) (lf 7748326143371455447054) (lf 16980222125) (lf 16980222125)) (node (lf 3457393) (lf 90163309232164) (lf 3457393) (lf 3457393))) (node (node (lf 11879686285) (lf 6420178592157042720796) (lf 11879686285) (lf 11879686285)) (node (lf 114362968211596) (lf 1157555959406379078) (lf 114362968211596) (lf 114362968211596)) (node (lf 113643749955258445950812216) (lf 84665214124052) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 878297595049787416) (lf 1071964470836232230) (lf 878297595049787416) (lf 878297595049787416))))) (node (node (node (node (lf 40133852274697) (lf 783715955829489692) (lf 1108016358136594470) (lf 40133852274697)) (node (lf 104465417232526) (lf 9372026939125384740892) (lf 104465417232526) (lf 104465417232526)) (node (lf 130855776862350) (lf 9076428662987640897544) (lf 130855776862350) (lf 130855776862350)) (node (lf 1144052860663447738) (lf 2818883604) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 9346855575561) (lf 94568939716652) (lf 945863679390859332) (lf 9346855575561)) (node (lf 135252682408119) (lf 7822257256844736544822) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311441748119) (lf 882780298721918984) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326231) (lf 7231862349700968775702) (lf 3326231) (lf 3326231))) (node (node (lf 119309428007049) (lf 927851487487967304) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341791) (lf 141296773939214) (lf 4228341791) (lf 4228341791)) (node (lf 6376054863) (lf 1098955282677317644) (lf 6376054863) (lf 6376054863)) (node (lf 3260743) (lf 84665751093274) (lf 3260743) (lf 3260743))) (node (node (lf 1319057) (lf 6420178585559972954128) (lf 1319057) (lf 1319057)) (node (lf 179226167328839) (lf 1157559255659610148) (lf 179226167328839) (lf 179226167328839)) (node (lf 1080995317913600174) (lf 1125977980355788814) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3375485) (lf 1098968476816916516) (lf 3375485) (lf 3375485)))) (node (node (node (lf 900803498022609028) (lf 878296495940796446) (lf 1071964470836232234) (lf 900803498022609028)) (node (lf 7583703057) (lf 6862972508620426952734) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 74771756908552) (lf 14027432137) (lf 14027432137)) (node (lf 69827243729007) (lf 135247849406484) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 114910844559497) (lf 1080959579020197934) (lf 9076870049835984470086) (lf 114910844559497)) (node (lf 12416639157) (lf 9372081006510169096264) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 9224443968341068857352) (lf 8120901719) (lf 8120901719)) (node (lf 3490079) (lf 82466727870486) (lf 3490079) (lf 3490079))) (node (node (lf 102815008792731) (lf 954876381639639118) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325167) (lf 10804871188) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 1098955282677579788) (lf 1777873) (lf 1777873)) (node (lf 3539279) (lf 882790193923768346) (lf 3539279) (lf 3539279))) (node (node (lf 161631833538599) (lf 7600761203478323494936) (lf 161631833538599) (lf 161631833538599)) (node (lf 13490512069) (lf 17247387690) (lf 13490512069) (lf 13490512069)) (node (lf 16174948529) (lf 7748515294555805351950) (lf 16174948529) (lf 16174948529)) (node (lf 734173610343907344) (lf 1125990074983989284) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 42333143965709) (lf 1080953531370700830) (lf 1126015363751493674) (lf 42333143965709)) (node (lf 31339638579237) (lf 6862999535715749363752) (lf 31339638579237) (lf 31339638579237)) (node (lf 981901281160872082) (lf 7748326140072920563720) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1056893) (lf 108856617779220) (lf 1056893) (lf 1056893))) (node (node (lf 1243039680132513813) (lf 1080962877555081268) (lf 9224480053213180903534) (lf 1243039680132513813)) (node (lf 94905178124558541550600218) (lf 1144034160576233562) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278171) (lf 76970780164108) (lf 51133398278171) (lf 51133398278171)) (node (lf 3457325) (lf 7305793441184017317910) (lf 3457325) (lf 3457325))) (node (node (lf 85837127537679366701088780) (lf 1144030864524427348) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548465) (lf 141297310842902) (lf 1548465) (lf 1548465)) (node (lf 1638568) (lf 7305586271203111387150) (lf 1638568) (lf 1638568)) (node (lf 3375457) (lf 945840589646675994) (lf 3375457) (lf 3375457))) (node (node (lf 3154485291) (lf 6715398552731947221016) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 141303619682354) (lf 5302231115) (lf 5302231115)) (node (lf 2023543) (lf 9224443971639603740686) (lf 2023543) (lf 2023543)) (node (lf 981874338628845584) (lf 134148203560998) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 25840603766799) (lf 963862690173468712) (lf 130849266286642) (lf 25840603766799)) (node (lf 1098981675520925860) (lf 7822257252446690033710) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134154714497220) (lf 1107960283042988040) (lf 134154714497220) (lf 134154714497220)) (node (lf 3293449) (lf 1126030756914511892) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488019) (lf 100066497855542) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 1157507577001721868) (lf 4094009373) (lf 4094009373)) (node (lf 16779010202) (lf 7231862344203410636812) (lf 16779010202) (lf 16779010202)) (node (lf 3391803) (lf 9076743922658138800150) (lf 3391803) (lf 3391803))) (node (node (lf 105014032031895) (lf 1135039058432458864) (lf 105014032031895) (lf 105014032031895)) (node (lf 5704851525) (lf 891797397272313882) (lf 5704851525) (lf 5704851525)) (node (lf 138554170245292) (lf 738668406764765198) (lf 138554170245292) (lf 138554170245292)) (node (lf 3211639) (lf 1098968476816818212) (lf 3211639) (lf 3211639))) (node (node (lf 12684992653) (lf 7822131141761518780444) (lf 12684992653) (lf 12684992653)) (node (lf 52232104534087) (lf 141303216980042) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827377979483) (lf 945840589646282772) (lf 69827377979483) (lf 69827377979483)) (node (lf 878304192119652376) (lf 108856617779238) (lf 878304192119652376) (lf 878304192119652376)))))) (node (node (node (node (node (lf 1335443) (lf 963859940656201752) (lf 1126008766681628710) (lf 1335443)) (node (lf 26941189316623) (lf 9371657643955939688476) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197523471) (lf 1157559260625666158) (lf 61028197523471) (lf 61028197523471)) (node (lf 1702429936701104186) (lf 90162503909396) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 5301985295) (lf 783720904101576748) (lf 1108000964973576242) (lf 5301985295)) (node (lf 34638307680295) (lf 9371873826633658515502) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 74771757088776) (lf 65426781003847) (lf 65426781003847)) (node (lf 3440913) (lf 693636808805924886) (lf 3440913) (lf 3440913))) (node (node (lf 963870386419851410) (lf 927843788759089210) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107357) (lf 141296639754252) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 882782497342275596) (lf 6241869853) (lf 6241869853)) (node (lf 3408193) (lf 9224470997635414523926) (lf 3408193) (lf 3408193))) (node (node (lf 855771900802187414) (lf 1144052854756982908) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 117111478853765) (lf 141298250334244) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129856700463) (lf 8781388847497343172622) (lf 62129856700463) (lf 62129856700463)) (node (lf 3408249) (lf 891802890870800420) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1188989886728896521) (lf 900809546141335580) (lf 107756703334442) (lf 1188989886728896521)) (node (lf 130854635823246) (lf 7600815249972386922526) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436465169) (lf 639585917232857096) (lf 5436465169) (lf 5436465169)) (node (lf 14020102025499227619420) (lf 130849265991700) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 82209907356971112272592904) (lf 837765199141748782) (lf 9076743947946906239044) (lf 82209907356971112272592904)) (node (lf 1515577) (lf 1144014369366933558) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 8781541966586139164680) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490073) (lf 9076536757075279380502) (lf 3490073) (lf 3490073))) (node (node (lf 972878685320454280) (lf 109962102505544) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228243487) (lf 891790796242821134) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1098955282677383180) (lf 8523603999) (lf 8523603999)) (node (lf 3457353) (lf 1107970178647638042) (lf 3457353) (lf 3457353))) (node (node (lf 1315079681447624741) (lf 7822131135164449013776) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117661570228418) (lf 10804871206) (lf 117661570228418) (lf 117661570228418)) (node (lf 1657395039200722992) (lf 945833992576647182) (lf 1657395039200722992) (lf 1657395039200722992)) (node (lf 3506557) (lf 9002893903664964468772) (lf 3506557) (lf 3506557)))) (node (node (node (lf 352269) (lf 837759151492251678) (lf 945864778902454314) (lf 352269)) (node (lf 11879686313) (lf 7379508364282998194206) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 675614713446580232) (lf 16174948497) (lf 16174948497)) (node (lf 115457138711701987074490430) (lf 115454224252948) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10403111059) (lf 1144009973803499566) (lf 1126015363751493706) (lf 10403111059)) (node (lf 12416524441) (lf 9372026965513663807564) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 639588115450806284) (lf 8120901705) (lf 8120901705)) (node (lf 3260711) (lf 1071939182068580374) (lf 3260711) (lf 3260711))) (node (node (lf 120409073901723) (lf 113260637388878) (lf 120409073901723) (lf 120409073901723)) (node (lf 516129) (lf 141301337702420) (lf 516129) (lf 516129)) (node (lf 1925315) (lf 9224479999337111142412) (lf 1925315) (lf 1925315)) (node (lf 3293523) (lf 1098962979258777626) (lf 3293523) (lf 3293523))) (node (node (lf 31338833174537) (lf 6420178589958019465240) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502125705) (lf 10805133354) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121131061) (lf 8781541969884674048014) (lf 8121131061) (lf 8121131061)) (node (lf 878297594512916496) (lf 9003083054849314373668) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 112710479126669) (lf 774711505823563816) (lf 107757106135090) (lf 112710479126669)) (node (lf 64324987412517) (lf 8855220876281263800364) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 738665108498317320) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105585) (lf 115454224449556) (lf 2105585) (lf 2105585))) (node (node (lf 47832447049751) (lf 900819991971561526) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 630578723279699976) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232909840411) (lf 675616912738271244) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522863) (lf 891795194558070806) (lf 3522863) (lf 3522863))) (node (node (lf 87971467575436) (lf 1080981571400237142) (lf 87971467575436) (lf 87971467575436)) (node (lf 2105529) (lf 1157540563022135318) (lf 2105529) (lf 2105529)) (node (lf 16175161549) (lf 9224047654872394416142) (lf 16175161549) (lf 16175161549)) (node (lf 3514795) (lf 8781596019677272358938) (lf 3514795) (lf 3514795))) (node (node (lf 26941055131685) (lf 9298122867041077215256) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344237589254090412032012) (lf 1157533969039278148) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1684415537855774774) (lf 882787994900283412) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 878287699444989976) (lf 4966465574) (lf 878287699444989976) (lf 878287699444989976))))) (node (node (node (node (lf 11074084997) (lf 89620399194136) (lf 135247849668646) (lf 11074084997)) (node (lf 61026049810471) (lf 8043699236229295472668) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 5682227753418909384712) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204713140459) (lf 891802890870751252) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 113811198713999) (lf 900814494413422636) (lf 1108019656671526962) (lf 113811198713999)) (node (lf 34638307581975) (lf 9371765743541136310324) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 1107960283043020808) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178773) (lf 7748326147769501958166) (lf 3178773) (lf 3178773))) (node (node (lf 84628054144109948558278664) (lf 981886984287633466) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980091061) (lf 141296640016396) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1125976880844161036) (lf 8389369933) (lf 8389369933)) (node (lf 3522881) (lf 7231862351899992031258) (lf 3522881) (lf 3522881))) (node (node (lf 270367) (lf 6346364587667236257808) (lf 270367) (lf 270367)) (node (lf 918844288368394372) (lf 90163309215777) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140203907735759) (lf 882783596853903374) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506553) (lf 1098968476816850980) (lf 3506553) (lf 3506553)))) (node (node (node (lf 110510650499205) (lf 963859940924637212) (lf 130849266090026) (lf 110510650499205)) (node (lf 3288719377) (lf 6420241643651337650206) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 675614712372822024) (lf 7583965257) (lf 7583965257)) (node (lf 14020102025498824769596) (lf 3355787284) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 79724190736521) (lf 927848737299611694) (lf 945864778902487110) (lf 79724190736521)) (node (lf 8120639543) (lf 9371900854828492554298) (lf 8120639543) (lf 8120639543)) (node (lf 972895731106496662) (lf 1071931485487448072) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3440925) (lf 891795194289373206) (lf 3440925) (lf 3440925))) (node (node (lf 50029859676187) (lf 954875282128011340) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 1071945231530573838) (lf 12819325103) (lf 12819325103)) (node (lf 761937) (lf 7748515293456293724172) (lf 761937) (lf 761937)) (node (lf 3244363) (lf 891797393312661530) (lf 3244363) (lf 3244363))) (node (node (lf 810742502202319010) (lf 9371864802941729341456) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535120453641) (lf 10805133350) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194321) (lf 1125977980355821582) (lf 16175194321) (lf 16175194321)) (node (lf 3441023) (lf 9002902910864219226148) (lf 3441023) (lf 3441023)))) (node (node (node (lf 352283) (lf 927831144039825438) (lf 115454224449578) (lf 352283)) (node (lf 16174686377) (lf 7379535385880762466334) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 675614715862499336) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310388927) (lf 137447141163028) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 29139004497941) (lf 918833290969448500) (lf 1108019656671526986) (lf 29139004497941)) (node (lf 67624059232307) (lf 9372026969911710318676) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384969) (lf 8781289767206029213708) (lf 14564384969) (lf 14564384969)) (node (lf 3424553) (lf 882787994900512790) (lf 3424553) (lf 3424553))) (node (node (lf 981886983952629915) (lf 963886881576763476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 141303753916436) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 958533) (lf 1071934784021889038) (lf 958533) (lf 958533)) (node (lf 3424599) (lf 7748515301152875118618) (lf 3424599) (lf 3424599))) (node (node (lf 101716168319113) (lf 7526983234382605828120) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270277) (lf 141301337702442) (lf 14564270277) (lf 14564270277)) (node (lf 7852433461) (lf 1071934784022331406) (lf 7852433461) (lf 7852433461)) (node (lf 900809545336029200) (lf 9224480012531250675748) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 112711552966797) (lf 819747502097350696) (lf 1126007667169984562) (lf 112711552966797)) (node (lf 134702591025317) (lf 9297969755648862617644) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 9076536749378697986056) (lf 119311307530437) (lf 119311307530437)) (node (lf 3416479) (lf 137447141359636) (lf 3416479) (lf 3416479))) (node (node (lf 1252047979033116695) (lf 954863187500105782) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124085) (lf 74771757015048) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 693631311247785996) (lf 67626072629275) (lf 67626072629275)) (node (lf 3277107) (lf 9224263832052555104278) (lf 3277107) (lf 3277107))) (node (node (lf 1302559) (lf 1144031966183538774) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 1107967980363235350) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980517069) (lf 693632411296284686) (lf 16980517069) (lf 16980517069)) (node (lf 3375473) (lf 9224470999834437779482) (lf 3375473) (lf 3375473))) (node (node (lf 11068316686594672459788) (lf 9372080980121890029592) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724033677) (lf 1157559257807093828) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577642678) (lf 1071939182068416532) (lf 16577642678) (lf 16577642678)) (node (lf 774708756306296856) (lf 135247849472038) (lf 774708756306296856) (lf 774708756306296856))))) (node (node (node (node (lf 13221798021) (lf 878288799225069596) (lf 1108000964973576230) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 9298113862040845713436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114363102445710) (lf 630578717978099720) (lf 114363102445710) (lf 114363102445710)) (node (lf 140204578660539) (lf 1098968476816801812) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 113261375783055) (lf 963864889196724268) (lf 7748524331441874059332) (lf 113261375783055)) (node (lf 135802102669463) (lf 9298113875234985246772) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 1071931485487251464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211543) (lf 738672804811276310) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462601) (lf 1135009371618508858) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 1157507577135939598) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 76970780344332) (lf 6376087631) (lf 6376087631)) (node (lf 3162439) (lf 9076536759274302636058) (lf 3162439) (lf 3162439))) (node (node (lf 1319071) (lf 5829873768000938803216) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 90170758610980) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203773255855) (lf 1071934784022036494) (lf 140203773255855) (lf 140203773255855)) (node (lf 3219847) (lf 891802890870865956) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261177481) (lf 756694358199435294) (lf 891820483057057834) (lf 110512261177481)) (node (lf 7583703085) (lf 7895981169550786134046) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 74769609424904) (lf 14027448521) (lf 14027448521)) (node (lf 16980549821) (lf 115454224187412) (lf 16980549821) (lf 16980549821))) (node (node (lf 114908697059465) (lf 963877534318641198) (lf 1126008766681661510) (lf 114908697059465)) (node (lf 3825541145) (lf 9372026955618059157562) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 8781596009781667708936) (lf 1777753) (lf 1777753)) (node (lf 3408159) (lf 1098960780235423766) (lf 3408159) (lf 3408159))) (node (node (lf 50031738740763) (lf 112161125761100) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 90162369667092) (lf 12819292319) (lf 12819292319)) (node (lf 729121) (lf 9224263826554996965388) (lf 729121) (lf 729121)) (node (lf 3490125) (lf 1098962979258712090) (lf 3490125) (lf 3490125))) (node (node (lf 30239724216359) (lf 6346382606463792283672) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039078920) (lf 141304022384678) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1974481) (lf 1071934784022134798) (lf 1974481) (lf 1974481)) (node (lf 734170311808974864) (lf 1071946878650236964) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 1155085) (lf 963877533244899358) (lf 137447141359658) (lf 1155085)) (node (lf 168229171789875) (lf 9371783745845017919518) (lf 168229171789875) (lf 168229171789875)) (node (lf 118211795902611) (lf 693629112761401352) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153061708850118846) (lf 1098986069003108372) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1243022086335823893) (lf 963869287243235380) (lf 9076897078030818508882) (lf 1243022086335823893)) (node (lf 67623924949019) (lf 9372081014206750490710) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564270233) (lf 76968632680460) (lf 14564270233) (lf 14564270233)) (node (lf 3195179) (lf 1071939182068645910) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 1080980471888609364) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564833) (lf 141297310810134) (lf 1564833) (lf 1564833)) (node (lf 1966280) (lf 675618011981463566) (lf 1966280) (lf 1966280)) (node (lf 3391835) (lf 7748524308352129875994) (lf 3391835) (lf 3391835))) (node (node (lf 12416524425) (lf 8855148807692109463576) (lf 12416524425) (lf 12416524425)) (node (lf 14564270217) (lf 141304022384682) (lf 14564270217) (lf 14564270217)) (node (lf 16443408564) (lf 9224317870850037137422) (lf 16443408564) (lf 16443408564)) (node (lf 954870333050617872) (lf 4966400038) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 918828892453707908) (lf 927833893154439208) (lf 1107994367903711282) (lf 918828892453707908)) (node (lf 134153036562613) (lf 9298113870836938735660) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098997070630109380) (lf 891787497707978760) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3547567) (lf 1126015363751493652) (lf 3547567) (lf 3547567))) (node (node (lf 100615985504407) (lf 981884785264377910) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 1157562552315494408) (lf 4094074925) (lf 4094074925)) (node (lf 16779010258) (lf 738667307253137420) (lf 16779010258) (lf 16779010258)) (node (lf 3424565) (lf 1107967979624677398) (lf 3424565) (lf 3424565))) (node (node (lf 86441664369572614550798350) (lf 1135026963804553306) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 141297579278362) (lf 1613893) (lf 1613893)) (node (lf 138554573144268) (lf 8781343811501069385742) (lf 138554573144268) (lf 138554573144268)) (node (lf 3482023) (lf 90164919844900) (lf 3482023) (lf 3482023))) (node (node (lf 103915460010125) (lf 7379409283991684235292) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 1157559257941311558) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259286072) (lf 882790193923571732) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 810737553325326360) (lf 1098986069003108390) (lf 810737553325326360) (lf 810737553325326360))))) (node (node (node (node (lf 40134926016521) (lf 878297595318222876) (lf 1126030756914511910) (lf 40134926016521)) (node (lf 130854635831471) (lf 9372080982320913285148) (lf 130854635831471) (lf 130854635831471)) (node (lf 1712209) (lf 9224002615577585745928) (lf 1712209) (lf 1712209)) (node (lf 1144052860663316666) (lf 3355754516) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 26939175854093) (lf 1135001675037114412) (lf 1071964470836281412) (lf 26939175854093)) (node (lf 1107989974287310998) (lf 9371783759039157452854) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415303) (lf 8781532959386884407304) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375385) (lf 7305649325995941199894) (lf 3375385) (lf 3375385))) (node (node (lf 828750302635278472) (lf 954873083104755784) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8523341883) (lf 88520215838734) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 1107962482066276364) (lf 8523604055) (lf 8523604055)) (node (lf 3293511) (lf 882790193923670042) (lf 3293511) (lf 3293511))) (node (node (lf 1351843) (lf 6641539514444890226704) (lf 1351843) (lf 1351843)) (node (lf 118211393167559) (lf 1107975676205760545) (lf 118211393167559) (lf 118211393167559)) (node (lf 1144046262788145326) (lf 78068681359374) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3391869) (lf 1107975676205875236) (lf 3391869) (lf 3391869)))) (node (node (node (lf 900812294115631236) (lf 783715955963707422) (lf 1098986069003108394) (lf 900812294115631236)) (node (lf 11879702701) (lf 7379481342685233922078) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 1071931485487005704) (lf 16174948557) (lf 16174948557)) (node (lf 69827243728991) (lf 137447141097492) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 7674566190327676371080) (lf 1080971124630487086) (lf 9076897071433748742214) (lf 7674566190327676371080)) (node (lf 12416639145) (lf 9371873843126332932172) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 9076897037348888281096) (lf 5973401625) (lf 5973401625)) (node (lf 3522847) (lf 882787994900447254) (lf 3522847) (lf 3522847))) (node (node (lf 120407194837147) (lf 963883580894396494) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325151) (lf 17247387668) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 1107962482066538508) (lf 2105561) (lf 2105561)) (node (lf 3162451) (lf 891797393312727066) (lf 3162451) (lf 3162451))) (node (node (lf 1384489) (lf 7895909108658213191704) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 107756703268897) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007157) (lf 8781532962685419290638) (lf 2007157) (lf 2007157)) (node (lf 878288798419763216) (lf 8781596025174830497828) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 42334217707533) (lf 89620801847326) (lf 1108016358136594474) (lf 42334217707533)) (node (lf 33538661834789) (lf 9371765736944066543656) (lf 33538661834789) (lf 33538661834789)) (node (lf 981902380672499858) (lf 9002704737087451774984) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056889) (lf 945864778902454292) (lf 1056889) (lf 1056889))) (node (node (lf 1237015) (lf 98966986227764) (lf 9224480056511715786868) (lf 1237015)) (node (lf 138001394393243) (lf 9372081016405773746266) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626206978123) (lf 945832893064839180) (lf 67626206978123) (lf 67626206978123)) (node (lf 3506477) (lf 882787995303313430) (lf 3506477) (lf 3506477))) (node (node (lf 85837127663781805736280084) (lf 1144030866671910996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548449) (lf 141297310908438) (lf 1548449) (lf 1548449)) (node (lf 16107765928) (lf 675618014397382670) (lf 16107765928) (lf 16107765928)) (node (lf 3408225) (lf 1071941381092098074) (lf 3408225) (lf 3408225))) (node (node (lf 3959791659) (lf 7822230218754297856024) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 135247849472033) (lf 6107537483) (lf 6107537483)) (node (lf 69827109511255) (lf 738672804676943892) (lf 69827109511255) (lf 69827109511255)) (node (lf 1080953530431176720) (lf 135247849406502) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 43432789811215) (lf 981877088682983464) (lf 134148203823154) (lf 43432789811215)) (node (lf 1499191) (lf 9371783754641110941742) (lf 1499191) (lf 1499191)) (node (lf 134154915848388) (lf 1125974681820905480) (lf 134154915848388) (lf 134154915848388)) (node (lf 3326217) (lf 1108019656671526932) (lf 3326217) (lf 3326217))) (node (node (lf 118209782210711) (lf 1135007172595253302) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 738667307118895116) (lf 8389107757) (lf 8389107757)) (node (lf 137453652033690) (lf 738667309669056524) (lf 137453652033690) (lf 137453652033690)) (node (lf 3506491) (lf 9224317875248083648534) (lf 3506491) (lf 3506491))) (node (node (lf 105014032031887) (lf 1144046257687216240) (lf 105014032031887) (lf 105014032031887)) (node (lf 5704884293) (lf 88521021407258) (lf 5704884293) (lf 5704884293)) (node (lf 138554572898476) (lf 738668407033200654) (lf 138554572898476) (lf 138554572898476)) (node (lf 3252619) (lf 1107975676205776932) (lf 3252619) (lf 3252619))) (node (node (lf 846773498580074636) (lf 7895918118056491204636) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556295) (lf 141303753916490) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827377979451) (lf 1071941381091704852) (lf 69827377979451) (lf 69827377979451)) (node (lf 900809545872900120) (lf 945864778902454310) (lf 900809545872900120) (lf 900809545872900120)))))))
set_option maxRecDepth 524288 in
private def p36566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166a8c6d18d069d47460c98115015a473e351878b0d0d47368e591cd21eb031c87a51cda39a199c331897f1302002a37cc7ad0df1473629f836d06ce003409351cb86da0d9c29f8122a2bf457c0b051c9857617d408a91c78f1e47163b386a697df2bd41d68bee97bb03ec0924a098b8a282255fcbdd17660d9c1ac8b6b05362afa8e1c53b015219cc3b151c1a37a1d72344c6a30f161d82339c6730d1146fe3b791bd8f5a1ad28ddc1150d5a058a8dcc6eb0efb1e5c3be51b78cca198c2f585ed0baa120413f91b584b646ce22791afa2160952603c663180d46ae33185eca1f7198c1b3835905360a74603c4ab0bd52f8636386ef04a906ce0cf81b297a727b42f189e8976b19943318ae50bc62b5a564cbe121f62ed2563c6670abd2b161e9838e957f0a240f74aab8cb21e1c2fc4a958a820db41b5803701892a0614e8a13851607ba173ca8105ce1994333857f142606a42ac4a818cca198c5648acb152a26bc2e2919d180e2f4c331836b06b2087c5d9820f1501284e3328667235615fa4d7c6650ba91ab635687a10d410b9e3318ac90cca2b2c17385c5235e2a52173c6650cce15fc02b8663158e19642a0836b06b215dc8ce856305ce284c03289af032a08f421985ab0ef219d434580a900f6088c20c8a8101022afa173c6630cca2b2c32c836106b2064428983010c5e1e9c33a86b302c204a417384fd155604c456251b18ce61dd28d7c6650cce15fc0fd836706c216fc13e51ad89961e928d5c36b06c207fa8d4c6670ab200e42ab51a78f1a1c9e3bb8726973b004c00546d58cee1b52589c66506ce0d842ed8393002e09ca553c1a904f92a961c1847e9543154c0e54a8f8bf216fc23f4a71847a10cc0564a5f847a10cc2d54a0985f618ba3d2c3010a2617e431787718f0e1c563d0879e88d7170c261850b0bf211ac3a587868dbb1d6c38a45c18cee1aa20f7c36103de0d9c3328b9d04e617520f7c663154e199455485c103dd1b6e33386650a8215642ab81a922ea15fa0f7ca090342198c3338aa50cca2aa432c805703f629c411b82ff03de1b6c36e866f0ce61dc43d2862f0a5e16aa504ca8f0cc6199c5528665155219642a0836d06c205b45048513060218bc3cf866f0ee22c4c2e990f122ea15fc55081a90856297c8d1c23b0b552a3e3318aa70cca2aa454785d50b8a468c58951a598122f4c16a8bdca347015c3318aa70cce2a943328aa90cb214fc5ce81a103f629c42bf823705fe07bc1f986dd08fe19cc55187a50b86142c3174b9d8cc62a9c3328aa906ce0d8413e8a8f0b8a2e745a6826517b92c4e589804717a546861b6836102d9467e16a910ca33b199c33285610aed466e0bd814c8f27009c36186798f2619e2894c6650cc6186c27a90f48d971b2c894839aa3330a243345197894e0e9a8cac0cb0015464e2748450a323198c2a2518f848e06a40ec518d8ce21c221d3c373074d45e621e9178a317457c0b141418282002a8c4c30d230f06640b4515b8a76456c23651858a7644e48aa875ca3070dd42575161869e458438447ab8f561eb43ce518183320c1c196836ea2ff116c27c517d86c645ee1a9821ca2f30e0c1ec517789a611ea8bac38307e945ce383834ea2d710dc8b58544a2e30dc41c85157a2ae0d3a8b7c19f03b145b61b88392a2d70eec20b516986e6002a8b3c2891c55459632d865f13d9458e16a8258a20f19dc3b44697a20e1a5a8b0c5f70ce319c43c4515f8a761ab43d0875ea2bb1e8436d515b8ebe1d2e3d0874a8ecb19d43b2853aa2b33ec42448fc28dbf143c0f783eb0dbe1cde3b38736a2af1c148aac7ad0f553f163cb86968deb3f142758fbc84db09b41a786f50f421c1a8a9c2d7204d45462b1857c9607158c2bd4b01848e0c2c0d48b0316020dba8a7c247061606a40ff514d8336049429f836e8def09b4357878b0ded452e1858274a2930c2c123836e823f066c08f4183832e060a8a3c5630a9945165de8bbb06dd2ea65d38ba906dd450e19682e2a283114c88ed11d0d2d04960cd8124a27f0dc42a646c5a23a1b1288fc489223e0e6a323c65b0a3e191a37dc7ad0df544f632485f087430dcc1d0513b8cb6148c32351398cb6191a89bc7a10d5944d633085a9069e1dd43bb870a8f331d0c34cc77f0f3119ae34c866b0d8e06ea3a6c7ad0e991ce63d68738a2671b1c898c76d0d312c861078213164144be89283988e3f1d6c38f512d8d821b0a336c66d0d9544ae365839d225319b439046698cd206f2880c28b2202446a893c6670aae15641d481bf073206e4892c71f0eb61b22891c719073944861ce911f88a61c6638c911d8f2e1d02397c77f0e5d446e1458258a2331c4c39f468f8f261a3a88bc257222b442c22847478eb61d1a889c36106b20b8a3a2c76d0e8944461de8556a21f06fc0dd510d88a60964885c7470eb61bc2884c28b21f5441e3cb86eaa20b00540055103837619a636286690dd60962880c1bd21ff439c37550fd84aa1bac33486c5037543ee1448b708d831e4c36050f984ce095a377c76d0ddd43de0578096a1eb43d45bb8051179143d6027805317011cb6876872c8e271e4c38950f38cc612942f550f18cce155a877c1bf0ab143b63cb87188db31dfc36c50eb894e117a874c6d721cf1e5c36250e587fe0e725b4cb69041e2d72871c20f03794386217823b0b51) (ReplayFast.packedGroup 6 0xefe0ec8706835706ac55442e78cca0d9c1b082e700160e2400b82730bb50b9e1b38361033e09cc4d740a38146028417386650ba60e0c87842e78a820fd20d5c6650cc62ed433b8ad68147028c2df83730cca198c32c853f06da0dac1b3836103fe067c0b681ab0016031c06589eb02461dc44e089ed13de144c180862f0f3e19bc3c382e703de46ac15784b113d21afc25e85f485cf198c1b6836706e6028c1b0836b03fe14fc0cf81ab0016031c091816d13d61dc44e081910cca27bc2898301025216fc32c862f0f4e19d43598161019615041df80190a9a03142b6899500ba0b9a4f5c0a306e60d841b581ff033e06ac00580cb018e19941b3835916be2d9c50d8b5f04fe46ac8848b568ee304241b0836b03fe0dcc051819f0356002c06380cb13d60db40b685bf0cca198c32c853f02160efc0f791ab01ca12c456b8ad50ee228621dfc36106d607fc0d586650a7e0d9c1ac829f0baa174c8a7846108f20efc57991b715d927ae332836706b22cfc59a8b4713d6286e0f7829f236e282e23085d293d709fc14691ab169d27960c982bb099604448e385f89363144c180862f02be26063d387670d651dc615d91ac8e0f199c2ac43bf877e010235fc66317a506ae0d589ae8cef03945b840a3a226028a30fc3730a99028e21680a30cca198c30f40a38cc6028c55a836106da05ac33b853f06ce0d6435f8b85170213a45c186190246061c5aa89e514ae038407181ef17ee2ac235fc663156a0db41ac812f14ae061c30c86bf180a13ac60046bf89da2c440ab8b468c330dcc06490ea8147028c30c82d705b22ef233bc6650cc6287c50d8a0b0c02028c30ccbd705a62f8a216c6650cc613f42b1861c81eb19dc35f40a396ee2e1416a8b78813f199c331836d06c22a2c04f816d1439027e54586630cce15041b6836b06ce0d841ac809f01be03d4062914d136227ac05182e700ba2ba40858afa8147198c3338ae106d60d641b08367013e037c07a914d13d615041b68a8b018a26c43328ae3014610b42e185c5159e2a648ba8abb158e0074574805b154e29e2216c6630cce2b841b5835906c20d9c04f80df01ea45344f582bb0996199457186590f49028e2a08a8b07ea198c3338ae106d60d641b08367013e037c07a914d13d60aec265836d018a26c43328ae30602144c0c886590a7e16fc5f7862f0f3e19bc3af87870bea17742588ad3091612345888af3014614ea07ac6650cc6199c5718ae10cb210b44f584cb057603d42df87a481eb1994331866715c6144c180801901ea10b44f58ae109960aec29580cf15320d9c1b082768a57064429540f5813e037c333866306da0d64094818714b204b40978ab715b613f430c80f48dbf130c0c882bb01a214ae08a86ad02bd10b604f80df239503d6331866712fe26042a640f18602144c31587710be9028633386650afd027e04f866f0f3e1994331866715c60c042898ae10cb20d9c1b08a090c5e2a642df8276813f1994331866715c60c040c88a8b15c219642a0853f06da0dac3508787013e2a6405089eb09960aec0898111003203440628acf1362006c00e8a61157603c40d081a914f2016c547823506ee0e0c173842d0dbd03c632c836706c214aa050c53f06da0d9c0918a8b0cc6199c2a0836d06d602844d880c5006600d42af40a18cc6199c57080a115a603d415c80f114c103d63318667013e2a640508ad30cc6199c32c878715c212f429f836d06ce0d8409380f5001e14ae13e85bf0bf103d61b386630cce2b8425e897f130219641b0800b239a09dc2df85f481e30db41b3853f024e198c3338ae1097a1d7c3328ae30a2606444bf89810cb200e40188abb086214ec2908a5901e2002a050c6630cce1c1c3328ae306020644570865901f203d407d8a5903de0abc191834f0cc6199c29f836d06ce049c050852b13622aae019855e8a57199c331897f130208e45308031001502863338663006a00e44d8823914c1027e38386b70d421994331866715c60c040c88a8b15c219642a0836d06d60ad48dd89eb155614ac25e84c715a62aec8e580f901f629640f78323069e05e403d80c11362028433386630a7e0d9c1a28239013e29840bc803914b203e409240a18cc6199c5708aab098e2aec25e8ad30a561a848dd89eb056a1c1c35b866515c60c040c88a8b0cb22bf407c80fb14b207bc191834f02f208e40508a6100722ba2555c6630cce2b8415a866515c6171455551cd8cc6199c57080f501e62b4c2f181eea3770ad40c884cb019e0442368c7770da143d60c991ba97ef129414f4bef8cca11cc2e94b69818e002a384c34f02261c24351c78b0d452d8e5f78bf696bb1c241a74abf86da0d8409d81689517199c331897f13022d7454590f500152a2e5ae86630cce47344f5897f13020d9c1b08a8b00162afc13b86670cca198c29f836706b20a6c2e981ef01ca2b4c22b91ab09612afe33386650cc62a642ea86650cc6199c5718ae10b8a2afa5aec66706d60d9c009800d03b21562545ca8b16c52c5e1e4855695172d5c333866316ba475458b91db15162da4209859ea3b72d5c5ae91d5162e198c333836b06b2087c8ecc41323ad4756333866306d60d6403d820d043a2a2a5b1d1d506b20dac10f820116ae2d8c3338663224e0fdc8ebc5610b3147565ab86630cce2a2c5b491d38ac2)) (q (ReplayFast.packedGroup 6 0x16c0b141a98cba142c2e6862e82d3099c1358e42814314ec3448110813b1344091406b84fa0274035807b0cca198c4c38989013e0db41b081a9003202bc00589b30142065411e84330156287c341816902822afc0a187ad02522ae452d8adf0d6a0c7428d8176835306ac1b383610cc6199429f822508fe2b4457281a90cc619941b683670a7e049c4f781ab044a11fc568809d130e26241b08af5169a03440858a1f16d62da40b4409d844a0034009809c84fb199433191a1143e028611281ab0cca198c29f836706c211fc568827d01aa028213ec6650cc606ac29f822508fe2b44572836706c206a45a64225844a06ac332866315ca0db42a0853f06d60d9c1b08011002a005c0b680c504fa049c50f89b3153627bc0678b4d15d6172400e8ad1070e2af2112c6650cc6261c4c4822500150a7e36581ba844b0e0c0d586650cc62b941b6853f06ce0d848788b4d07a6049c4f7829f04490e0e332866306da14fc1b390f107a6049c4f7829f15a203441cf8a1e853f06ac29f847b08ae0324337406d83fe0fd42bf406b80da01ac87883c9077a02760d586650cc60db429f836706c209f409383e708fe2a6c4f78b4d01a62b4203cc3bd21e101b603586650cc6199c1b6854106d601b44d98b17018501b6035806d079201b4007809b03a600fa036c06b035619943318ae50a7e0d9c1b0806d00ae004c03c8abd013a2d341de847f044b2b440d4c5c9014309dc54d409d8cca198c02b8079157a0db41b3853f024e27bc03581ab073e287c0688ad1077a11fa03cc6630cca0db41b3853f024e27bc0d58ae5013e00742cf8af509c62baa036c6630cca0db41b3853f024e27bc0d081ab06c205b40368a1f01a2033c5688a9b08fe01e402d8a7b03521c1a03cc3770cca198c572809f06ce0d64574859f00362af4531838316020282035c6650cc60db42a0853f06d60d9c1b0829f018626cc035812702da27bc50f806d01a22b448789179233a0892036cafb15d6027458a406b853e1994331898713120db41ac806b14b6062c0c4806d16d101ae332866300d6287c02b854106d60db414f80c313662b9404f853f06ce049c4f7806d09ce0ddc2cf8abd0cb2006c5318079162a01fc20b8acc8cb30a7c33186650a820dac1b680c3136601ac50f84e70a7e027c572805706ce049c4f783770b3e2af4036866715d601e42ac459f899610cc11e8195003a02b41db868d0a6b1c4439544e78cc619941b683670a7e049c4f781ab0a820f6423f8abd15a200740688aea80db06ac33286630a8214fc00a801307b20f9c5b18abc80d7199433189871312139c005806d00d614d453d44e78cca198c2738abd0a820dac1b6829f018626cc00081ab0cca198c4c3898906da14fc1b38361024e05a44f78b690196050c00e847b095e2b7c5798ad1089a2b5a273c29f0a7e15041ec8015073e198c332836d130e26241b3836106b2049c0b489ef16d2062c59a8a5b01c20a6c554439f83561994331898713120db429f836706c2049c0b489ef0016032c8bb827715a2034c54d407983561994331836706c2287c06880cf15a22a6c1c1827d035201e214fc6650cc62b94878829f21e2139c1e9839f0cc6199433a87750eee1e3457286590b3e298c01c81d313de132c1f385f88ceb027c32c85aa8b3f06fc38345358cca199c0f2857e8a5f034428690f4873f00640d586650cc62b9404f836d0a8214fc1b585350a5e10cc21589b31596030401b803500d2019c02b8a6313de29ec50f82b905fa43d4068839e89cf027c3328663047608f453180371365138e0d586650cc614fc1bb8469073d08962a0836b06b208921f3c1ab0cca198c572853f06ce0d8413e847f15361724568439f88fe2b42112c41b044a19943318acd013e2a342c386650cc62b343338a8d0b3e020459843938ef20e163b3868a85cf08f421980a8835716fc332866315ca199c32c90f105ce06ac4f782bb099617e43c4878b0ee60e1454a8558870b027c33286630cb2297c4d941aba35206aa173c1ab0cca198c17391a913dd0b9e02b81ab003216fc332866315ca027c32c81930576132c2fc87890f161a1c1738a7113650b9e0d590f10cce00dc2ac41ab8b7e19943318ae50cb20db42a0853f06ce0d8409389ef21e206ac06f89e505ce26bc1ec80a3070a004c13943858cc619944f7898713120db429f836116d205a450f80d115a211e4064800a85cf19943318ae506da0d9c29f812713de132c15d85bf0cb217e43c787670d4e064c0d580df022643c43c4878b0ec21e1c3d08733131215041b5836106ee2fbc1c282e707062b2c1c9816d018a287c4d991bb00362a6c531914f01410e4e04f842b0cca198c4c389890cb20db41b0805716d205a450f85110a760f9c27c8adf09c6139c5c142e78cca198c4c490f1070a19642df836d06ce14fc09389ef15ca06ac06f89e506c22b441c980d1143e05a406382e6870b0e141c38b12835743c4332866315ca16fc1b683670a7e049c4f782bb0cb2132c2fc87890f161dcc33a870703560e7c566809f084a26bc33286630cb20d9c1b08273035229ec11b85aa8357198c332836d06ce14fc09381ab13dd19d687886650cc60db41b3853f024e27bc2a083d917de14fc257866f8cc606ae2f586650cc60d9c1ac81aa853f0ae415d8a63007227ba0d5c29f0355) (q (ReplayFast.packedGroup 6 0x14fc2bf85790a8e158c60086b503d62c3c1f983d9176243dc006820f0ece26ba35ac6670cc61ad2534cbc90cce15642ab86650a8214fc0e983d914e615fc1f98a6894e707ec534c047161d1ec68d887b0935f19945428663150e22b42fe8a83135e002a3d2c5630f4901b633386650a820dac1b0806c8d6b29cc35a8a6894e71aa4333866314e6161453a473b8e761ec2602c6670cc6474a5fbc5970cad2fd600b838e97df0cec0c44be380720b1c0934bd389ea032c22e4bbd866a2ed6160829c9757090c0624b85820e04045c1c4d1024d2e0638a917296f302040554b77841a19a25b8c33105c52dae230845a96cf15942a64b6386ea1e925afc4f50196117a5abc28d04b12d561498d5a950307945404b4f86060b8a5a6c37523292d1e27a8622967f0a2c12a4b3588c638a2598c2c5162b13540914b1384b606ca363c76d0d8d2c466d883ad184d2c0633885f895fb122c14980ee95f7121c1cd4af58026074c1e48a8a95e7455c3224aed84a2025a575c1d104de06ca574c48107492b96006800a956b0f4c55a4ae3894e465c1d28437074a0f142a24ae188b612642a24adf8c3a0ce432b4adb881a2b661e083a295af27b48b842a591e60a86152835305412b56169911a95a70ef41c74ad188e645b2567c28b18951c9e1db87270ebd2b3600a801118352b2e00a838e959311cc22d800122d92b1e0588070958b43b48724abf8c76179a55ec565227d2aee121821e95730aec38743b987720e8a55bc3bd07452ad6008917095670a4c0de4ab19f8a03ba554c6bd069d2a9e33887ae85231af437f428585220a143874a9b8e761d7a54cc3bd07492a5614e8a8f8582040a546c46122e126ce4d98644951702bc01f4a81837e06c253dc38f22da0ea42308a79873629c638c844e94cf11842274a6582f6024a52fc2df14bd298e12a80d3089d298622080c294bf0b841b74a09862a05b24f2c7870e2a18aa4d9c7650f6526c600b916c8f430dcc0cf87a08f5b005c0da47a5833e153234bc2550d2e03b23d0c01316d11e5e2d491b10ebd14d626485348f1706448c546b388621aca078c65d01e11dde32e87a48ed3197c8e447678b0226ca297c4c50a5d1b7e28686de8ec706444d8446b8cba11aa3b0c65f13c908960c9822489c71974271475b8cbe28223acc2c322911c4615f829a8bf3197c2fc45f78cbe17da2f9c65f0be505860c8816082bf06440af415b8322056a0aec19102b9058e0c881628c87196c32146458cb61912320c65b0c8102960ca80a4814f065405345f58cbe17d2314c65d0c5102b60ca80ac8153065405445a78cc2169a2d2c6610b4916ae33085aa822b064c08a410f8326043a088c1930221044e0c981128c571974315462f8cba18ba313c65d0c4d18b632e862c8e031c4438046e78e221b9a394c7670eb11c0e3b387288d7b1d9c35e46f38e061bca34ec7030d391a5638186948cff1c0c33f469b8eb61a6a349c75b0d2519f63ad867c8e771ddc39d47358eee1cd2371c7770dc51d3e3c5874e8e4b1e2c39240558f4201523abc7a10ead1bf63d086fc8eab1eb43aa467b8f2e19ea29dc7690a751d7e3b1853a8ebb1d8429d470d8ebe14ea385c75d0a750d3e386834e8d031c2c1a740558d020152346c371220905d60c7817482ef063c0bb4173831e05ca055c195015505e60c781788d1710bc3464675833219d2273c66509cd167e0ce868a833706742cf409d833602721c8c017072106a617d81a885cf0654173427d8a0e09f252dc66114bd2966161918e818b067406240bf833a02fa061c19d01850e3e1b8838e8183067406041678332059a0b5c19902d5062e0cb818a830f065c0c3438d86e20e3222dc37508b511661ba845894af1984870438b86e20e2a1d2c37307490e8e1b983a288bb0dd422e445f86ea117a093c19b024d04860cd81208247066c09146578cc6195a0d8c19f036106b60cf81ac835f067c0d741b5833e06d20c2c197030906260cb81888cab198c32a46538cc6194a328c6630ca118e633286388d0f067434343e786e20f9a1cfc19b073d1b3e3c586ce8e1f0d3c29d91070e1d1c16382834e943f0d3c388870e943b05ec04a4a1b88260e9a50cc0af00e927be0578092844f121c2749120844308841aa82268dc31eb437049ed87520e6a4d9c9b307fe2caa4f5c2010e6527a62768450938309fc240872a8f0313b422947518e761ddc3a8476d8eda1e024d9c9c113662fd24e0c403080e2fca4d9c40117f926be27e80cb09ed027e3338665013e2b642ff8ab28eff44bc0de476b8efe1daa4cac995172926264c48b86932b154c5f349898aa62eb23bac77516ae2b241468baa8f3f031c0bd81068f13031c0bd81528eeb2b24145829316bd1dc65ea836b06b20d9c1b08ba9150245122c5c63d0b151cce0bd80988e5744ac0de46bf89020e7235aca670b062992354c5890b0e027a29ac115076a14d435446b3803a08d402d91d08d4f0c440b6468d8cc2468a345c24901811a2687481e28d0f111c12880c28cef10d420b4675801a059a337c43d0a8916a633085a88cb3066c07c818a8b3f111406044e78ba218e20b6c19902d9138e180862c88af46f434f43e780222b121cfc0fb058202721c3c4cf086e15121c1c5610b410db629d91c102f109f60c882f30262057a112c4bf01c604420d5c19105fa) (ReplayFast.packedGroup 6 0x9ca5e4c313047e07fa5e0c5630c6218825cbc00123352e2e1c8843d17912dce237917096871194228439186e20e423ccc4510f32182a59ec31d05ba0a440bb4b0d89b62c3422584f9160a06640ce8b3d002a0fcc0394b3d833a065c0cc8b7300e20004009814b05962cf40298bdb172e2fa48ab8b42967b2f045c58bbb22ae2cf25b9c1fb16e5457e10f8092a2af09942329116a29b19242cc5149891644328a2c3a917f306fc2ae4b29833a065c04a4b1f9652014c0268b1e96532f1c0258b2896e745140299148961b065c0cc835f06ae2dd45b98053161a2f325b9c19703320d7c1ab8bf9161b032c4ca8b72960b2c34582514997d2154c5cb51459782154c5c54b7f84ca095a5bacb75178e013c5bf4b7580a2014c5ba512986be0d5c1724b0d80a6011c5864b05960a01245e351278a4e0cac0bb5115860218aa889c3f701292f5e21d8bd6a213004c0fd81b48ccf0eb4333510782f6031c1b5510587920e8a87dc2bd036543ce020803b099e111417550f1848209142ac50eb847a10cc2d450e986e6163c21c8414a1c30cec2c886569b670aec2658113239e02aa625c37506e6105c29e84ac984f0dd41b984cf0959306e1b98437082d302615d85f4980f134c26683a483ef07e40f982e883e307c40fb82e8980b0ce4600c5e90cad139e18784e697ff18c430e4bfd8912113a5eccbd917fa100c203907097fb41f4200907297ef0cfc0c44bf3867219525f8c2c5035d2f9e2e28ed897b336dc6d983ff1b692f5e121808f01812f5630b865297a30cf45fb4bcf8672194a5e4c2eb099e13341c84bc5836a0b0c0d841cf801e073c0d94bb783620c2c0d94bb389d2114a5d8c435083100a60858028975b133c3374ba3860e05148c34b99866e03fc0c54b95848e0c1417446958d2a1d225c3c48922412dce172814a96a303bc1ce869d8d3a1c82595c6490bd52c861988147030d198e057800d0cc601cc58ec311230d2c5e06484a908b52c4e06784bf02212c3e18c82a922e52c1e15a85c50be92bde19c85e90ca52bc612880c495c7133c26b810495c300340b64add89560e9a565c3cf0ab92a261f98aca950f16b42ab4a858b5a2a04541c33d0b312a062d6859c94ff01dc0398249018529d62d6857a94d33b542318ece804f009c5714a5f804e2b8252dc02714bd19be013866e870f009c1c34759804e1d622a2c02723010dbe013916a85d7009c2a242e9804e0dba13dc2e906a20baa13cc27b06b609e250cc00d02321dc2509ca8103c52776204817701ea1cf24d7c32b0c89265606584f50299262622a84f88eeb152430d81470c391dc6057803c8ecf058417386b18ce61ac2383c2bb099617dc36dc5a923621e3235ac01703611aa613f829e8ccf123c149829e8ccb461c0394663801a28622a0c16f0402026229fc48107350dae0b6814a86c3064417e806122bd0d660ba80f50a7501e6008838e80db0a2c3954027804e08041b5835900da01e410f836107ee14fc53486a88a7f009c1b5806d00f20d6410f836107ee08045d8912717e501b601382010cce150429f836b06b215642ab806d07b2087c0e9836107ee198c2a98b87224e2e52331cbe7224e2eb21dfc3f70e550d9e22a84f686c3199c33191d683df06fc58941498ac21532036c0270cce198c1b58359043e476410e406b87c60e2a013c36b06ce07bc1df86630cca01ac2b1861d0c360d8427c8147150607bc0368989004e0dcc60286670a8200340a485770af201a404984190ece22b4216c8c70b0622f21b0c06b0ac644a20a4c149001501ae0358a8317e207bc2a98ba283df01ac0138373033e15342b18bd715062fc44c486650a7e0d841ac854f1812174c2ea90f10e0e074c1728b5108f21b6c2168be3176e43ec57b90f316e61dd4107810b13b901ae602806b0d69028e38a870c813f296c1c982e680c7052c031809280d717ec051806b132a1dc2035c35906c20d9c1b580a3228a2f242fd82e5004e199433190f3235617ac27b8bcf04fe1204274809f221a114c3a486f304aa096c0f7806b150907be2c28a748147028c0f7805317fd07be013836706b246ac603829a81472a0c2fd836106b20b942ee863d014629fc2a78a128147009c33285d321f607bc3ba80a3085a26bc013442d8a7e1e84216861908f129fe31e85fb06c20d641728663234a29fc1078bb2950b17548d24a13975a0d9c1ac829d14262f62541c079004d29d62ff8a8894e717f407849af8e0e199c1b58367162e07623b3c36b06ce0d841ac8b210ece2ea24cacbd70c7a2f52035c66300d62b742e285c3222a0952013c0271313301435acbfd00a62f42013c6b5004e26244ca820f00922c1a4cac36b06ce0d841ac89ae93132654013898914d30dac1b3836106b2449c4d7c05317512656354802693130ffc35447678422083c58e46b58cce15642ab8541180a105435a81d321ee0f4c4c48b210ece26524c4c6670aae156435a83d303a6262235ac6670cca150429f836b06ce0f640ec83f303f615fa354c0531789009e3338559037e155c1d48541180a10541b5836117e62f2453486b503fe26bc3548211165643dc04b8af10136009c1cc867f8cfe1c824d7c36114d20dac35a81ff17e61504602841517621d9e333855906d60d9c89381d921ee1d9a35aca6917322f245f986670aae150460284150cca)))) (q (q (ReplayFast.packedGroup 6 0x1c0a7854ca60f35440258e3a829f053c2b184ab260d4c260279056a60f15845f953038a9e3d82980cf6500a63cea53ec0531be9053e0a78ef100a63b120a7cb5325e64c049819307029e4a4c0298e98829f4a6c232814f0012001c0a4837726123bcc96f820f05aa19a413f85ed0caa0cf4199847914f94c2694d8465000213a45a1873f0e921a3c3798053009201346738d5903f6442412d80dd04aa055413f8071016646442f65307a4fe4c160299290a6073be40298ecca6034bcc97c84ab0012001c0a485ef0bd60a6432a52ffa5f2031c97ecf2125f7014c78d52f99d624bde0298ea896a704a4066414f86ae0d7c0cc819716a60b9427b814ea5eb13ac80852f38012001c8a352f1a31a17d2362c6c503754bbe754828d1fbd4bb63798b3ea57f0a3495f52eb85120a3480b52e980a63c3a973ce37019637d2972c3c50aad4b8e73484131a9907be3a0874921ce1bcc0dd81ef167d3c5e78b80c71d4d4b863b691aca5bf3b0c0638f30a5bb3bcc0638f5ea5b7122c91e8b56a5b3014c0268d8a998f01340248cc6a5af3c2c0638e98a5ab3cd40638ec6a5a705e4968c0f50f694b3e0dd81ef04a94b360e983c90ab9483614591ac95eb413c5b3804b008e431c6e68d3905aa286c57a8259090232b4375810b24194b2e23c85d6a593483c1e492aaa58f0b5479452c5852606ea961c3330cad4b0679980c71d89369e029804d1b4d4aae9558770a57f3a4c1448f26a577189495d52bd85a60b5c7c952bb84b617627d7c2691f5d4ae619e85970ca94ade1498e4ca34f17dc8d383b4a56b0fc417552b388d238da958c051009e40aa957c051009e414a956c40f05d54aae268925699e7011c67952a9808e3492953c6550bd94a963a38782a547127c1e3c3c707494a8616b904ca53f083c334529d851a46b294dc3c5093e0e9294cc4f90c454a5e76980c71e814a5619881869e1f3af40638f2a951700046928c95151636d2741cf0f019603247414f0f9e26031c7514e9d9d3a031c78752939d42031c78852919bc6031c6fa528fa186032c7af4ab195620962946cfb501963c42945c6e1042d4a2694480cb01923a32944cf5d018e3bc2943c74b250b471c08952839cce032c6fd52818ce21d2a93fcdfb018e37aa35fc3f70d7d49f63248622a4f7493438c8bfca4f31a3c37452778076066c020526d88ca49b2394c7290f4d17062e087a8a4eb09946705273839249c636a877aa4df099c1328e3aa4db118c71d526b89a613543b85269857a09ca837d0431ea60b4c8374ab195621baa933c0af0075499605780708a5f0bcc297526385160a7a930c4a31655497e08480daa4bb0eb41cc525b8e8244347e2813301dd1e6e379879aa4b307143825257815e00043b891f3a3e600fa92ad24b0075494e12182e8a4a312241ce51238912448c5fe524f8676061a926c4890735492e08f812309ae00fa924c4cd08f1491e8c38070a48b014c0288d6ca487129c1d24a6180e2298403b5233861a0c2c919835d061a0c2c0618070a483133423f523f860609d291ed10b089d48ee1f880bb00e948e61ea803ea46f0cf42f6523586120b8a919c077088201c2918c32d05d148be1d6839aa45b2c7403a522b860e461a914c53d08fd489e19d85a0a44b35cc6bb83ff1ae1356e6ad8d5905a6354a911c5b10b31488623f845a93bf04844ef521f8676062a6a5cd4b1aa209946dc521d8932486e1e283a4a4330cf432a521781ea1e420fec1fd03ea0ba290ac63b0bd9352e133826b1a95484e32485ec97e717ac5f985eea4230f1425083a4a41f0f241d2520d9f8a03b2905c3df08a1482625583a4a40f1c641cc520585ae13b4886520384ce480616b84ed222d47fe26883a0a3fb091410e4ab983262ae28c7c193231d1c260c987088f2f06543cb5161832645821b0c51106c114d60c98534a3bb0c648ee4b8b86e22e2a587c2ef161d1ace26486b28ed3064c3b451ed886a47b28e0c23d2381476e11891daa1f70afc87d51fb801a2da2589c2b316251dc600687708ec719743b1474b89961d2a88ac513222945362b2914c96e70f3c5b94c09899630228fcc56115012a162b08a8489c7144c2714711866a1c428bac33722e947de19f8652a3eb0cfc0c54af1888e2bc25eac33317a92f8e26b8be2a3e70b1c09151f1887603028f7c5ad0ab147b621b838ea3d711cc22d91e9800245c28f3c35506c60a6a8e0c43301520e4c8e051e5891e0e6a8f1c4c70bed478611f821ca3bf004c0fd81b0a3bb0bbc1548680a3b7161c2d451d98482475619a821c8df30d8c1ae8272852b044c14a86f90d3d1d2e15d85f688db0454236874b0d41474e35181128e13132c15d8708a39f052432a51cd85a60a2c47247018e021ea28e5c5610b5a166a8e4c4a508bd470611e85a8a36f26040b04797847a10cc3cb4ab989962ae28d6c63d0bcd46ae0cb8199029e2dd2358c6b1015946a60e981b0a34b0acc2974a7194e20e72036c48700d9468e1008092a2c30aec2659160935f149c4d751a193ca17e28cec5bf0bf1466e3ae874f092546563398680a31f03841568aa902f13e9e8c78e1708ca3e9a8c7c46308ce38324fbc191032a063c4cb803513ed462e162918189aa049a5cfcbdf04ce2e7a8bcc65316ce195a8bac0ff030d45ce12480c4a2d711d41755157874a10dc1d34be98616) (ReplayFast.packedGroup 6 0x4c6e9938009000e4c6c0a48e49266e391298dd327265e1bc494882d504b20a2498d53398cb619743035291a64e1e6494893310ac238e471a933789d20ffc5c3533585124b3a998c009000e1532997c71f0e8e49341be8bfca64f4c9c30680531cb94c9e3068e328f33013c3cc920380a2415a3ccd2b1009e13b416b9203264e1194900879904b618942ea532780a238d2901c04f2406153c7c78e3b08ca4804022932ea4074c3c9018e3aa2930a348a4531983a6477a976c4eb20ad4bae27690b6a5d3014485a460d88961832972c6310aed181631e86049e73122c79c52e38aa63e72944c04f00a63d92361c56321051836090928920564a24996860d0242154c7228465008e41f47cc8d251fce4b348ef9109041e32540df825b02161b0c0dc52898242014c30680091c5e11942a98f83259a1e946409035021613a45a1873f0d1e036c024825b2212344279cc29322f13c5e2748b428c1b0484306902b009e048494b860d8242014497441ef8f361832090c1ef25124c9c78b812103de4a2479c92eb16a64b0668c928f8092413a944d2891e2e07bc79c80df019a04a4029928f263e4bcc86352899e72037c0f7812100a6012c6e685ad14364b942584f3983de3ce49938f17024207bc79c905b05164b04979905d05ae446c37590e7008a06ec9908d189e73013c0f7805325113c5e0f78e199fb2014c8044b53a212477c56ac25b037e43f20f7ce1908ca3ce40f7812115aa037c06681291c36154c5a94e1b8512122c22787410e923f14873877d0de62bf40768ab30376179c59f8b57031e0c740868083045a196c893826115512d4e9718f9095ab154c78b8b5300a2386c3788ad522360b5c9764e1b88ca1d1c4f48e1a9e2f3e440278f16a5ef122c97b5315857e0a72982c33f0cad4bde34d874715fa04d422952ed8012001c8a38f92a21f0a3424592049e7307bc090910f1c324b5c23285531efe122c227874925e61bcc79c8f80a5cf35fc0268f88a5c7014c7dd52d78aa63dca8dcc5531efd386e9798fbc9c33443c0f781210aa63864704828d09164cb470a92f31c360b548d691b916ad443e0f7910ea527014c949510fa21e154c964c04f251b01447c4510f8aa62d4e949805325ad1a5e0f2857a8d2b443c0d941ef8d2a0484000869705124a3423281ef16a64b3465990550216011c9648d3e96a7000434a8697251a11940f782890242014c5a9810b0092347c964d2e7221107be24581ef089d4a3634a869702424a3473680091c6a1e9473782d5263e012c8808e6925c64a9610091f8a51b1a5c34a812100120004946848b03de114c02984e90f4a38fa0f7c28903dd4a360298e3ca2f313a48d692a508a51a5e34a812100121a5c807848b1fae388c232844f0e921e9437990111e730b545ab4aad821603b234bd31908ca048434a8697051a122c22787490de6095412d910913b7014c0248d048d2f014c7ef469593b61a5c232812100122ab434a804f20aa1e9482b82d713d2442c88d469580124b7c79c80c71ec60a2c3d28f6500964c5c6b986951ebd3ce60048ef705161e9477c804b05aa4c5c6af91011de6080420991f8955b11941bb80091d623f5c36280c705a648443d2901109fe09ec27684791559276e02889da96a74b346474af58aaa15fa4edc697024200244ed8af516a6031c02987a51e7601242748cef168644243a4825b25d92d4e145800900a61e9476684e900922d0c673874123be439c8874af593be031c4f1c0531e71277e0298eca93b74bdc06392fa8d8b3c840638eb08d2f1a5c93f804f1c691a5e02893048d2b002400385610b5a104c54291790b31053e765804b1ac904860a780df019a04a409086950d2e154c94646978d2a048402993268d2b04840a78b530012001c34a92f3218e413c8048289263e2bd4861469582424bcc0298fd9265a4c540a7828916a60ddc94d92cd259632245f9810b0902096c34b4121829e4bcc09086950aa63ef47bb932d1f6e4c7c7c446958aa6053c06f92f302424cb4029804d00921a546bf8cf92592319a34ad29b16a611940a7837702161a5423e82790d8a09a47c746c581be006408589de82434bcc0a78b5302421b1499692cd18f232d4657931f190d1b160298049259a31cc1448c91182a13a436291de82434bcc5a98465029e037c1bb801902164cc4996929b0d2a048423e93350002011c99b81fb22122f144ed827703be0c0c4f153379a76342c98f8d40a66b153c8295333808e3332998c14f16a6042c0298049265a1a54232932f01b61a4c37882550a9e0a247ee532f84b609a48848d1c8d2b4a6c5a9846506ee4b2c5f9825b0902036c34a844ea65b00240038148a5cf096c973532ba4f20952361c0db0d1e1b0a362cb43037e1b12973c25524f2036a5a9c14f01be2d4c97353298aa63ed2993c5531f154c562a79058a5cf4c54973931500a64a0a992c2c702494c560038009262a1532991ce3b00a639aa98ac55326294c7e144931694cf12045335315a62a4c7c70880531c114c7e2fd814f0ac24c6c144931f262e38d4274828917e6120422987410092439c66b81bb264306fc8ef531f9cd24c760298e38a637388c98cc0531c394c5e16a929ea62b158c989ce6f00a638fa0a7c553029d4c463a68496a407118c901530f84ca4c362329200a617014c799414f8012)) (q (ReplayFast.packedGroup 6 0x6ce5468bfc81af09fc5dc936101ae13945ac8b3b04ca2e2400781b3174a06fc33580e889cb035c5dc837501922cec13284e51711035e5dc827f01ad4d865dc827f04b6035e59d819303224cac06b535f861a05b29aec193032206540c789b50056265a80cc2c120312f761608bdca6b70c9c0bb5231857a48c297ac20f0371498e27c8bc0a153121c931501989a22f727a9cd751b9a13bc6eb4f139e263d3e7a784eb09da42927a7d0a909de4272789cf531e9e13a47a646f58dea3c6478984e91e211bd637a84ef09da3ed280ad1591d4d3fde00b81b29e4b407c79284ef20153c8e7fb90191e4613bc8044ff79fee13b42748f209fef4bd47944b35966a3fcc7fb84671c412cd680a8b351c494056234846520294d6625a84b1099e0e8a9abc18701254d4e1779352a6ab178c753535385621c129a8c08d03091b9e37387b4a69f094406051e584aa1bac87691e4a6930cd412282e8a68f042c06d533182aa052a97bc5ad0af615dc1898638a5df11cc22d4ba7a5ee2e9c00192e987964b7e998838e974f4ba496f8ba7033e4d1c7b952e9974e4bbc175819f1ee6000c9a4819f1ee60f2c974533da67a174a96ed2dd22e14d3621b934b8872155a9a4d17125d14bbe96f8007033e174c2eb830f04e60af4162934b1fb24d242f7810525dd4d2696f85d7033e174c187934904e54d2e96f85d7033e174c1878273000e116c9a4c4cf25654d1e8b592e8a68b041457193438232046c9a0c55d267f155c127916ea67b0c3c139533b866e0a7299bc43d266310fc2ab5269860649a2997c5d50bde0c34934531b857a1752977cea91fa23f7c15092ef091623ca989c27b05ca0cc40a652f7a5ee3f4a980c30304e54bde0cf92d6a5d3154c7e952df833e3dcc2a88fdca5bb2eb48b652db85ae3f8296ac2bf03b14ace161855ca52f2334468839711ad4a4e08284d505d549fe8b89245899a0baa91dd03d04263f4a809c20d0422404a90ac463256548161068213205d480616a8c62a3ff0eb40e1829ea31f0c8c8c747978cc21e5a031c00100c5476e006923a97172e2c4d85199809a49128a4c42523b509b612782c303b1071e0e381c504d9443e26b91fea00f0b1413a4fad8aa63e1a5a9c2d5200d2b560da8ad503612bf6106919894170c14171485b8c62186a09cc19f173904ce09981390f330144305c04f1fad18265588d168267154c304879906e6216c57e81330c160b4c8a492db09d61194711485b8aa6014442d819f1416403c88790109417154c08681331f59216e7dd81331eed1e663048b530a9e4ba4245828d02664814803863114161e62304cb530aa6216c1b9860900a21e940278f888c131824028930890b7014442d4b538a9e4aba558c28916a51826276860889cb067c007800a8273122414484e5027204d4558514189d6434a099c48b25ee1bc45ab8133027245027d6c373008a014469f8b9d1f752bf60278fac826704cc57e460b8f4a3dca304c60908c20b5c30549e983a6003c0d9485b809e4112304c2d709da27a490087430e92096c34c86f30baa0964312827f242a18223cdc17110b5182e2eb85d304b6189412b879b0c1545463189150a4b70144815523d80a23a82801c55120613eb602890549f0301448224f0f8e3a1c8437786958cda2cfc34a911a8e331c641cd4e4f80a638ba55fd0711517014c8144799a00a400c245828d25b6158c318844f05961d0430e877d157d0436979810c8c1b18c42ea44e58912496c229410d8f320434272860d018e4c02306cecd00a6183236cc4870db2113c3a0874921ce1bcc34a8b3e8d871bec16e460d9df2031c7b244e5821a183427290791c9e119499891230d86014c1ff8fac89cb2a2c7c0846524f60eb41d484e5021a154c7874f81821a4c4a787cf8118fe074c2ae4a8b821a18342a98fb3209a401c1448b53008e34da086c799021a2a2c7878053252d2a2e086879900024cc454582d50aa64a4c029856125ba1b14344c20f0d1130860c88c2095172a2c998810d24fe1e6496f84e916861d043a190ed0e5e4b541ff923ca5ab158496a523d87320dec1f0469584b6094c34a4c2183260362545c10d0f321834509cc2115151b66243923d22351a26344825b04ae1bac37690e70db2284c0dc4689836606d40df81e50d1206e2610c0531dce031c7aa4a8b9e5e031c760410da4fe11940868c212636012c023805324f60ea41d685531f322a2c993c1d319294c6e93f846518422ff43a090ed0912043498d90e520554c6e08693311f5b15848174c21821a1834814860d0da3014c838410da66249fc232810d17fa1d2437984e50aa61b4416a804700a6095c12d8c211eed386e26685ee9843442468546d188ca2ff43a090ed09123f5c87285611fb513962328bfd0e921bcc3a090e71f8a43b4244800105120e6c0de81bb01da0954077912307520eb41008087037e042412d826502de0fdc02081b301323082086c10d09ca1834366c0531ff913963068fd4821b154c93f84650f32183400480070002386c144931b05aa4c7c12c86690dd61bc4376820304163f1487386930e8e1a6407481bb16864ce40df84e51f5a06cc12d80db01ba043408581cb0d9a1b448aa868122720c043034fad82923eb298dc2890c1a3e1c5a99291a08a012468a40e9831e064c074527f8f324a4498d805324fd) (q (ReplayFast.packedGroup 6 0x156a037c191032600ac3f281951316063c4da87e701ae02344de806f01fa03fc0bd800b137e00bc4dd83a1072e013c5bd406f8322064c015806f136e06544c5818f136a022c4dc81dd01ad01be0c88193032a00ac4c580af00de0d6c0e7406f8322064c015818f136a0cdc14d402b80560cdc09d806f00560cdc335818d07a205ac0bd829a87a3063433583d100560cdc0c98195060e0a6c0bd857f0f721edc33a800a8aff17641e8802b01ae064c0458675035906362ec83d100de035c0c98195031a0d74183831523aa15fc316418d805619ac2ec83d100de0cdc06b8193031a1a9c1748ae10282050c1218729848200ea335c5d907a201bc01580d706c60d6c15f866b15c249da335c66b0d4f04f40b5466b8cd6022c0c98ae1035b05040a1c143035a002a335c193032a263c0ef89928c5b26444c781db132517661e8806f00560cdc0c68311039e19ac1888ae0839f0d8c0e781fe87a300ac19b83d080df00ac19b806f07a30b041c6c0f7053501be006802b066e064c0ca806f015e1ee43db800b027703f409d818680df00ac19b818d00de02e41c682e902ca2ee21c6c0d7005601bc05c8b5900ca003419b8193177204ec0a0838d001608740a1438da2fa06b63f781db0fe5050e3f881db0fe905063fd87fd001501be006802b066e035c0c9818d032a2efc01d898f23b226440ed8b59132500ae0c9802b031e06544c6806f00ca271405c80af07a200343f587e901ae05044e581db23aa271a037c18f032600ac03786a7138901be037800f031e064c01587eb0fd20f4406b81430282272c2ec8bec82870794037800f036101be0c7819300561fac3f483d101ae06b41a389c500de05b41838315061a272c4ec89c903b6271c2ec89c303462cdc0a1838d171e2e841348bc1173517665b48710868f0c440ff406f831e064c0ca898d005a270c01789cd0022063400c8a4315c20c1c18689cb1392076c0d189c700de2f5c4eb89d1088e0d1c4e9924513aa0e841cb8b92868f06540c78193131a0de429689ce835b06540c781930056263406b835d0492090c4e289c703b6272c57083d1031e064c01587eb0fd20502037c34d06961a2c93881ca80630cd4929402b80de2824018802b00de06b41a382c1031e1354091816d01e60c44995457f81822d14220857e868f06b40188035005601bc1e89171073e063c0b68311107620f40a18459068e14b622083f489e309240ff4347831e28dc5188a3314722d0451a41ad806200cc01582c103ca06b418681b104e506b60f28031006a00cc015806f073e0f4406b818f035a14b41838347148e292c52281db14762f5c52483a109e114b6037816c868f07940d6818f060e0d1c4308863145a29540a181a3166e2e3c13482d517362f045d04347860e07940d6818f068e288c0d1804715fd0d1e0f281ad025214cc1a4834703b60e34316879d0df60b6c29681a3166e09a42ea8b9a8a5b063c5128a2114522f5c1d08a2709e30e5c58581eb17250e360f281ad031e0b543008b8f034620dc41c8143145500c6037839f05820f4406b8195031e26a40b68311060e0c54186899b1342267c1c684d5024613c4008800f006211e44cc8b5f03462e8416a8b8e89e3063c0ca87bf0f7a2da21c6c18f032a267c4d687bf0f7a04a42998349134e17342788143135618041c687290c55050e0a1800a89e3063c0ca899f135a269c2e6800f006226640d185d917350e36299852d0c021134278406f87a20b041cf806f1346003406b8195031e0e343de87bf16d2050492589a10e22076c4ce438d87a20b041cf806f1346059406b818d031e02bc01a80b900ce15141748335071a21240ed8840871b063c06b8a3f147a0034160838d1482135409180f323f64b3c0ed883e871b11841bc838d00962c924d1c00d032a063c4cd883b107a28dc01a806723f62d340058a311466050c58a8a39146a0e345a0406f87a200341cf82c1032a063c0378065134a1ef43df89a923f6048c26b84d513460e345a689a706f22d845f58489074a2f921e8ca2f032606540c78167001a02bc4c6809307a20b04079871124950f460ca818f0f7a0f42429c85310a2002a51fca4f03b628fa521cb0903d62e42520ca5303b6290a51eca4103b62942517ca8d179600ac58e80d7145e28f41a89186a65720ec41e800aa59f211c424800a947b0774160818f107620f400580f3053528be5e5816701722c740c7918706a228f410e8a2e947b2f2c0b38a8d0172461c1a882c10a8a035c0c7821d03be28f25e5c167032a063c0068b1d1336035c923922b06a20d744d081db043a2672546c193032a063c4c68a8d062201940b54a8d832a063c0c9898d01ae271454689cb03b62f2c4e3514384860872601c30705c5167e032859e97db076c4e34bcb848647525dcc0af17712efe01d82bf0cd52ee619b818896932c043d141cf857a073a5a2c447269d2d061bc844d17d52cee59d8beb168a11a46014b3b96762d042338bec9677118c2328b4889cb0c3413943d18f7e002a06bc0d717961394230818d167611945df801122e245b41e8866e974b03f40054691866e4c52272c4e504fe2ee45d28691167519ae18882e9048e19aa348d14317123084348869321ce1bc4967514384ca4cac6104b59827a2a3618391428cd7092401d44e58022003c5df85531711) (ReplayFast.packedGroup 6 0x18b42d785770c221662527c3a3149710341754a4987e645b2523c00702062ef40834a458aa23c12521c5531dc9290621a8074947f035406987e4947b260c4ad85c911c128ee0cf8279058a4cf251cc0070006243c09792ce946f135c163933e946b001c082819f12b2253440288ef01ca4d52519c24722dd28c64a38397124d088e1118188945f0c241724a2d923216244534a2ba3ee0cfc25481869453153c7ca434d833e0d345124a279f4e3e947e084691c2528960cf8fa1257a3c62511c98102bd28862c78654940f13bc16c890e940b154c8134a03a42a40ec2338e30940349b481f49ff9c0209947a349fd9cd6099483f4777898a0aec2e1877693f3067c12389f893f7067c4fcc30503fd27de069811493eb0ad43ad85c5169127ce003931293e310841ed840893b308fc10f49d7879248224eac30502a127462a98fe2939f475445c49cd8aa638824e5c20d038621a22d8c5b10b392726976905c938f3cc42748f32938b000c93249c3930244524dfc00706064c4a272c19f09c926f62e191a08fcf1f9c79949bb922e24542e18908937320b41bc8828936f154c37a49b5912a018449749ad80b6017444849ab8a92067c2bb824b03fd26a600c8112934f154c7a749a5833e09e24d1c08d0b1e10624d0c517133f108401646f9833e1be24cecdf11c520a2472542b9857217da4cdc23d015526661ae836304ed047e162811e932f2bdc2d041998206041c26a8198932b05ec0814993829a0c1c1724991a2ae0baa4c7c053008e342a4c6c1bd226603ba4c5c6eb0e82298a476c315230d218e4318c6918da09a4619486390c632641358c3890c7099c1328c409093159493e484187960e3a41ec38f086a1d6241cc4fd08bd205e23987aa8ffb0dd48a347f58a9e40e23f8cf8b0fd7154c81d47e79ed20b547a14143828605043b0891482871efc0a181db0ec222723dfc7f30ec223023dcc8eb11da002a3d8c3ad24f51eae0cb845a8f4744ac0dc477b886e110c8a64197832e4b72018c19700611d660cb927e8e1b065c9a44703832e491236bc19724611b560cb92928da7065c95a46cf832e4ab20fec19703f91b2e0cb916a83e3065c0f841f7832e07da353c19721e51a760cb8bac8ceb065c5c5466f832e2e52013c197004d19ae0cb8a5e8c5f065c52d462d832e19ba1c3c197070d17660cb91908b57065c3ac436f832e0dba175c19705d50ba60cb82e88b1b01a48b9457f802e06c45fa85730ab5150e2738af483c705ec3cf819d820606661608126832f065c0cc8b75161a0534000819d0332078c58245398bfe03c21b4c00106d114de00791a883c7078c038445787520e42205c45702e50efe0e1879303750e2636581bc86d30e2422e4365890227b21afc1c303710d5e2f6858d0aad078e29b853903c60d940ce819703320d7c1b48357161a2dd4029840b029a2ea45e18995018e2eec5e68093012a2d6c144848904020efa0f1c539033a065c8d18baf0a862d945e381e30dae439c0de828917b5078e0f28b0d23560b2c0f14543832e06645868b75018e053229cc5370a86105c1ab91e123f2150c29b841516522c7a29bc5370a7215fc58f819d032e104c04a457f833a065c1b48357043e024c597453986d20d5c2c0821f033a065c0498b1e8a6f01ec58f453387a62a22205d12923550276163809c87a30e8409143b58d3a0e6a1d0c4d109aa116a1c6cd931b2e0ffc6c8434d85b20d2e16a8f0c85470d4c1a8827284470cdc0828184839704140c341c98bde194a09dc51f0bfe190c3d5862a81e70e3c23c40d781ae3d5497590ae81af035c85d84ef1ead035e27584e91eb500b61ed85030e1a1d5c279402b805a0b040158337071900ae016802b0322063c9ae8817102a035c00580f3066a0b0414d40d7832200ac0c7802d102a205c9ae80d70bba002c07982a081fb0e5c20540d783961e8c0c781910056006406b802d01fa4d744fb8195132e02dc01989f10276280440a8817058214e429b853306960d2400580f3162a27f40e483b706f227e4501856f140a170c31741c98e061e3c0e441cb805600b49ae8191031e205440b800b01e6072c2ee82a0839719c40c8818f0a6e0d2c0e4c5f7140504ee0c8818f13ea14e429b834d069604ec0e481cb041e16a43bc87030aa60eda09dc6d30d9e1c0c3b983b52292295c1ca89fb0b02105207ec02d0056035c29c834d032206540c78019027603f44cb89f700662d144f88a01044627ec8f88bd7049227d44f982a30d9e1dcc2d542a3869a0d2c0e481cb041a07ac57c4223832a063c0c889970a7214dc1d08a0706720a8c8a48a5713ea1604121822285470ce416087790e060ed41cb89ff01f617a415143a18a7214dc1a6834b0b0616a43bc877b0e061b5455083b6831b1ec4322413b805a01bc0c8802b031e00b40ca8997006602e401a89f70276035c00c818d23aa27d4106820f165a073e2d6855a831b06440c789f10a7214dc1a6834b03921b4c36787030ee60ed41ca841d0322063c4f8858114ae16b4500413b827606440c7802b005a01bc1cf89fe827712041d3802d005606440c780fd13ee27ec1cb8b270096035a07ec02d00df0cdc017c0f7031500b601581930322063c4da833700de062c015806f0322064c0c789b5005a1f943f38ba4805b06440c9819513160034016802f168a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bea537ca6f1bda11a47704a779d4a3a6c1348dde94df119c2318de694db1d3434f46478bca191a535ca6b14de0bc45494a6b85fe0bec17a8a6a93ef27dc53b82f7152d27de17f82fb14d91bde1cb807f1b91057e15982f9019e1bdc0af45c1890e37b20d4c9f70b8206a250bca1706320c7c5514a17955e0c9454e4a119e9a014c7964a0d85f228324f3c76305f203544f38a0d856614aa3b1c5cd01aa1d8a288c511141a142c2868a10941b1444506851315851446284850f0a22285a4e9c18f03262cec4e9539785be18729cac373011a105a9c9c26504d63b629c8d35d10c5461632d9184a4eb033c06888d2a2b72e446f249f7898a27da5bcc22d00362de265cc4290a12456a579c65b15e530fe7c58f8f08c63e12501cc9f187e11a465c4a019406280482c4e139c8e392c2318e409a4f384c73982671c8d191e19286469a03340493a8d26a71f196c28f85e52309190e19586429387270c90a538d899e2a1a9c5c53d095d4e2621f82eaa70f155c2ae824f03b1216e2b1885aa70b11cc22e53838bda4e0619986548d6308d4358522da45a01ca1f8c1fb07e24542236c4c508d94dfe21b844501294df68b88557087e1b2a9bdc3a5107a0e8a258c4b107494de690882ea86d311cc1c5836922e12e5e5cb8789060e05b29bbc0150f5506ce92683a903654dd60e18b04a6e70e948ab8ae305d54a96243844e971b4a940de467f8cfe49725c4cb8d171214ea9b8c49905d54dbe34380c326db11042bd536b82f61e7c08084a3024d1afe39986bf0f3d4da60e681b0a6cf0dd45b3536589da13bc8274cf380a6013c67953638a7a105a9b0c45b22ae301c1754b0f84ca4214232906a85b70bbc1298b0f0dfa0b6a9aecb350386289a9aac23305ee0d3a9a7c4d709aa14f48b883f4a6930ab40728110a67b0cbc33746d786061b5a589c0cf05f22c4c356815ea65718442f55313886a0baa8f6c011241e2ad488284cd23da0baa93cc25524f24d1a976c35106ba0872975c8491e451eb600b87ad0362096c0df93470052115e2308456a2f709048bd81d8a5bb0af414e835104e94b4614b85eea56b0a2c8ff52ad87aa00f2949c14d2176054293fc35d06c609d21e3c4a1078d49f605b8094a4ef455c2ec5273867e061a50ac51f1429404e28f9012a4e346f40ba526d849e0afc17446b18356016c35852538f4a07fa925c6490aca166a07ec42301f902860c9850d01a202828a6c5c922991a2e04691f4803f1a2c00f92728dcf44e43738216a48b0b1c0ec4c6da29202241938c6ca463146419285e1154f190c55385f6a42b144c1808160a4130344286815ca3fb2e4478c8de0a3e30cf43294f1584ca09a478a4bc98aee2f242bd51bfa24e46fc87551d7838647461458b04a39f133c17551ab865a19ba8d4c30905d10d2e1a58f0aa3470dd427b51918862132400e82b3019e47421c9d0eb0726266a8b5c333239d028e0c885130146138a8adc4c106f2456a8b3c3cf22e1453615a85f8a2670d4431a865495830c740bb4a158bbe190a055c07d045e02aa507cac1142a28342808a0e942b140c2848a14958314342888507158144a607082ad02252ca62618b28a1ab063c213807f21a943ce226851523354356292836c8bb7096c23085c90bb60de406a8e56a1770cc40c5501b81ee061a5cbcb9716d11636220858ca027179432140fd8a3a03f27d3c19309961d924cdc433133527de15989f69f4b13441754d959b2a404c7ec4fa18426083c6d74f6986060cbc1744f578b5a475a7a7c5e511692eee21b82ea97532ea45dd87b69e330a348b34c9ba036099c7f54acf99362b3c6294e5f915a25142c2894a9ca3250c5dc8bd8835b001c00181ac99372efc1498c9a96b72d6c3fc4e439e46070c37a4e3d85de0bec48b4c7f8b22087a636d1bf02f128a65148f9c988316cc2ad4c2f8fe6006c3e24bed9afa15446cc4beb8a9216cc2ce4be582f604025edc5490b6616625e6c28b17973b442438ed4978f3b6c75382671e092f0e00e8872977f0a341448c7c977b246c22287d29777007c3ff4bb991ee236c129890e975f0b5c1698c90975b21dc439839710f92ea600d80210f9d2e9617c815a97431314264891e8a5f21b4466882111a600842974b9b974e0b5463f4b95825a3a225c9c8690346221a5c8c289051637ca5c7cb8f11e6038442a4b8f81c603944224b8b838630ba5bdc827105e0e5c4154b7581a6033c4164b659ca2397c6f48e43026637e25b0ceaf1d72121c7594b5b8fda06dc3f9452f8fee14bc4654b59911601944114b41910e019440e42d185a2149c5a04b498b660baa5a0c2d305aa2cde0ba92d10c852cbe330823b0e092cb6290852712d92ca62e482b50be92c9e0cf8272964b0cb45da4b1f8912435258ec00704f60cbc4c94b0d85122292585ca431d4d2bd68fe8598951b014c531c19f1f222a345318af507960baa57aca6315ea0f3c8204b09a5a244e2529c00714a52c1613290fc95ff0e9425086ce823f323c0cf8f91206638f41328ba705423b2c144810b1192047c3fc4af984ca38f2570c2c106720a72531ca6315c2410457ac19f0aa63e42570c00325bd2a86266849d17a6061a546c5532081298e0cf8f910006154c82091710d96297e2a8906294b723cc1cb88e694af090410e4a558c2215da529c4d3099e116a528c54905d6) (ReplayFast.packedGroup 6 0x13c7444a45800e000c0cf8a4502050a964b682030bd6001c001819f054a190c08183a1148b135426b8119147625348b88a3711ae175c9c8887c93df3b3c2a98e9a854b080c2f589ef054a291c15088f3148a2a3e5aa8d8c948b0a942f58a47148a01347694a458bd60a9452382a111e627bc8be81c101c2048c40342a593de25b410181c1165a17ac2fd88b5148a0cac6cf8d8d041e26bc3d986bd02f2037c14982a4948b07044f788b5072a022449f91cb083927be4b682030bd609745238643854223cc2f0896884bb0264049843b05d5080e10185eb17bd080e0e085eb000e080c12e8b37151e0b2c003845b165a17ec15089ef120223cc9cd86430f661af4522912716da122437e904b16ee40125b6d05b16ee405a59bc0070bd609fc08387b505122c965d38af980a6403a4efc96d12ba11344bc499181ce0a2448582d3174d1ed64ef8ef684bb152430e85eb033e09747dd86310aa2433a12ec05304b91bf61d284d71321147e2a990a684bb17ac531420383822cb42f580070a9217ec28f825d0c3a080c083890111e6190c3d987b522aa1af453188e50dfa4e6c59888c905de0cac32d818f05a6449c03d8b15054e0b1c8be8a1f040a4eba37ec2d11d95080e2a4825d0c46136c30e851f08c207042f580070bf60a8406f8a4702060b0414e8317040617d453182d31232229c107820d25a517d60cf8f7f0aa218c48104203965a063c0cf8b3702ea25b44638919130a1adc35c91bd0cbe12f437e86710e9e124c22887490de6095417782b50e0a0b742fa820304ce3dfa12ec5eb000e0974547ca8f020d0976165851f03822cb40c785eb033e17ec150890111e6196c19586430f661ed435e89ef27362cc44648b25224e09745bb8af91f21097603d819f174e3dfc793825d04be0b8450f8229040a08744524b258bd629160278a62942b3dfc1328e2a93df2cb415089010c861ecc35e832b1d723b2c59b8179025201ec1068b251149147e0e0818f0bd6001c0cf827f0646041c5b6896d01ce3ae41408a15148a04a44f788a116de2f1c28f88e296df3b2c0cf8ea703ce2dbc2fd85bf0c62261c17f8b810c5127be7658eb9033e0c14505835306aa0cbc0ff88c7036e08344428d6513de45ba522c96d165a05d435c8671148a16fc8098984948b067c5228ea6942b15240cf861d1232094c50a88e296db2cb40cf85fb0c861ebc3388b9f1d723b2c7538b6d05020b444858551122a404e25e85f4973f067c07080e70512201c7bf8b312772235a5b6cb2d0c861ecc35e8323033e3ae47658ea7166e05e4094807b041a147c59293b911452c9619792ed05c5147e0cf830305c60d4c13941c18bd6067c2fd885510ca147c1508845064a179480987af0d462e7c9db81c10fd22e3c25f82ad2692044c75c8ea70386099441b884305864c020e0c5eb10ca2c94428851f173e4edc42a85fb0542211419290130f6a179432d8b3110864eec15088450552067c5b68eb91d4e097c50f8ecb0406079c0e0883f107620dc163933ca777215415088450bca067c1448f7f277309948fe53b790aa0a8442285e5276b40cc029908097bf2a348404b9f90aa17ec43285eb0a3e0a84422832520261ed42f28b2510a2196c00380030a92067c30e92cf173e2e3c3f48b3110860bbc154825317be3fbc8198f9f143e08a40f381c1107620dc2b892450066217411e87bc973f001c00192cf054221140cf8edb04a6210c50ac5d104f1147e59288650cb6215428f85eb000e000c2a485fb01be291c0838103107e09fc16083292742187431192cf09b6217c2ef84bd142a1ebc3da86710e9e124c5cf8fef2066083c0ed908d10764ece2b8859a973f067c22887490de6095415a82ef0bea2e7c1338a1f1efe080c7c84b2590ca21542f580070a92118422d8b252766188c42c844d276a0a84547ca8f27414ed642a8007020e21142f29087202e0a2477e4b2590ca17ac2a4861d10c2118442a80070ba6217c2e185df276a4edc5928106a76f423c81082a11e0a0a2442253b5800e040c3f482a1171e3c129d9c00708c2116c42a84b910ca17ac00185fb0c2a4b3c18f885f0bbe28543d786710d462ca442193b302061fa41508b8f18120aec77e846702214ece2308a3aa75b12e49d68920a763070c6cb53af914621a49d7823b046622f42b88886a75f229c9a9886898070514601531190aa213c4258e5f89760e5c21193110e152cde596832b166d25fe72f842d885a16242c3897ea47f067c91f53ad898212ec4a653ab88220baa51cc30503fa26aa098ca39026204b442c53a98cc2197c4bd53a78c8a26bc28f8854a74b0cf4197861c9bbf0cc40a38188971737845c58ddea74706dc2c38d9695bf2b7c9d0c32d05394e7e19f8098a73b014c664539b82de12045c780e70ff14e6629e83f4a5a7149c9698640a6f7149c65c46278e2a189a927c4370bb12bb61228aeca38f16b432b4fc18c62174a77dc48b052623ca771cde300a637aa770c39104e53a962a98edc9bdb3a8c2a98ee09bd31474211865d01452d5e3a584cb238e04420f7c1ef16ad3406680826904ce334a307c60f227d379e057935699f7090419a821e8aff074c1e9857e95870a2c0dd4aaf877a4dea551c55319f52a7604a924f012d2a5e1ba814895273f041348f9a8b8337a42e08df294df29bc6f88ee308ca)) (q (ReplayFast.packedGroup 6 0x22d41938969033e17ec055890b0c26185c934896b12c2235c28282fb0b8a146c31382b5040902ae00c841f12d2197c42a818f033e0b2c18e82d3059a076c44b8be911ae0ad43ab82e9045202f434087d90ce602aa3abc8d712d2001c0cf8313062225ac2ea814b0b8a3c5470046438eae087a101c1c10c86080c4c2c64b053617ba41ac0b701251ea69028d9e8f3b083c6db4757817a000c110824126fe00fa152c0531d61080e101896885232e9c1458eca84070a8447986430406242c42a81c1000e1d5c152861112c2054c1488137257d0a9615088f3121625ac3ce88d70baa094c2e282a48f3b25ac42a82a111e60384403890b000e2cc4272894d0ba6052c41785c3025a4afc7a347578c86080c48588550382001c3ce86110f521d5c272814b172a20ba3abc96b0eae235a3d4c2a111e6242c42a800704a6235c272814b105e04b43c8479d854223cc4858855000e25840a98291026e1e46742828b1d25190e42a820312160c740c781c106a60d8c15389690c86201c3ce88d7058621f43d4879105e20bd444b8e0f12d51ea6116823b116a31fc4b247918996197c0cf8a1f0f22467413c479d8c86201c4b4865f06c60d4c42a820312160c740e082ef0f3a0a8415f85dd0c9221f410f88b5045a45823cec25b0c86201c4b48203121607044798b8f0bde094c148861112d61d5e2ea8be68c8725a4101890b03820b0416288f30bde235c12982910c2225ac2ea85c51db20a967f68293211d0a464858855000e25840a981371e923a241498f1c84070704309896b0406190c1528b8f100e1d5c16282908eaf080c0e0861312d6190c1528b8f100e16fc91f88d70b9a2c544a646438c8625a237ec303164d190e321820310aa0704199861712c2189c28d861312d614142fd875711e62e3c19182af100e20d410282ed05f62c9c46b42058cba063c315879d0f5246f450f8177045201ec10286fc906b19740c782c5058e235c43e82fb0c561e743d491bd143e05dc116823300f622d48f088968eaf184c4b5865d0666063c15091e705360afc2ee86490dae087c15382c110fa235c45a880705f60c9c116918d1811190e10181c10666185c4b0861312d614142fd864312d2172c47991e705361b5c15382c111ae201c17d84cb2341172e5d3827f0b95190e5d382030382184c4b582a511e6172e14482930bde40ca152d1e70dae0a464b485c511ad080e42a81c10666185c4b086270c2625ac003845f0596067c1018ec51d7a3a64743814d054a067c764829111e64cbc15042919d7a2e9c13f828b0bde3b2a101c85503820ccc30b89610c4e184c4b58291040623cc2df85ca8c4f04a409782e3060e20ba2e5c3230a3614142fd81750c4e1ada101c1c110aa0a444798203033e3a6c2a88ed88523185c4b0861312d61414199818f0bf60a848f3829b0c921b5c10f82a712d2235c2ea88b50b8a0bec19387571d6d080e191827f0c2e2584309896b0a0a0ccc0c7819f0bf6080c32182810522269446b8bc705f619242e587578cba18ac78087a9041e287c45a8229043d0a4628d896b0a0a0a4446b830305c604a40ba86b70eae014c27946fd85d24bb445a46438bde3ae2101c0070c2e117c309896b0596067c1458e971d66080c75b82a5a1f21bc43a3844f0b8625a2101c0070c2e117c75986130596080c148c25b0ba9080e12b86f10e8e113c2308fc0838317ac10186fd12da190c14881c10dfa25b419582a5165a17ac00385490bf6037c5238107020622d416093a10c3a242c16981db02ea225c35e85710f6625942c286448523070437e896d0656080c1528b2d0bd6001c2fd8ba7051623cc15080df02060b049d0829d12160d4441a88d705de0a44094812d230e20ba41ac2c1053a0d4459346fd840607042f580070bf626145bb82a102060b049d0829d062e0d446b2800702061bf406f8b2d1c8e20d4593901305de0a4409491869c1f15c42ac45df918e177c460429182ea0a4416e48359c8e001c0a58e0f025a20d42ef88309c8f24642ef89149c1f3cbc2438f329acb17ac5bb80070542040c1608549274218743188d648d871b0c3824d658bd62ddc15080071ac92ffe2a98f0a96ef2ddc1014b9f890e122c7604985840617ac5cf85eb000e1524083810305824e8430e86311309228648c88c703b6228259bc91503b623024c2c5eb000e041c08182c1053a0d5418b93a1148e037c152820303822cb40c7819f25ba404c59b81d9130a196c2ef8915118222041698bfe930b063c48c88c7130a2214169865f17ff08b49389352966f080c2f580070206041c0cf92dd20261bf41528b37157e121c5efcbdf04ca099c7304bdf9f5e383a59bc007020604645ff4abf833e349c549819f04ca349a152c2030bd6001c0cf82a5157e121c59b810717be4b747938f9b210a391c135901391c6177c46f4f27800e080c1528abf166e2f7c6b2c10307422ffe175800702060e8422d8003244206641e692de97bf17ac10182a5157e2cdc0038103020e0b049d0854917fd2cde243848f1d7a3b545af8b36957f0a9410185eb157e2e7e1508b7796da2dbe2ef85e312012db64c285e511f92afe00381030dfa2afa152c2030bd6001c2a482a516da291c0838103116a0b049d0861d12161bf48148fe503b6083c44b93b320e52db6321896c96ab3b441498fe4966f) (q (ReplayFast.packedGroup 6 0x185c15284830a760d0c0aa8627829613e229dc53b0a7a107c3168435087e11043ab84912752123431388510f7a142c0ca93108c4f063c3d3862712aa1d3c4a247a7923e22a448d87cf0a160c9c86a4627831e189c45888ad0e9f142c72f4627831e0c9c636893d0fa6142c03e836c891b21844a4897d18da230a1a1c53b000e041c08182c1083e0d0c430895b1066260c49c818f0a421424272865f0eba23843388b28868714ec003810702060b0424683430a42217c40a84e513ea210a1a1c007020e040c16080df083e0d0c09484f8869310dc2ab43438ba615240cf8343229615f21a1c48d0686063c1a4885f10a2210c58385c313c914ee25e84b912b11246290851d109d0d0e32e848d0a761d743b280f50ce21e9c1a1885f160e210a1a1c17506860c744dd862a891b142c287892e890714f4003819f09f2052c997847a854b070430b8611000e041c19c810305820a7432480df014612fc05585fb08962d7c58b82a50906123440a8833031e1484418865f083e124c3a6870b0a1e4cdc414448d800e000c0cf932f0332059c91480bb07de48b2241c003097a12ec4188927088a10f49168166854b037c8ab841f000e0a942418521025a0c740ba86b70d721c543a78493097a12ec4c18927222a06642df83cd2451120e0c8841f10be218432f84bd0a26466c28e884f086a10e421d841d109a21743de807b00ba027a152c191108e245448b85210cbe12f4289919a8147070400385dd0146041c57081028147177425f9157083e02ac0e080070542189c2258b5f08be116c3088617054a190c247848d090612440518b551e7e2114472812d1045028e2fd828d11fe197405188228923461c1ad8b14854b17742488b77054a2e9a5bbc19f05163a6c5bb83ed0aa63b3a5bbc5490b6e15da3cec549086a10e42bb449185422114472849111d62f4421d88a50f96024c03e8d5a8923211418e84911ab602245c54491908a148403d937f02f2239c35c84bb072e1d3c24846278bba0a8425f9157015607042a4819f106a1ea4422879d0c4e121c5cf8b7711d62e5404a80990882111c0598bc8972b35741068b8b80fe22943e5833d22852dde1508bd108762294049820d1ab9189e41a82a11d8a3ba431388e7072e23ac5e8843b114a024c1068d608c4f21149bf8445086e189c6b0479d908a12fc8ab80ab0006067c77d848f1f56154c84b83ed071e4dfc22284371b8a189e3e5807f11d512fe05581c1000e000c0cf8627020e12fc3ce83a505d60e8426a85ef22e220d453484631df6123c2e0cfab0aa6425a231c007074220d43d4800309aa45c40cf8bcb08c63a8c2ae85c116c306fc582446391de121c2268edd11ee118c30885d31dd529a62f7800707420e9400184d522e2067c5348edb1d4e3bf477285c11476119413288d294d329a4596d04b00a642d2534c00309aa45c400383a1033e1224522c51f1f8528de51d85d6906b2d8441a90050912405a41ac48b091e3ffa3d4c28b05262f2a3cec4bf0e03135c17546ff96c22f343da44bf838212fc1d283c524ed12fe31385ef0156190c00381070f3a15742ab824f097e1c0425e86fe8e0312fc3ce85570382189c2f780ab0c86001c08388350e021ea475748358f3a155c0e086270156190c00381071da21ea6518858f08291c0614582911dda28c45e8858f1182083c78146ff833e178c1578edb1d963ae475385f7050e1e148de87010fd2148437f47018bee1e3c8e28785033e2d5c089826500321c040ec82c3108512fe31387f911fa0aec05584bf108a14843ce88e70aba155c12781c10bde190c0038107033e0bac26c87a911d62f442c788a50cae106c193835300f607640bc801923a61ae23d4c19f072e3a7c2a88eeb08ea3a923cec1c10c4e17bc0558643000e041c00185fb0df61e74308861705d612dc26991670f521fe447e88ef11fe239415d82f50a1626f23d4c5d316c228d441a87a914d2118c1458ee4946b3b641458f048f3b02ac31386430bde001c08386fb0f3920d64ac8a350bc6290a3cecb610f6a2f2c145879d11ed1ea677e828b1da91e76001819f05d6134c8b388ef089a37b23abc21f0442090c04a47018a4246f437fc04b02f11bee52982ea8c874e6c5c787e88c4f02ac0e080070672189c1b182bf057a0b0408182a10c920bac10f86430d03294c2ae4643833e2b2c2ae84d307ae175c3218a6f11a621e453b93931715190e0cf86430d02289c59a8a01041e280c0e1883701c61fb2340c85101c62012321c83f01c61fca313c1c10672001c14d810305bb0bac103c4d72685080e51b855c8157001c101810301560bac1d08a44815707040038203020e0ce408182c101560b34103916e859b15742218558840f0d742a4926d048e081699b857a815707040038203020e0ce408182c1053a192432188b5015620d40b9c173040a1e746c64205841a08447f541738f522e9a055c1c1000e080c083833902060b0414e86490c8622d44b480df10aa067c2fd80ab059a242c0b98129025a20bc476896b09ca4cbc1024173974e0c9c0cf817311ae09cc186827905da0c3c41785bf05ba25ac380911482e70c9c32f818f056a0bbc16e86ff0df61af4382820702e50b364b4819f0c2649a44b585d5040b235c2e2926f1f1d02ae42a81c1000e080c083833902060b0414e86490c86) (ReplayFast.packedGroup 6 0xe942f7897d12fe27925b6c35b06a6152430e861b028e0b8a017c5b7005d2d5e0cf900695c3152430e833115c12d561a488ec95c3152430e861b028e377c5b8809713e30d7410f46fd8a9219bc123861d06260ba234bc6fd0d2e22421c2c54925c90d262a4813f027a188a017c02f0a920e141a48598870b00bc01685eb070a288c4be882913e20d24528897e9537024411049f18006067c7e48a5113e210d421b838f0aa642aa528c0e70ab127c604b89f094470cdc5da49f1a2ae376c82f90bd203a08344568401219525f64be8b6d12d127960cf908d1f9242f473d89ad84ca4a5a1c2c829005e17ac0168007000615643488105255a15240cf8557086e1664073838503160d4c1aa81d892fb2dbc4b685e111e5039e19d80e692e70aec5ab43858692025a0a1c0070006050a017c385005e152499b82cd0aae0f5415f8a330af524e600386110c260542425c01b1b65206e40d8889019e1fba34bc6fd0d2e206a414c4450aad0e162f783848dfb20a402d86fc90531eec02f8828902b1f2c12987cc8ebb1f4c0ca875c8f8710744a288fb122623741298bd88ebf1b4c03a47358a9204fc39a46fd8fa21a5e4d680610f8516f64d687668b531f0c00e87ee8987067c126803303b100be1c28649005a0cfc21c844708ee025c8fa85bd25a217bc2238439067e192423b8097005e111c0018443007a11ee8b782cc88ef091410f4385805a4c142d9802d067e4c1440a83630a920e1403d8938870b20541c2897b0b520d6c1b1802d260a16042a58477113a494c02b91c088ef0e144bd85a9005a4c142c08477266e24da23bc05f23810e16016833f260a1bf429e80070ebe0f8c4b9841108920e14528845e870b20542d484770ef20e143af897300f6130c0169305097e10441f181952752212c2c0853d083e11ec4be805705ce251434b851d0a7525f61f1854912ef067c5e444c386b60d8c0cf896505ce015c02f81ff112d11ee25e84c308f625324b9c02d067e4c1440a83630a9224e610e83490b391d7e23b87790b5206549d4884b0a7a107c0038549266e24c425e85770c22117c49985150eca140423d892e8e6b04f431044778b5200b4982858108ee43ac4b244778b5200b498284bd08ee16048759337126911de2d48815275200b4982884b06b60d8c2c0847707c643ac34bc54914aa25c223bc3e3032a107c003854909b61454281845f0ebe1cd434b85030a7a107c2a590eb1136494c02b83eb07d20ddc1ed8477128a255421b8379124916a640a802d067e4c1437e835b06c6160429e841f0a9615243ec87df0b521f0c92986d30aee1f4430887dd0a2a140c49c87790b4924e63f093a9083e3e9c3db892d858e0b322d4c7df0b02107c2a481e5046e15ec2d48435087a1dbc2ce87d30f9e1ce48be807b01f91bf622386fc909700b498285af1095248e07286fe91331b6c2fc484b902a212c003861108be14f42ac855705860f2c965484b902a175416182cc902b00b424193048e9f23a449a89050e9e233a3dec5b30ab2155c120843717d5120e2d985490aae15642418437048216723d3c5490af51bf62a4843b0dfa022c2ce434390460d0c47f475d91d6251448388d10e9f198416dc31905b51bf62a4843b2286167237bc287232914ee4f88503153512fe2088549012e111c2ce448da0ee122484344838b66067c2ac855707aa07621a1d1150a26288a0e0c8251042208c5bd825320ed053e0cf824103b249f410e40e78482087a055cd591aae083c6b140a3814620fc04087bc8147022403f87c4805b00b425f81c10686120c0a7802d014612fc8ab853d01560a8432182cd058e049400c80390066123407388e70f96155c21c86f711d51236246884510be212c1578557083e10e442784dd872e469a241c02d097e120c0e0414f805a12fc0e0814f09074dfc1b6833d090612462c88556829f00b4051814f005a12fc0e083438c960d0a241c657043e479c2f7436d812610ec04c43438bde0a6c152c2bf059900b605184bf22ae14f420f80ab0382001c2a485fb01be041c081833905820a7432482a508be00b431083430dfa19742ea836d10b225cc46d818f0a4212f4583878f0eca142c23d895086db14f420f850506da124425e84b9090512460c785050a2a19743ae90f30ce2120c583847b11a5120e23d895886db217c42184bd05f62c1c2e289e4805b0ce42fd8613269a00b21acc5070a0620a2016d337000e054c20f80030eae02641ac8447088615c403a802d10b2250c49187dd126622641cb807f00be332a016c099092200b442f884d1096213c3de865f0a06065472f402d891a00b432f8915146204dc5be43598922001c0a9841f06b211141b684bd12e6217c48a88c1128e24dc4bd813707b6161c7af436da752001c0a98483013200b4426884f10ba1ef441f83db0b0e02046e74359a7520264248800702a61234241802d109a212c427885d107e140c1ed858717f6397a016c18f005a241c4968137063a140c1ac402d831e0db445388ab026e00b2246c4bd0976249a1b6c18f064e02241b6922509c213746e6448390b2250c4b88c6d11710d0e29e841f0a9218844bb89830dfa145432f84bd0baa0d0c21a843f0eae12321a1c861031e24e428190f308f6256a152c1c1000e041c19c810305820a7432480df014612fc05585fb0c22)))) (q (q (ReplayFast.packedGroup 6 0x4cec082493f862a1cd2210c249047e025a0c8c02d08420644318877483231084016819102fe03c40bd829b0bde00bc175865703da0ba431985d30b63134c5434421805a06440bf80f102f60a6c2f783a716be00bc17584b70a9217ec2d8897d084224fc535859913b225fc85e8b1f1e0529ae2a48571049618bc30e493f92fa25a4479896d127e0abc1928523154d10862d8802d032205fc0788549084229ac576857a94d70644001802d0b620d24078817f08422b1c0cf927f02f60a6c4be802f05d615249a78bc709a629ac5908bfb0c3529ae2a48bfb0c3910862a4862f05d218d430e436191fa23ac4808823111623a432f852308420d822d8c19f04f216c23d4c7a9147f33b41448d28946b0a2424649a58bde25a447e88c1122a227441a81db0f52172c76545b1934a00bc17585b109ae155a2d8c191005a05fc078817b053617bc32b85b10e6a0e9c5af802f05d629ac4aac5ef12aa28d24d2c02d01e206440bf817b053617bc32b90e123f125565f38a3e83db15240f645b18a9224e418a82e903db08642d84191805e0bac016819123ea07b407b8c7e83db00b40c891f5067e04a401782eb096e03c4003819f0bf6041414e85dd0c9208844aa89a50b7e09cc9348be905da44cc1868fc122a21b2c9cc8057157e17cc3c3871522ba18a444f88c3122e08ac0ed81ec957f260c4e188309347084c1088ba692ab18340c880f1005a0cfc00391f5020a0a7432482210bba037c1d38b5f005e0bac25b819f18da134c4d18d6308ce24f4458895517b2161c6ab826704d23852233c22108ce251c40188ad0b92034c6ab8e3b04223542233c19f17b22afc5ef8d651aae119c1338e149acb067c20383ff1a9636126b1d3a911ae237c3fb88d311a2237415d81930a3a10940508821027e236c6b0c50121e5268e1eb855509a608840cf8687079e268a636c55716be03c401782eb09b211f4001819f0aba093c0ec8533018200f20c8c5eb032117465ba92750fed0646636802d069200bc17580f10a92067c99d8c7f031642ec18b8351067618740c88d611ac6174413a4d63805e0bac2698b5f00062dbc306856f071e11f26b0c19f04e635762eb8bc6832312dc26b84d514d224844a6882f12da24fc45a81910a1a108c2918589230931fe003934498db00b407885dd267625f23adc5dd144625f2078c02f01e21c043ad4bc3951a432a3adc0f1058e157237dcba90f822f0c3f640f181e200b41a9800703960afc2ae80f1005a0d6c5b8802f0a921bec3ad929897a3154470a49a393ce31fc3ea88628eb703c40168353000e072c0c392d1057e1d6a4cfc8d3100a20b45ba82f9136a43d24adcba7166a242444a81db116121fe46f87f711c2234c3bb882081e300bc63680f11f8221e626982ea81e3067c13c80f08eb747bc32b40f198da2f445af812906c60d4c017802d05920bac26980f1159621e444488d30eb6280409e88cb03b6228c10f821d165605ec150487992b600bc5e88c6d005a0bac0788acb0006134c25b8b5f025215242fd8d5d069204fc39a887900ea15ec4d1887f100a2564497893d12a2064c5da487f896e2cec501888110fa21fc43a899f10ed21e62b785588fab201443c801b0fa935764ad802f17a231b401682c905d603c4565800309a612dc5af85fb00e235740bd808b054217ac324893918fe27dc5cf4d5d86c615241eb936e92b700bc5e88c6d005a0b2417580f11596134c5af812906b60d8c2a4819f02da1d6c5ba83f50afa24e42f582a102f6066c34b8d0119b11d6e0cf88df0fee21b444488d310424d7417e86de81e331b401782eb09a60d6c1b1854b0006494c524836318da00bc0168bd105920bac26984b716be0a9c1a985fb0eb60a842ee85eb0c92087c4f38c7f12b2383c39a895b105a17140784d57833e39e48458ccb84ca3f1a63fca01166a280c3f6888110d2034c2e4820f1cf1280e0cf935d07ae218a4f3c4d3033e21b445188d326ba280459a820f07ae280a3adcbd10ab200b40bd80df0a960d6c1b1925300ae31b401782eb09a612dc09480030ae215cc39a851114fe0064589875b129a235c4f3882e96271fdc40287e50ec620423adc2a702261a8438a91370eb6208490488d28eb72c4c418875b1065267e28e865f133d31b62ae8bd196be00b400182bf05862f445b6834912fa18c45e3917708fa0e3c5fdc56f0aad2f1e00381050bde28fc5e3880f0fee20143fc85c916ea26725e3cbc711fa232447785c901a639fa5e3c19f01ca3ae48ad8bc724ea208251fc007020a25a4479894d11ae172451f899c97a3001c15f81050bde0b0c5af8353005e00b432b91f505d6286c5e884d31f8228d45f3896911e6253446b85c901a626725f3c92311fa232447785c901a639846f8848f1cfd28d600381050bde201c40787f7100a1fe441a85c90bc642fc86b848914692f461a982bf0bde2a1c32b4bcd9dda2f1c94b49a191fa23dc474865f134223aa5e5c3a7106a067c3d480e51dda3a9c76d89ad22b52ed632f89a094d7134c2ab49bd91be20844708a6b11a614344de4b9f854e20b44ad89590a2617148d04b75947e2dd44024b9588ca1ec25c5c4d30ab92df69c98de49527067c53b8a931eea3bec7cd4a93833e29dc55f8a931df6381a5bbc8d711921ea441a4a93833e2a4c53b82691df63df25b7c5490b3a) (q (ReplayFast.packedGroup 6 0x15240cf84950c662dc413982b50bad1256003819f0ba6175426a827306a2072a1b0c54924e6489c0c340d58382047c2a480d5130a00b4078815716564cec08f802f05d6001c19892952686072a06ac11f005a23b406a8331246903561d2802d01e2055c595933b038200bc175836109b24d0c06a43618382047c01782eb005a001c2a482b589aa041493992988383055c08f802f05d603c40168007000615240cf845b074211c4595933b020a072c939929506a20cec2cd897d0c3a461c2d085710ade01dc9a886971a0615446a14157805e0bac25b80f1005a001c0cf85fb02ae037c0e085dd056a112c22f845b0742294c2388c0704f217ac99584150c2e0b9c1b0896911be28c40b4cbdf02d241d21b0c19f04f20d844b588d712162c1c17a85c50f521e1a1b0c2bb033e09e41b084dd119a248c94b811314da125226ec19f0b8a24a44a4839717be05a60b48f9686c330243c287870e9a1c5424a8493252e14a428e8e3d0c562522173c19f04f2201c40787f70ffe204440185c5072e2f7c83a42b5805a0d8419f811f01e200bc1758157038217bc80d8bf70bba12dc2f985f5100e203c15a82e726821ffc0018019007a0234401842309b90b9e407825b00f6134c40285d7165217243c68d570ce61b0c67d85550fe620342c38803011a1edc4cd82e70032015c519816710911b0e269880504b6175c3ad87ec8beb03c401782eb023e055c06f85fb005a07042ee833f0bde406c2fa84d90d8615244b28b75230e23b4183898589f218824b2c2b3096e04448e2878f0bee096c2eb895911021d6e5658a028d870acc25b83d722de28cc1ae824d230e2dd408889730d4244dc0d5c95910621f8444e850d035517d6159833f05d607042f7901b17ee177406f84b70006134c2ae933f003200f450c81d5022602340b382e9238a44cc3c785f70eb517ce0168361067e047c078802f05d6055c0e085ef2036177406f84b70bea1b0c26985f311be1fdc46682bb250e248e00c8021003a21b43e4824d22dd17ce01782eb09a600b419f811f0bf603c40ab81c10bde406c5fb85dd01be12dc0cf827304f21be4176830d061e16fc2ae800322de006401e808d0eb617cc37f878710221ea638a86288eb725a44a38927106237a44c146ff8be60aec94246c38a2a234a2fac02d06c20cfc08f80f1005e0bac0ab81c10bde406c2ee80df08c2145446f84d90fee17d40cf83d712e6076493a835d230e20822fac0f1005a00bc175811f02ae07041b08515067e17bc80d84d90bae2b2c2ac847713cd0d8601680f1005e0bac0ab85eb0383001c99d934482af0644016811f24e6061c19b85f10a924a54311833b06a2187401782eb096e03c42a580070006067c27c841522fe294c238846f04ea461c4be8b6f13ca07042b8856f00ee0d8423181570b973e7c2a9906c82af055c2fa446391d622942c4890082af47f40ab8a3e86c33a4c7a492bf06c106462a4802d023e49cc94a8623005e0bac2a58007180e45fa08fc02d03220d2419f80f1023e0c4417482471c1e1cd20c8c11f005e0bac078802d000e067c36185cb09a62fa42eb846303222cac99d8105178e47d44be419188c600bc17585cb03220f1420d4463805e0bac2e584d301e2047c0cf86c317d2175c016817f02f60a6c231875b178e286c32b897c8b970e940c8802f005a172c07883a5005a1bfc0bf829b0bde047c07886c30006064401683a50dfe023401e8a3302fe156c535858f0cad1b0e01782eb09ae0e945af82070d85047e01782eb023e081c003802d023e05ec01781910f52106c0be80f1020a2cac14e47a9823e00bc9bc411f805e0bac90d811e8a2b067c3d4411f8a2a00bc17580f1033e047c26b84d30eb61ea613c82730c66174a3adc0f1005a1bfc0bf829b16be175c4aa411f81e200b437f817f053617bc0c8802d0dfe023408f46b19046222c47388ef0f9610c4068850d003a1ac237fc191005e105a08fc02d0eb603c499d897d0dfe14545af800300e200f408f80470f5121263f287ef00b61eda3d4c7a919da30740858ce28eb700b40c8833f157d1bfe28a8b5f0d870354231c0f1130a17aa06ac02f05d6135451d85d7000645c4078802d2676035441a8a690dfe118c3ad40d58bae25a4479882f129a235c06a85a78b92267228ac19116be00bc17580f1005a000c2a48349027a24fc19f82e90452145426b84d5164e0e948b885d70b960a6c0c5868b0bde01ec04886570b02163c2bd934f00ae256c36186ff14d223cc4a689651676169a37fc19f16ee2a4c1498efb1a4e09ac58788ee8d8700bc175802d067e03c414d85ef0006135c26a9171074a29bc4a6846314d1172e0bd84168a2b00b41a4813d027e064401782eb0a2a47d490888488a2b00bc1758aed09a600b41a4833f01e224fc1748229027a04fc0c88b5f025217ec0bd808d01220a6c2f786571436163c4d293a913b214542e588068a2b0aec28a8923112e242c45a82f10632076c361451591e6222c47288a511f623dc3e588ef05e20c6c28a850108662ae22e5c5ef0ff206b42e586fe8f53201c3fc87a9106927660ca89d895db00b41a4833f01e204f409f8191005e0bac1d2884902f60a6c26c833f1c362afe32b8aa78b1e155a4ecc1930f6d169e33085a7013e46c43e491dd0f992126078802f005a001c20d91f51092) (ReplayFast.packedGroup 6 0x1d6426884cd011603c42eb81671772125449c927301be128c32b859d0ae2256c16d828b11fa1fe446488ef0b921d8213ec01f005a0aac26780030a7a1d6405a86110a5a184c19f8aa109a2133425b808b01e2067c1b1835b054e031427880190d4e0b0c2eb816712b6125449c8a0f070a49cc4cf8bb901be128c50081ad021e1a8489b827d05160b6e7018e6d09d639d213ec82304fa239205ac02d0556133c2ab801f05b602bc001802d0556133c29e87590a5a02d21f2c7ef113e06a444a43858ba2384c44a40b585b6000c01682ab09a21a9c2a481d7016a18742be8331147102d62a4801f011a067c01682ab099a0b6c05a808b0b4214f47e084d100061a9c0eb8279015e059c24a80f10bda133c3ac85710c6a0ba40c0838508c647f47208cd91c8a17441f28890870b067c5e88e7885b7007c01682ab099e000c2ab8af10aba4cfc5b68b55056b15c42b780768557007c0e0c2eb088a0646223855682af001c174862f127e054200fc02d003e134417580f902ae155c16684390b660e8c07384af012e06420d5c7c9013e2372056c7750a9249cc94a861c803f007c0ab802d015a0d240d582eb271a4c1419f853d0aba128c24f80e70316105404b41ab8b6e155a056c01f11da007c0ab8735000600f40cf918706ba02b200fc1570006007c0398071022315cc2ab40f3833e174c13c401f803e055c001803d00bb0b6c2ae401f856a000c02e8157005a152400f84cd05d610e421f838f01e6262423f85d50c662dc4311927317ee12a48708096803f3f0400f81c103ca03c40ab86b1055a000c24a85d1055600f42a4819f02220d4c198833f03b218742b786971a0214ba088c05d030e037c0e081e5003e03c40ab86b1092a0ab45d081110d4244dc0f281ab000617448b8819f0a520bf64e68e0685570d8c0ab8003007a4d020e0c15705560704123824b0ab50aae0ab82c9033e09e415542c9805a15243188fc122a215e426693888557183416441c182ae000c01e854b033e494c056c35b03b2157200fc05d02ae000c01e89d901e2152c0cf85fb0ff21ffc3db87e5015a1fbc0e087f705520be400f925313f60d6c31a87fb03b2204418c87ed0cba138c11c8b80803f08a4123823f04961fb45ad801f101907060cf830b0df207fa056c7ff0f6e10c43f28003007a276402d81c105b61fb45d482ab01590b6e0cf82c30df207620e0c7b70fca016c11a81e50ffe10c4001803d13b21fdc0e08ba90fda0b6c8b7835306b606245b8880f00f61fec32f80a90ce6477216dc35d04822dc40d687fb04a63442164c003007a067c44788890b52218a056cae7015907060cf842118220994606405d8252055c001803d01e2152c2fd82b5070a017499f824f06b60b0c92982fd0382249c3ff88e7104e1f3c466805b019e17442948cd4838303c40ab85fb02520ad41c2805d000600f499f82c30a96093c1ad925305fa070440787e110620b2446f8235232107060788157000600f42fd8129056a0e1402e933f054e0b0c2a5824f06b6494c17e850f13b2197c26384f30be61edc42487f7046a0b6c3fd8147101248c440989390382171440845f3833e00743dd87c9019e17442948ba719aa07ac70345d1833e336470581eb1c5d14a6144828b12e5143e3fc87cb1046232406786b289e713cc21084c70cbe27641f487b70fca10c405644f3833e2e9c63281eb182510860cf8c69190207ac60b43e985120a2c94342fd800600f40cf888b113a223c40d88890fde16a46198c351872099c144876080bb000c01e89d9110221bc43987ed0f82206432f82bb003a10c4056805d10cd02b617e823500b602b460986f7182d01762b88573110621d4287830109c601748db438582ae2fe2164c7e11062017402d89370ae6227215ac55702af00b40038549099e0bac221843d02ae0b241c282b502a215ec4fc82cc856b0b240ab802d099e0bac2218549070e10f40cf82b516e2188c5fb8bc9012d0ad626782eb06ba0d6c15a847a870b055c0b3c167127e05b2164c02d0a92133c175843d0886295401684cf05d610f422185490af600b41c38549099e0bac221859915c2055c2a581f58626494c12382cc82af00b42a484cf05d610f4221800300e615dc5aa8003005a133c175843d00ea07d422185490aee01cc188805727520e140ab80f913b2107c1c380f10bf60cfc309861105d20b241f4818900f6025c0738581084213cc8e0897b101a251426e893489e727643f087b70fa61f4426ec4cb0a2e14ea210c7dd238225c21f4c33f01f227642a4812902f647842ce8657095639443e184210e9e1d741ed83e8884308c411e87c487d31d3c3ae85030a2e0fa427987550e610e1601684cf05d610f4221819f070a09e20abc02d099e0bac21e8157070e0d540c5842108861e9a24acb750ba2208215ac4cf03970f541754157805a133c1758157078212ca0e0c81113861f920c8c549030a47d485d8b4682af00b426782eb070e15243bd811f012e06148fa90bb0c4613d41e0938a823f0cec10f40f1805a03fc5cc833723ce0a840788387099e0bac3bd8445043e025a078c02d01fe0cdc06ac29b005f0afc2ae402d805a03c40ab8b2b2676070408f802f05d6001c0cf82b504f2035426b84d315c6072c0c88351230e255215ac02d01e2055c595933b0382047c01782eb000e))) (q (ReplayFast.packedGroup 6 0x1d6401e81a90402024c2e8855d0aae017451985710ae6175c1a9835b057e01cc8c3810105b62f4c32b8419253601f4055860d1b7e153c6ec460d82e617cc306820f05122804477460d9b2a2cd46c787b11b2117ce612820f184506a601681ab099e000c268803d099a17442ae8a3314b2155c1a9857108ee230c3e288a911621fcc451801d03511746016938d03550ad62a491e1274a19342b885988357007c0168481056a15c40d583490be608048f08a850c620fdc1c38a4f0ab606fc2e8860d0f4618a40298551209118a62a890b28c1b2e9c02985f58aa240322e8c19f0ba21e8c5d3804b1af917ce016854902b616722edcd7f041e35f22e8c19f0b533ea42a5c0531f0d14be6d5820f1b3106ae01682b50ae2056c0d5452d9f6e014c7c641ab803e0254110807d056a15c4296897f1b6e067c6c380a300ae18c46ec826704f206aa296c2b50ae20bac2968575089114b601682b505d6184c00f8095044201f42b880a300ae0f542978353180214b2297ca330ab114b61e083d507520b3452c87c3013e13ce3e48bbd102a2f621a4d3ab01290d0e4d7864110be178442242b585d616dc15a80a285b7152430d8c030c390ad62a486d30aed0aae34e802c8223127c17540b18eb20fd2051c0b1014618b408880a28383110417540b1814615cc0e0802c8147067c0588571049626ac4fd834706a2028a13eccd9008e38ba0facdff1caa39240998dee8147152430e8621003e001c0a5802d09f2471c24d85b705d501f6051884f0fa601f445640b1805a02c417581c1899e155a0adc3870aad055e42387cd00fa229a078cdd90aa2361a05acdbf0aa6361a058c54b0a9207d42bb40ada76230aa00fc02d0006152400f80b1015a2d140c48441016a13cc2bb40b58a92007c001802d016202b40c48441168a15ea056c2ab00ae02b405a80b101e200b4001853d096e133426884cf22e2055c09484f5027e070406f817d02b601dc53f80190d4e16ac24a827d127214440ae810f1002203c3f287f7100a176c3ff415d8d42471489b878f02ba2084418914d105909f60eb86fc82b700b407880b1015a02d40ab84f50382015c00f806902b507069ac8167a3ea17b20adc0b502ae04fc01684d1099a067c00184cf22e23f0413c849509ea04a425b80b1003e17ec06f81670d0e15bc00c8b13021e1a8438a913702b5059e00f80b102ae05f48a1802d094602b405a813f09a215242ce8579260a059a0abc02d0162055c05a40ad816202d400f802d08760bac0568157830a127427c40ad800600b400f80b10876062417580b50a9204fc20c936309421a2c056921f056a166a05ac1c1005a007c058815708760bac05a83490d1612849b141c1805a007c058815708760bac05a80072526128420b418985d6134416d4157803e070400f80b1016a055c3ba833f228600b40038735252603e42a486210006128c32b859d0d0e094435381d70c5d056e0798b13092a174c13e818913ee056c4164189833e289c500920903d2208441988310b9218a20abc0b10312007c19f802d0cb202d400183430d0e094435381d702ad143e971906a8687062405891f5003e0cfc8a1802d0a92167498284a310520baa0c4c2ab003e02c42a486230662450c0168659000614f40c482db818202fc12686a6831302d41a48003016200b42a4862306621964266853d2176128c25b812901e217ec2d0816714fe01dc16d86a70ae216ac4bf84951c9239ec1458e2682cf15242d0802d099a067c2b78fc112fe09e424a8d4f009a39a205ac0b10a9206245fb83310c4502c600f802d0a92023404582ab016a059c058834300ce15bc49c859d24e6128c9824343805a03c400f808d01160aac05a816709a2133c3b880b10c26184419f8aa10746000c29e8759099a12dc2fd85570aba01742b8933f0bae01dc1ad895b230e4e34094817b05b6050c1a18805035a28021a1c5d70326143c1a1892e8a1f29bc709810b01a6325c64a8c9307fe23421a1c93d12a22ed44ac4143851229bc4698253121102c601682ab09a2133c0b387712682067c01682ab099a174c13c80b109a2133c05a833f1542000c29e8759096e007c04585fb06b60a9c1a180df02f6461c1718495137a38f45cf8a271402384c1338142868700b415584cf09a2067c26685d304f203c405a833f1542000c29e8759096e17ec93981290e6a125417dc2fb10fd02c601682ab099a174c00f81670162134426780b5067e2a84001853d0eb212dc07885fb00ca03cc24a850f05d24e3443f9305094649cc09482fb86860bec17c88328687067c5cf8a27166a384c537826705120d0a287c02d055613440b384cf0ee209261ad934082cf00b415580b5067e2a8426784d1099a12dc29e801f01e215240cf81670ba6143c8b984f104920d1c4fd80190616188424a8557271a21fc2b993050a22128c27c8129162628344118833106217144ce450f805a0aac0b384cf000614f43ac801f0a9214b42be442183ae1a9a1f2c19f1c12280493788d284fb0f944444167805a0aac05a833f1542007c26780030a7a1d6426884cd04fa059c2798421062a0c3c3198495070913ce0cf831309e1059e13e801f005a0aac26780b5067e059c187842185d209342ae42db8ff2064c4d04167803e02342a480b50c22184c01682ab067e2a8426780030a7a) (q (ReplayFast.packedGroup 6 0x76c41d41e79196234442181e7111108de1868b5683cb066c078801f013200b400381e50296058c1d18659046e08ce11982b4846f058c0cf88a5114e094c451830d256609d20f4c5d11b7d079e29282f103b62cf20f2c01f013203c40cd8129000e0b7c0f282a70686079c5ab8101069e07a4119c551046d07a600f8099000e04041a78069110e20fc45688a5046623043f985250cbe03848c781e91ab10d3e0cf8d7d1b020ad45868d548687007c04c819b033e0d0c6c482b50b8e23021a1c1e5033603c400f809900d20bfc443883f115a229411988c117260bdc292865f058e463c3f942ff82e6099c11b41e7803e026403488a311a2210c464888911be0ad40c783230a4a08ac32f935b0d7646f4371870505fe07a447082150c26162447141e5833603c4094801f013201a491f862f049a09440f281e7046e0ad413388dd11a223249d1886c856b067c2ed8d86846f14bc6ec41e7910e20fc45688a5114621a445e818f0646149415482f7165e46f40bb41e5833e36040b98b931145066e00f8099005a01f40cd82b50cb1066e00f80a3033e066c12981e68337007c051807d01e20264034819b107e22b44538323069e08cc1a181e5054e0aa491f82aa846701a44438229046608dc3178869117a075c343434f803e22b403e802d033e101c2018163074618a47d44343910e067c17b81e784f20aaa0f2c01f107e14940c7802d0bf62bcc46386130c2e058c46188b9118222a432e85050846131c387419b803e028c03e80f100d200b44d1832103360794427883b0456079c41b81b72016100480082b582c60e8a0f3c069003e20ec03e85fb049a18bc15382c70586217c3f482ab0cbe064c26582f70e0a2d748aa86710686219496186130bba2c1c43041e59346007c051807d01e202640348089112607940f3862f0ab2075c41480c283cf268c03e819f049a49fc43b82ab036e068c7bd41e5803e001c34382510c5e075c2ae8877006a06dc080880301c23ad20cdc1e7108d03c600f8099005a066c07881e500fa028c223868702c60bac1d184cd0cb215740eb85150556094c42388a703cf022448341e581e2066c00f8099005a001c0f281731ade20fc4538137117219644c484f90746110c33541e58336007c04c80690a52079415a8887107e22b4452852504a6228c0f38d6d025a462440e41e78646063c178819f05a635ac6b48b1902ee0a040f38aa8856b0ad4169820f1ad50ad60cf82b483cb067c45381e5041e0ad66d585511afd07960cf8bec81e3066c00f809900d2067c0f282b50c22161c0788641069e224c45688eb03b6094c5d388d1036e0b0c43b4611803e026403485491b6e05cc6b78641107e04dc45c86110af1161e0cd81e5003e0264034819f0c6619041a78893115a213c47581db04a635b4468812d04ea0c34415434fa752161c42e897b113623ec45e818f0a4a0c8c15782f10456076c1a78ba70d7a0a240bc4587833e161c452825304f2228a320c913114e161c483463380d215240cf8d771b52361c6ec82d304ce232c2bc863504e90ad64bf85ed1aee36dc6d48d97239a376a0f2c02d003e01f40b185568337007c0348549033615ec04c8003033e48ac03b8b4500fa1a5c66885511989066e0cd801f013200b4003933705d6133426884cf02020e8c32c81e508c617b431982e306a648fc8c382b48c670c0c18382b5892a47f20f2c02d099e0e8c00184cd22e2134419992c30c260b8c24d8303060e12545b2887f1aca119c49e41a989a217b40809358833707940cd82cb003e02640168007000614a403e8441056a0bac05884cd09a2019c07981a8856b02641d186590a52067c319830905c60d4c91f82b5055518ce0268fb6856b099c02690c88557228c46880891085079600f809900d2000c2a4857b245601dc5a281e4833701a400f82b506ba0c1c155819a856b00b4165801f00d20b8c1a98355247e0ad2294c19f01e10ad62678099000e461c0cd843d154a0ad403e80c3006a06a6080849503510ad66bb80511b9d066e04c800300ee066c0f2c07d0d2e333a0d4ce491c4e38e46f78afd1a9d01a601681a900d2058e267844505d5028e42288eb01122292034c557014606a429480af017615c42ae81d7056a18cc0fe8419005a028c0d4852901760bac26884cd00ca03cc43f8495096e02bc00c806900ae079400f80070746058c8d583330bda040477186411e3219665ec81731159190647e8b5911de1fe43bb88fe82c703cc24a85d70a2238f40b14633814606a4294802d017618369c682ea82c7000c1c7819f0c1a058c7068e4104ce395a306c7ff104e469448f41639372058c35586af237a19c43068851116224f448480890a4a04b4560460d86f218ca15ac2210b260ad2294c5290aba28cc2ab8353150e11da15ac2b5044114a60d4860d014606a4032806900ae007c01685fb06da0bac26684d10a52157400184d1099a12dc1c78a3314b24e342ab84950ae2144443f862b0c82249c4fa89288c5718ac71046418a2226e417c8163173e1abc1bc86710c67453449b462b9caa083c7184529800601a41c781e5168222ac45488b111821fcc1bc80d11c4230ec720802110d228cc29482bf1149183634385568ba3083c6d042db9b22083c6d141ab8aa636fa0d4c0a3003e00b40038003035614f426684d1099e) (ReplayFast.packedGroup 6 0x4d1c61080eb05f205dc35b91bd226e05842988705038a06e4117802280ab0154244873f0d1e1d047e290ed000201641cd83a9075e45c423080f5051e08240ac810b01b203ac292812b13b908268738fc5010a021c0758021037105663a0848921da0e6c07a82891c8903d68738fc501da00840dd40598912388c3a08fc50cf6042c07680eb0a4a021402c8409075e109c012405986461cfc347874121da000439e80f502ee04ac06c846115ad01561fb874121da122439f868f00024394203840507f649341d4917108c2056402a8e23268e09947f340558e82439c0e192f50372080410480991a921cfc34787411f8a19ec08580d901d6008c095805901520154342415980021d04876924d075245c4230848921ca1cfc34790e71f8a0e7c0ac83f5021603649a38c2101da03ac15482f9051e04ac0bb86b7237a44dc02a816125ea14c492c43f59c220fd4722415980021d04876924d075245c423083b10912011c02281591c1238bc1fac7490de61d0487380012669056602387410e7e1a3c7e2867b021603649a380ed01d601640ac825b051e008c0bb81bf01ea3fdc5c4439f9b2600041c7873f0d1e1d0433d8019012a163471187ad1eed03162208a8901890e1619d833502010d0e001803d03d6164c2ab42fb858609ca16fc1cf0fd21ffc402916510264dec40042c9855a0aec47e42a5a2fa09ca119c2730bad08164d1819f046501a631893a4803f007c03482c883eb22243f780d31129073e0c781930fd1016e0fa8a3d0b86237a016c32f14ad007e016801f039e4e3402d41cf839e0baa0cdc19f04f20f94717401f805a007c02d819b0c9a1924102860c84eb11749ac42058f7a14f498a80070a92120c1638101040a293c25942498cba197c4c14205870e133c0b182eb012a110c10e859c833700b40cd84cf05d615241c3844300b6007c9bf859d22fa120a0fac5cd1479079e21c85a0839f016c03485490b5e166421a857a8337073c02d410f949e127c25082a081e3133c2ae406191a21624451405b80c2016c15f80f1005a473c2ae40f180c20a9402d4061805a016c602806900c20d548f3829d09460bac2a485bb040901860cd854900b60ba4196861d0c460cd418b8061005a01a400f8003033e17ec1cf80f1230e05b409484f5021e15ec03a844702c61c0c2ae916f015e1064882865903ce119c5ef88b1127a21446b281f50112353a0fac2691995079e45182ab03cd03c6003814b131203c4087c69d17f503c60018077000e052c1cf8481092a45b407882eb099e15740df916f003200f40c4807b01320fdc08782a1093e126c1c2895b16ca0f943d1820f03ea39c2087c4b7000e000c06f849d070a0f9445081ad021e1a7c8de8237107e0d0c96742378a4e05e2078c549000601dc07882fa8337016c016801f000e15241a8829b053a12a40cd8309062a189c311419b80b60d4414e802d053612a42a4861b0c3a0b7c27c4061805a15240cf927f057a4b7436b82750bd20c3c30e405b80d2000c02d819b00c201d421d8419005a016c00180690336018403a843b05d613441c3877104920184016805b070e000c034819b00ea10ec17584d10ee208dc02e805b000601a40cd806100ea07ac003801f005a10ec17584d10202133403b8387071e12040cf918717a607944e98657069e218c1fa82cb05ee289c282826b161d1416001838f166a067c5138e131a4e14545c88267108a239c8868b4b0a3632e217bc89511622144477880512b2257417b822b064614121fac00702020fd444a88b111de20144ac895d142e0bdc11585058bc2197c8b043f5833e28045378a27035a042c709826700a627f21a7c0070202210c46488d30fee0384537423780c200b402d8387000601a40cd807508760bac268877106a64d020f5c08f04410186016806900b6066c0f5806117ae000c1c3838f0a92067c13c82fb24821254268823705d50bee0cf8697069d01860f5802d00b60e1c0cd8069003e001c0cf82fb05d61334268810104f212541a78003071e0fd43158505136a14541bc8061111d14560cf8279119e23a42d389368a0b26e441343f5910e207403088aa869f33842a88cd285f7152411b427d833e09040ec8353043d07ae0cd80690a9207aa11bc4390af508ce7c6820d1ef507ae504857c83cb0bac24f8414833700b402d8387000610d43ac83f5033600b402d843505d613441c3800300ce00f49a0801f06a60d8c8af8bb08337001c00f802d00b610d417584d10202133425b838700061d64034819f0bf609e424a819b0252052c5e9814d0c2a10640588ac705f618ba0cdc02d00b60e1c21a855d00061d641fa802d086a0bac266838700d2001c001854900e2066c1a9835b05c6155c2b78621082a19ac27c419ba67e02bc5d8405b80d2007c01680070a92067c02d82210eae02541a88353065e0cf49d282750c46058c07882eb0e0606a427a918717f60bac2688495000e04042f68163000601dc13e91fd108a23ac464890111ce23bc47e88e9031e149432d85c9197103c6223936c80b701a400f819f013203c4094819b03ca08cc443883f115a22943e2818f06461494213823502ee1aec8de86730152016c40e81eb046e228c17b82a90e0a2ccc5918267163507ae452883f000e04043f9834f01c207ac6ac42338336007c04c82328687)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x354c20091c91d1504c60988801a30e20923fec01f1d863a1c2778ecc85471f3c0c282d9003e001c15184db0fd21ff43f681c1174e0a244758845026e3cc46b68f3b0802180c3618901239247c20e0c00709b6117c22e84cd05b2007c16982d51eca35ec794828911d621141ed807f11d207043e547fd8fd2136c0c282d9003e001c40082d305aa3d946bd8f290512083405188ad0ffa0a82400c7e9000e136c22f818505b2007c2a48ba70512200416b86031ada028c57b85a1118e268c79a48018fd20b645d3828909b6061400f800720ae36bc79d80a3026e0a8442787fda392100436147e985b2007c3f482d305ae3b323f4c2d9003e3a1c16a8e94854706143f48d5b0eba250c42c807f0fba0a8c04488b88547152411082a31506450a151d17d25da0b6400f827b033e0914386821d05462ee23f4c01f09fa1fa23f7c2d9003e3cd416b90608fdb479c8ea47e98f9e061416c801f000e152422f89431012216407088f70542479c57b91c923aa25e42d088b90112162491282d31b511f3e0c287a98f22007c27f82d904f6001c00187a9121e4b3c3dd87bd09d613bc2768ef10cba3732275c7cf09d6375c0b88efe8f9f37540b88ef88f7b007c13d84ff121e1eec3c882d90f7a3a5457e8d7a8f7b1ef46ba865d1d1d1ef62748e8d15fa35ca3ddc01f0f5a271c79d47ada6ca007c4e447a9803e13fc16c87930f520b5c82b905d1d9a36bc275817110b11ea63c98791003e13fc16c87e71e763a1c7988d6d09d20a244a1885911ee02248f389ce8f270b6400f82d305aa012c6bd4791803e13fc16c827b1e462e9c487878d85a64b1a3c3cb8f0512190c4f0478394b623aa3bdc1f50402076c0d687779212034c46546b18006067c9ab803d0d611dd61aa825126ad1d864b6839712551d6e2f08fee83d7000c2ab855d0b2609f40f5803c8e9b22ac458837911511cf645688b5072e22a216cc75d0e7a154c16c4715920e252c2ff894885b30b6438a801f04f63cf4833902709fa281a2a1c003032d0b663a6875d05b24ac40298f2a85b31c5400f827b000e067c7a0902b05b2243c2a193851c8a09e43ad907e8ebb007c27e475b84d6232a3aac16911951d3e2a88f468e9b067c9588f0c8e7b1c5400f827b033e3c347c18a071f311cd62a485a107f91cc611181028e2b007c7a5804f20691c3e3998abb14391bf622182ea84270f2c1c542118dfa084c1088fd68dfb364c1078da48df3111c04b46f7a23643fc56146e7803e4d9a0cec19d020d1b1e06481988d871b0c81492a11e5d1b0e36186b305b241e2361cf3f05aa3d6a35bc08d00791ad614492788d670b5c169904c8d630d4c0ec46af8f061a6e34d8aac8d570ef41b445e7841e179a1e6c01f0ff901e61f683cd00f11a9e25082ea8d4311cc7e0468b879a0e3a320d1570c820e92228c45122320e0233ec67d00511a16229911d155919ee329821d0b4119ae837866b05b20b5479e466ba2a63cb232ec2d515f9179e1498ab30d8e179a32cd36905d1195e31683a28c830f14175463384e20ba2315c3bd051d138e2718981242918a626388988c4f0aec08946238aa6395a30ecffb09d23fca30bc1bd07ee27aa30ac4810f3d184608481008c1b122407745e9803e2d9a2edc0f9030d174619791a8897712ec9c745cd90d621a400545c786e6460a2ddc52502ed16d6292817488cf0afc2334087899e12ba042c56114e9020e041898d010e2d42041c0830e4202141ce40838cda020c0de45afa3ee169e27b81528b1b121c53c445988e2126c22c45878d3615f64c580ec87770eec24c83a48af713443b845438a864224277907a8a8713ac27690828a6339cc0658e008a5f1bac12a45298662024a0f4c52903d2363a294d23b041a08447fa4515803e0dcc5b345058b6a1562262c22903a2073417444b98b0644ea0c6c18d21d5119e12081d8848708fc1219246880f15642ae844307b1101619486e68143131405042f58972358214ac2ad052904ee17a813a833711f40cd42ff85fe0ad21fec41d0cb10fee1fa879085630ac49aa41e3818e078a1fcc56125ed0fd606f92be80b7118402d43af884e2de211bc32b046d0e7e23093ac85f30cdc80d42a9818e2652147c4130745071e0e181c68507174c18785d6845309c431b85d48413031c08141c595120fcc0fd91df2212155458186b5002e45b42a18bf482c31e4c0dc40eb80022aba02cc551255d008e3a084891f8a008c0b780ef01d6042c02c8161008e38bc1448e1c82c333541448cd880b304343a084891f8a008c0b780ef01d6058408580591c41058624490ed073605661d48a88825709946c340f5821a38c40298e52804712243a090ed13da008c3a090ed0912439c00c810d018a0e6c07a8289073a08241fb8b110132025410081b9037e070c2ad8f9523be2bc206cc04f2071031608680c51fe1015602a8f1e818b0434054c0531fa501661448e4080ab013c7e940238e8243b492884890e823f1433d83f700aa01240298051009a0fe41fe80231c3a042c07680eb064605dc35b86bb237a44dc3398059075200a4012823901510166085873f0d1e00048b8838f08c203649a38c2105520be40b085310e0a016404a8d8a80b308a400c80c480471d04876800107360ea407a917105120a0c14784611c5e1cfc347874121ce3f1433d810b01b2) (ReplayFast.packedGroup 6 0x180427585531d7d180600f8ecd1d0e09ec76284ed09f6243a275c0070006205a26fce91009e3b1a217c2d9003e1f9c16982d720b9038e003800301c60502206c2bf0ab1088e2178706826f2e3c3218806825f2a1c20d410fa25606ea037c12f269a043c110812f0b26056c2068791003e04bc08792b900de0b6400386010446291c150878712fa1ed2087c06f025e001c09b840d0f22043c39886a7082d1036097801f000e20e49b88416821f137c09b812f0eba0b6400f827b09d60a2438586b3070e105c17584190932043c20646b3803e09ec097813709be13ac16c82890e161d7400388390f261eec35988f68e172394359c6010541038e48580e3259d180620b81110bd513ae3ae801f04f61fa4453890f0ffa08346af8d5309de359a26fc137025e1d74037801f04f6001c00185d917ee20549b18c0708ba1e4426f87e9259e229c48787bd0f7613ac106881889bf04bc3ae8007026e17649b18c0708ba1e4416c801f04f60a243208af711ca10363b088f6826f4d34097406f825e001c2a4813717ee2fbc0c2806f01f24dcc359841d0872166a1d8c8a911560eae1bd866a826f04dc097801f04f6001c001875d07561804967890f114e063c28d83270ef21cdc6b98d7b02ee35ac58c84e909be46f41078f531aee20e420686b3070e35c420f843b0872240c38587cd12260ec41c947378756007c13d86010e6e04ba3bcc01f04f604bc30083ab026e35b439bc79d02ad18060978137003e000c0cf86b3086e10d41c7866b17fe007c1f5c2d905aa4a221d5c137025e08841f5840d0d6610ac00f82210b0204bc2c992b90eba10ec21a83ab0fa224cc426893b126a04c418e851b031910ae16c801f258e2e9a1d5c01f07c6000c0978437071e19ac20f86c30442160495c820107ee0b64003842b07560a243f4810709021e8c0df8c408757211448088f70efe063c18e851b0cb6180c28183ab136510ae097843704424764620440d881a1aca098c2d9003e001c0cf82d50c06180478587bb130e1174273813111c50fae1108581025e164c00f875d04f615240cf890f12261e5c3d683e30a0610ac3ce87cd21d61de439b83eb0f73015c5e447ad803e09ec3d6812e8f2f007c13d812f000e000c96787970f5b241421a86b28f2f007c13d812f0f3a1e5c3e6479d88761aca3cbc01f04f60884097859312261d7448785030a361604003879d10720e1c48187970f53131c48a479d803e09ec3ae890f033e26da09bc04f05b2007c13d81370eba1eb448782d724051ace175841709a2135c1d242a58aa619aa09bc01f09fa04bc00383a105d6007c13d845d0fde1acc152813709ce1e7209bc8cb108604dc46d46b385b2007c13d819f257a3e4c7c484ef121d0a9616c801f04f6099415282d7121e13bc71a42a5803e38fa0e0c19f25da0a92098c2651be904be097813105b2007c0e087b905a60b5c82b8daf0802100c35987cf221e1ea23dcc7b923323cc23dcc793025d1ea656d82ea8383007c27e812f128607043b0c7930f75070600f84fd0ec2250c097813105b2001c22e845f07420bac3d48f3b1af63ca410688ad04422f6c098801f09fa1fbc003845f025e2bdc8f881c109521fa23d4c01f000e000c30186011296252457b84e70f72094c4684761928604bc09882d905a604dc3dd87ef109d1c363b085890e791bf616c801f04f6001c2f881070fd21bf447983fb1322215237ec2d9003e122424787e705a6416a151c01f000e13ec1d082ea825f007c27e8007003e09ec0018827259e241c098890f0dfa134409782eb0546229c044870d04220f6c99b8904842308446e7470d89a22fac17542a3a2fa0cf40a782cc825f04c437e84d1003e09ec4878907000e000c41392cf0a4a2464151832b044245f4386858111ca1ea43d986bd025e048a3d4c01f04f644e42dac5e1122904be06f92ed0656007c13d85b5025e200237ec00708be209c3d481070dfa08848ea91d90a091bf6098801f04f6241c485800708be243c1d380d7072e240c26b87bb0f221524453820f10421bf42ce4827830a007c13d875d121e04c43f787bb17ee246448380f901ee0e9c48585f111ca035c2f2882b104e450486c482b9af210047b14827940e13b486247ef800e061407c845e8263007c13d85490262205440d85a10fde241c4538a2d0eba243c792882120c241442778f349043007c13d820d1aee373c5038ddc9037001c2a48221070a2bd23f7c131102a15243f785a10f9d205600f800717ee040c404caf702011fbe16c801f10122e9c40a82d720ae36bc7d087ee902b3cc46b689a30fdd202616c801f05a60b547b28f291af6083c3f7c40311591f3e16c801f0fde0b4c16a8f6c8e1b152411092ed22fa1c342cc42a3803e09ec4838549114e168451680891aee373c6ee8a071b5104c600f827b000e000c3e782a3028204c43f6c4fd121d04c6003801f04f6061400192cf120e04c445380890fda36bc6b684ef1b491fb600f827b120e001c0c28003259e04c4453808909b6117c3f6881511ca03844048819940e357a40ac01f04f6241c003818500064b3c453808908be15241508af7239216845169225140e373a3f6c907114e022400f85491ace3674070820f11ca265c6ee413189b6001c00f827b030a000c96792ed0fda2394070813110130b640038e8d07f6)) (q (ReplayFast.packedGroup 6 0x3ec453821b122a17ac8ba92cf031e149c19591390f5e1ecc8aa86710d7a08dc06f829b054e0b0415e87050282232c1318c0881f718ec06a85dd016e1604037801f04f6080419484bf0eba243c28c91390f5e19c400f827b05d603542ee8007000624542f584d10e96050206ac0b700de0b6400f827b000e15240cf80d523ee246407d88a7097e168419482eb011a12dc3ae87cd121e0654117821711ca45d499d890b10720a9c15e86f5122a391c12f88ca842f007c13d80d523ee246405b80fb00de1d744878519114e12fc17584b70652160416c821705160a0489c87af0ce217dc48a4217803e09ec06a91f7123202dc2a480fb0b4201bc3ae890f0a32229c04687cd045e160403d85b5080903ee06a833b01f6037c0c340fb803e09ec06a806f0122241c04587cd084e01ec003800301f6288c348814110e2245411c884a81f7007c13d80d500de0244483808b23ee246405b858100f6001c4728a9d01f60bac5718903042e242c323873b01f9085e00f827b01aa47dc48c8325000e000c07c82ad028103ee00f827b01aa47dc48c832500de0244483808b0f9a109c0ca8523016e15242cc865b0b0201ec221843f120624143ae890f0a0614ec25d84c9121603e43fd40d5803e09ec06a891923e2007c13d80d51232001c00192cf016e01bc16c88a70132024c1b6858f0bb21d745e78653122612dc48788e506a60d54118851b01ce0fd4070899109a21fea073c01f04f623944538327016e1604037807b05b2001c001819f02f21ae435d86a30dc6085c14081b710e2130c0ec89a902810356003801f04f6000c96780b70b0201bc03d85490c76149c19580d501ce239415080df046e1ae435d86bd0d461b8c3d986450522229c04c836d0b361d7448785fd122e15c4446822b042e03ec723890a81f702dc03782eb096e007c13d875d121e104c06f88e5000e000c0cf848101f60e1c24e81410eb2245437a80d70576044c8ff8f128523001c00f827b00064b3c037807b01aa039c47282a101be08dc35c86a30d7a0cac32d818f016e067c19a8a4704320a7498a80fb06b60af44388141122a232c2658627056246ec00d888d104a1f3403281fe81cf007c13d85b481ab001c00f827b00064b3c1958527016e1604037807b05b244e43d986bd046e05dc06f82a111ca0a240278ba6816f01bc00f827b000e02dc48580d50522241c1d386010ca224642c180e711ca041c2f28f031dda0ffc77b4583803e09ec3008651016e242c7238601003e1944148827b120e01bc35981810b063dac027905e8b072464516858308ee244a359c601003e194413d8291120e03547818187067628b2151c01f0caa48649cf4291816e0a8c2f7801f04f60a8c48a80b7121623942f1806f000e0a440838091114e02dc00f827b000e1d7441c87910d66243a12fc65f04ce097c9784291803e09ec15188e501aa0b641fd804f05210a8e06a801f04f602dc485806f05b2001c001819f05460244046833709be229c3e6865501ee08bc48c81410cb60ca4300829d262a0af4438803b122a391c465801b0e12097c6374601803e02dc5f942a384fe035400f827b016e242c037807b05b2001c00192cf0a420a8c32a8919065608dc35e87b309de177489c875d10721e44487929f0f7513be0038a9505410a8e00f827b016e242c0038003259e148406a806f00f60c5c1a98339066a05e448c88a706da024c35e87b30c020a8408182a30986117c48784ef09ae1572277c06f003e1b3c3c887bb01ae1acc1078487274e3d9c27790c28c03007c5f940d5803e09ec05b82d901be035414488e517e60a8226fc2a124e617aa073c099066a1d5a06ac01f016e001c41c8790816f007c13d84df114e01bc06a82eb01ce111c22280b709d709f42ad40e7803e09ec275890709be229c90c891900de01ec0038003153a02543e6818101ce03e423b88710282244c00d8583072513ae06a82eb083e007c13d84df114e486448c865b00de01ec0038003070e10ec21c8435153613f448187cd12262414967890f032a08f4281852709d61ea48e144eb8a92067c3dc40d5803e09ec26f88a709a2133c0f5801f04f6000c00384d10282137c4539219123203544728325055a17b4266935909fa117206ac01f04f6137c453833522ea03543ab44df80de080426f917501320db41c384eb05422bfc20a44eb89be01bc100917501320db40f240d5870e03541c384a3262a157226fc20100de007c13d84eb0ff6134426f825d0bb60bac19f860089bf007c13d84eb0ff62394100806f05b20a240db84df10e203e416384c3012513ae00f827b11ca0c8403782d9000e042427581010302195448c82ad05d6180427e828b121e17b4359c01f07d2298c10790dd09de3daa1f4d055041e432a156c0df05b2007c13d84b70942128c24e84cd099e13ec2a189151206243c2f086b307d20ab47a890ad09da429a1f4cf59218213b485c42ad855a0eb41f446b3852a3fe41d6900489d7007c13d88e505b2001c001819f09d60384144828d259e49cc3c8860105d6133424d85430d4f46e47fc4601803e09ec48c820109fa243c7928a2d0b0a241c21c891289d7120416c801f033e137c7428ebb1d2e180412b86f10aa615443a38ead1d6e1e042758eb28c03067c74b82d904ca378226fc19f09be083c74c85511d92) (q (ReplayFast.packedGroup 6 0x1f3c151897e81cf007c0bb80e7023613ec3dd88b88237007c1f580b681cf02dc0bb842f07ee04c4037807b003e0c6c11880e70b02104c36184fb023608543dd86e50dc22e1c89086bd0ede12140bc8859011a43ac3ee40e7816e05dc217813101c6063c00f87cf0b0a083c0ad84fb01ce10dc1758bf309a619444ef40e781ce007c05b81870549039e05b82d9003e067c073418780060e3c21a83a5082905de09880b700de007c00380030eba20e422e8387099a0bac12e8411086a28ac3e7838f0cd605dc2c2893b06f624aa0bbc0b7003e000c1c783b0826302dc00f81770262038c00380030eba20e422e8387099a24941758435126a0e3c1d5413181c622f408d801f026105de07180b700de15242ce89450f9e0a8c216413189f61eec4b8411b83c202da073d2bd1e15038e2d6818f016e007c071813100de025c04d809902ee1fa406a82eb05b2001c0cf87cf054617ac08d855d15960ea457184d709a6294c1eb827f26760d6c15e91870bae018424a886301ce0f9208dc0070d22041408d84c2826301bc071809704a202dc0bb87e90132060406a82eb05b2007c2a484cf099a128c8ba91f70b421f3c231855d04a6018416182e901fb0c3c079406180c2238a071c0b702ee1fa403780d505d6038c0498131093a03f2071c3f7016e05dc3f4806f01aa0bac00f8003033e060451080e308261b0c0c38481099e1d6424e866b085e26dc8904187816e007c361806f011a0fdc00385eb107210bc103818f016e0b6400f800700062764082827f26761a441ad82bd0076061c37d83a909a61dfc1cc85d70faa0c6c38e8721230e18e4377866d092a092402d825503760bbc0e34187816e0b6400f8baf18b6318c1138c6081c701bc06a818701c50796348855c830f02dc03781770fd2035417584a1082905de03780d505d602dc00f800701be1dd40c383f702ee1b0c60383c50eba19042ae845d09a21ac40468130830f063c16c828901be02dc037809906c249cc0c387cf066e118a0bbc0b7003e001c0bb84810327122441c842e82ef063c16c828900de0354175817716a206fc0b786810261063e05b82d9174e0b4c21541778512043a098c06f01aa02641fb809301fa02dc00f82eb099e000c3ac866b02ee04c426882d9000e10bc27d818f02021fa425a8133051e10ac1fd87cf114a23dc10787ba831f01bc06a809907ee024c07e80b7003e0bac26780030eb219ac0bb8131090209fc1508aff0d861e445fc810e82630bac26784d1090202dc16c801f0006067c08884a3093617b436187e9085e13ec13f81330856043c89081bf1c8604c40208c6282ef007c03780d50132024c07e858f03ca194207ec01f01fa163c5f9865081fb0bac05b80070bd603f41d081030fd20506150813681fb17ac17580b700de007c00380e308261b0c37e84ef05420d4c08184d701f7130c2ae40e7877e0d32071c6410829035621c86f8816f01bc00f827b016e035407180fb0c9e03f425f82eb01ce244c2c7809924e6128c0e440e7803e09ec06a80e3016e01bc07e84bf05d6386c48484b711ca229c19085dd00f60b6400380030a92168c118859d0eba243c22e8791051206dc43881410f9a023412692cf0a3605e407386b9058619c448a8b291195050600f827b01c6239416c80b700de03f406a80fb097e0bac70d80070eba11743c88289121e1984484864f0bba026c0ca843326ae0bd4251890a81fb007c07180b701aa03ec32781c9003e09ec05b80fb0b2e241c2c88913084a198406a80e311ca17742c0806f00f6001c0018915055e03f49678095031e149419181631206478c26387850f1e1ce48de8765081205dc27087ec81fb007c13d80d501f6245405b8597120e164448984250c9e17742c080070006064c2ed8707028103ee07185ed01a9038e06a85dd016e1604037807b003e09ec003800301c60d1448a80fd15ee45d448c92cf01f6149c453913904361ebc3d986bd046e037c14d82c12502050207ec0e301aa02dc00f827b0bd603f495c858f114e08c448940fd81aa02dc2f5864f01c601bc00f827b01fa137c14d8099057e1644438823b122503f600f827b120e035405b85eb121612f407185dd0b0201bc03d800701be03f448181ed0326040c9bf870083db1524453859d045a15544384193816e01bc00f827b0b22022c489823d0f99038e06a85dd016e160400f827b000e000c10b891915ee242c48a80e305f249cc0a0829704720aec0c9927301be197c25e80d5016e193c2ee858100de01ec00f827b114e12fc1758223120e07b428e82e905da03f44818a5309a613ec484890f0f2211343dd84930416287c3a940fd8a3a0e5c07e8751092d088e0c9927301be197c06a85dd016e1604037801f04f6163c046875d12261f34487843304460bd448184d31211038e00f827b01aa085c48c891515ee242c25e806f016e193c00380e30536040c11280990126163c2618558844b03542ee80b70b0201bc00f827b0b2e164448380951226130c21288710db60ae2071c007003e09ec00192cf01aa085c48c89150cbe2bdc48585dd016e1604037807b05b20a9c16082bd0282038c4658225064e229c11cc5970b22241c48984250e0d0896290818f02f21ae48de86a30e0a0984112421781aa177405b858100de01ec16c801f04f6001c001863b0cb6) (ReplayFast.packedGroup 6 0x163c51086b70ee24e0c0c9c35106d5063e0d68769166e2272037c06f268102c603780b1268105de567817718e905e60b282e8816305e417584d100de0084100801f00061adc2ab818f01620d040c3c58f0ca102c61a882eb09a21dc400c819f066609cc17584cd09a212dc03d80370252007c00380030bae05b431c814d092a02dc22580b103d60b2408a81870d3e03848de91271201063e0bc82eb09a2000c020806f03aa1dc435b8019099a12dc03d8037003e001c32982e905da063c1818309060e053424a80b7089602c4288819303d7201402d82de832700dc09482c9030e14ac0708822831f05e417584d10006007c32986b70042080401b800702a602dc0b591cb0829061e003800310be210c429886101a611aa05bc01f09ed01be0108201006e001c001835306b604b403780b702f20bac26886b70ee20daa05bc037003e001c00185ed0caa12fc17584d109361adc2d3406f86a6007c03785ed1442155a037c0b700de203c3fc812d0ff60d4c00f865302f2204c17585e1099a20142ae82c30fee175c12985c9211d01be037855c82f314f420784b282ef2b3c5df8c4680df04b41ad83530042080400f82c30aae035451082eb0bda12dc26685d70c7201bc0a08acf02b6023c0858ebd041e4e3476b415b97224adc8ad414186b6007c2eb8639025a0a9c47e88e51192240447788ff05de17242ff850b2341023e00f8777011e232447188e105120a2c2ff8f08811f094c06988ee80df01bc04788e51196242406991fc811f01bc5d3801f17360b5475d810b1c5901be7558c750216387a010c01f011e22a4010806f016e1fcc0a088a50aba056c1a982c3025a23042ab88a3114e288412988c70bda1d6a0adc01f033e07641aa835d049a0b943e288a7003a2e6c63a4141833e479c96a855c81c704b4196829a80df023c454807b006e04a4001801900de1adc3f9883f099203840a088a481c30c8c070840b225101be00184d105d610ec037402189020fdc0108bf90f45023e04781eb016f40640714021804202dc0ad8ba7003e13dc366816b89321b3a0adc091006e001c0bb8152816f008400f88a9016e056c45280e30fe605ac20784130222194446088c70bc238ac75c810b18f905ae7578c7701c2007441f808d0f89038e00f84d1024a0bac36784b306a6104495340b780422e9c00f80e309a202dc36788a716a63f92071c021174e000c35b877106da09743ac80e3008e3422071c4cd003e000c24c80b109ee1d3445c861d1fe10086010801901c601ec01b8129003e000c04788a7115202dc3f986b70992097441f84cd118222c415d938d2702231c89386b90ce21a8c39285f9022a11a41d9412d803e05e205bc07b006e04a400f800309a20bac12e8439086a10ec0bf8147027a22f401f87c505ca22e440e8359058e19bc17685bc811f000c047803d00df027401f402181c6007c0ad80210a7a104420784b3025a007c9c188a68043056c00f82eb09a205ac05b849900de13dc0bb88a90fe622945678021003a21a43e2824d22de05e61a9835b05c905de00f8091163902de17584cd09a2067c05b416b82b6038c00f85ed2572229c553938282b7007c9a6815b065a0b940b1c35b0535038e16580e3269a056e150813105d612dc24d815b03d60a842ee88a911821fcc3e282bb086200748d3415b806e007c003808d0b4d050615081310bba007c57b807b006e04a400186b7008200f4388843b0e0623043f988c7107e2e8415d9127242e17da098c4d102374d2c17540e3859601bc00f800301c6134417584b3086a0e3c08d88a5025b4ae42f6411b81ce067c09640e3859601bc0738003033e038c1758411087210d421d838f023604b61448f970aa6419208dc003007a13ac45240e3859601bc07384cd01c607ac45240e381c6023c04687f301c220fa073c01f1da23b0416a8eee81c7000c0cf803d016f01740f588a30bae05a2037c037003e001c00186cf081e126408884f709a20a840a98091011a1adc45487f3114a1f1400e8ace806f007c00182d900de02dc0c780e3040200dc1fb808f02361fa4144812d0262120439586c30d9e103c08884d1054200f43e588e70ff200740734131825a063c16c80b702361fa414480e3006e0fdc100801f000e0e9436181930e5504b60c782d9016e046c3f4828901c601bc01b809107ee080400f83a9070e1dfc36186cf0826135c5f981408237038c037803701220fdc100818f016e007c003811b07520e1c083810304fe135c3bf86cf0d85046e03780e3006e023c1fb811b0402063c05b801f00062bfc361812d09021e8c0df81c3007e039a096c06f01c600dc048801f257217ac523411b816e0b6400f819f257a0d2c51240e7816e0b6400f8baf2402315201bc0e300de00dc10d8201031e02dc00f80e7037e046c1758bdb15b61b0c0dc86c90e3e16cc00f84830aae0afc1d4853f0391046e07380e300de00dc10d8a87003e15240cf855507ae133c2cc84670391039e8f7803781c602dc037801f054600dc1228477023e0d441a98335012a111c17580e70aba0f140b18a530dfa1b0a073c0e3031e02dc03782d9000e09f42618019020202bc3f4816b051204dc41187f911fa211426682f3025a1b7c477403781c601bc07380950ab209f401b855681cf2944071c0b700de152407180e70b3a)))) (q (q (ReplayFast.packedGroup 6 0x455428484b911d215bc47d41d7a76a06b60cf8289161505d62df801d006e04a400f8007000617ac277810712fa04bc09b8f091d963b6c75c82d5122a1fec48588e5259e241c604851d050e485c0ba4193803e28ba03bc07705d506260a08a8f051a02aa08dc01d0132067c46484630146046a0a0c8c7118217844524131851a019e13288c880c300740cf8bc30f6a01840338a151fdd01de03b8131003e0d4431c835506a6007401b8007033e050460384d3099a139c238820909ee054c2e8832d0666026439a8e1b026e25f47538eed135a37ca0a0c01f06a218e41a9819f046501de00f83510c720d4c0cf82eb02820cdc19f819312fa00741d38189003e0d4419d8383006e0bac2f6817d066205fc098863906aa000c26c803d09ce11c4060855717f615c427b80771ca2298c00e83a7035a22840618bcb106a23ac45288e907b60fa20c9c01f06a218e41a9819f0e0608ca0c4c01f06a20bac31c835506a6067c0ec855d0283134c1194131803e0d4431c82eb025f135451b412b806e007c00383330b5d046e0958d4e821f4ad46df408d80a6409a00ec1890282000c046804103ae046c00e808d078e050429e8037021e05ec097405b80b604c446941878f7e35441068e28821f064c00e800302820234020819f068606fc08d83c707ee00dc00382090202120441e84cd0946127413f931527420d440a58b270bae05b4032895b0336043c0b4408d8326061c0a0801d000e1a1c04681010aba065615f933e8327046c29e8141003a00dc003800303261344250803d032a4cfc15f810102f64e3420d419b91a6232c451888903b628020cac1410ab9064e0c3811b0a7a050400e8037000e0e940c482a90412041420d858f0bd607920c4c11b02824d0c00e41878282155a0bcc99302a5046e0a0811a82ef0d541ae82e482bb0d541724141886e0bac01b801d070e135c154864126c504ee07e82728263016c51e85c512b102c62f585d7022a04c404e80b10bbe22d2098c5eb0bae242c72387fb0eee39fa08ac19f1c7640c41328f8e816302c47f6820d1b7102c600f819f05aa06947e6409d803e423c86f82d520c500e646b88cb11a6228c80988e311c2016c18d850b0275007601c82a1003a0e1c2f583390536007c5f9858f081900e600e83870bde00741c3801f013a06fc01c897d030e156201cc09d007200741c380b10282294c08a83d7026105065dd801c8163007421b80b105d60f5c00e40b1813a00e400e8437070e007c05882eb09a6294c47781310c8647dc480814111ca055c27b88f682af180c22690d8828300dc00f8147027a26fc6ae4131833e3ae475381c318a502c600e84370e01027600e843705d600741c380b110de04c44be87b5120200e447e84d7013a1fe4321818b011a02443e588a5045e155447d858508661c1a098c437003e176404e8652816300e400e8437070e007c05891f705d625f43da8a53022b1904068ca35106902c601c801d086e0e1c00f82eb09ae190c3da897d0bc6194c440809d833e0d4c1aa809c8073007421b8387003e067c01c896d0bb217bc0e4818706a60d54877887d013b0f5c0ec4039803a0e1c31d897d003a0e1c01c887d013a18ec2f8843701621c0406140b192c200dc00f8007033e05444df89f311ae0c14184889712d6068c2fe8fce8073027400e83870c7602c44be80c309ae00e499240c392c218ec2f888f3003e030c4858603212640941448f088187258428c863b0be223cc19280370252007c09e8137163a21547658eb902ea22d41078b08816310dc01b801f000e067c0a889f3025a0d740ec83d705d5027600e83870c7617c4479843705d625f426b84d3100e253404e882f01a239345c88e2a813b18ec2f88037028a04fc485813710aa3b2c1688eda80bf1f6449084311262000c1c780370252067c1cf850906f2017c44b8247229e07fc1a3831311ae20bc3b1896a80bf196c0ca801f00be08d41788d311a0e34cc31f828480df17ac1504067951a42041f48b0c804325f4765804719d9007600e83a50aae10e42d68414803b157404e811b0162133425b853d00de0084001883d006e04a400f8007033e007499f8019007a0d0c2ab818900ae061c06190bb03160c5c1a882730bae18e40339293092a04c4288815d022a2c4a033c2490bae00dc003813f0b3e019c22e84b512b60e540a081f501a62804458895d12b2201447789f7045617848b040d38ef606b445880d3114505060cd815b035a239c47482c9085214d2061c01f0162007499f8557030e000c010853d007a062402b81d506860064266806f107a001c0cf80c302820d4413985d70c72055c5d1859f08ba0d3c17b8a271402012c6a54157899a12dc01b8129003e001c0a68495026214440f5815d022b0b2408a4141806e007c003800305d219bc183814d00ee04c633b849909ed030e01b800702960d040bc401d8162133425b853d00de0084001883d003e0d4c1b1917d025a0b0c0c5865303ae030c2ab814102ee00742d684cd0bae14f420d813109320d3a00ec8a90fe600743e2413185fe05cc1298156816314f40378021093e17b4553841a80df00841508557087204440974021806e001c001819f0042479c07181310aba0afc0ec829b0d6e1dc40c9402180de02c40108201006e007c00380030aae035417585ed09a2) (q (ReplayFast.packedGroup 6 0x4c8a050c4b70baa007400f800723ee01dc1d3845f12fa2f1c8bb82e7011e0b244b4896b12da20bc46b89610b8a29ca032c021006e04f401985d5003a067c17584b701a617742f685ef1c36044424d91f50902016c2a1809700ca02844ad8e611c76267470b8e5723fe063a032c19f0622019427840d3806e04f400e801f000e067c8fb8077074e117c4be80c3011e1ed4269848d22b200e413280b6811f00741d385d505ce2f2c0ba40218066007401b801f000e1524010814d02a62c74096830709ca0b942ea8333065a17b42d0810100c200742a485a1013205040b9811b03120a2c15582051346326a010c01f00420bac047849d09ed02860cf82790336034c08a408f80420bac047801f01ce0a82047c0210e0600cc0cf85d304f2016c0018197011e188c70b408f8066008438191cf05d6023c00381010ba6067c13c805b003a0e8c2408037003e12540a281310142039e24d84f68143067c13c801d003e47c404e809901ce028409b8ed920ea36e41498082826f02840cf827905160b5408a88c8814304dc5d3408f800e04040cf85d304f2016c25b8003032e092400f85ed014202dc098808f02772e9c811813785aa3fb2098c7770ff5023e0cf809d011e143a07ec55320d5023e145808f0ff1039e00f819f21223c1c0988fcc816f17b40cf85d304f2007c05b815b11fa23fc4728901119217142ff8e80816f174c00f8ba71c52387c71682d5137502860cf8279006e051424a80a100ae02dc0ad91fd1c3d02de00e88eb11fe240447388230602144c29184230f15028605080470147012471a40a1833e09e466a8cd91a02056c464402f80a6378a010c037041200bc05081370bde00842f78037003e001c5ea814b03920d440b640a1806e001c07182a1029617ac050816c805f028c01b8209000e02dc07182a123ce052c2f58165067221e401782e881c3067c13c801d074e21b45d68168816f028c01b8209003a0e9c003819f026e17bc05b814b025a2f544be82eb1dda37cc76d8ea709a609949809296816f17bc09b8033014600dc104801d074e007c0cf814502ca02dc43c81c906a609cc2ea80e101ce1d52070c01d033e1e0c94b8a7716fa4e4c8fe40bf803a0e9c0cf8bcc816f17bc09b8037041200741d38033003e25f41758eed1d963c2476d84d305aa1c5448183971215028e003845b016d028619c816280ff007405f8bab013101de00e8007099a09d202fc19f027500ce0198077032600dc003819f00be054418a807f04e6007c32a82c323dd01fe00f800700ee064c01b805f02a20c5431c803305d619542d885d680bf02dc03b803305d6007c32a8a53150d00ce03b8193003a00dc03f80a30bda075c019854305d6133c268805f01be05ec40d80a101c23704025904081c3028c2f6801d0a9200cc03f82eb09a200dc03b81d7099e017c0bd881b0b42150c0c980df0142067c07085531f91038605185ed006601fc0eb8543003a0bac267803700ee134402f817b1036064c06f80a101c203f43a6820f14c503f601982eb099e2fea070c19f0d4d028600e85490b42007c0a0817303d20284070828b174e0b5480f89a31b39028600e801f11d61fe447e890111de239c23184230592197c29180a106f2208c47483150aea15bc31c888b11f616fc115862880bf00742a185ed032600dc003819f26b2117409f815701fa017c00e83a30bda00dc094801f033e175c24a863902b60bb418988eb0ff223f448088ef11ce2324411888b08460b2432f85230b9205a428680a102be1b7c0d186671cad03f60cf855d01fa125417e40fd833e03f417d4157964a055c00f819f1f3e3e447e781ad05aa23920abc1570aa639620abc19f092a017e07e92b304e500ce0f280a312fa075c003845b003a0e9c2f6807f00ee064c01b801f05d6062c019805f027e1ed406180d111ca2404477815711ed030e061896c80bf007c01b800709ee0542019c97d0bda007c09784d70c7215741018a69062a0c4c01989c5121623cc4a6896d17f6017a0f2c0a318fe0baa0ebc0a3000e1c0c36a80a30e0625f42f687b501461c0c4be801d074e007c27385ed00ee064c0cf82eb03ae134c0ba81cf252e07947f78f7f04ce40820f2c19f02b60a24847826b1f3d076e00e83a7003e2e9c41a8fef204a0b5448541d7803a0e9c003819f05d61b2c269847109aa04140ba81cf252e172c00e83a7033e47f41298265202a242a0e7ceed200a0a2483b4175803a0e9c0cf88c90f06398c83b82651f61028e03f807702ea0afc0518b8b05d505d614e829b01fe17aa051c01f06b60af4044c5d70c7101fe03b8193006e007c003814b062a18e417581750e06175c03f82bd053a128c14d407f803e001c01b819302960c5431c85d702ea150c26884cf096e16fc00e81cf00fe03840eb8089128e17844a54089803a1524051807b0112050410e92230441075e42f85e110c9028e18c8037025216ec90b80a281c324542f08918814700dc09480a3101e038400c805c81470abc2fc407f803e001c01b819302960c5431c85bf003a04a447587f911fa239448088450a460b2403f8ac116021ae203fc845003a23ac03d807f0146450c3e541cf800e04042f6801f006e064c0a583150c72073c00e85bf164a075c47587f911fa239448088ef11ce148c32f8c09063e108c3c2878f0eca) (ReplayFast.packedGroup 6 0x12a41fe87ab0ca225fc033807d005601be6cb8c2b1b8e043c6ed40679052008202ec02d0042007401b8733143a1d5c02e80b306a2441a02fc031005a007401b801f000e15242cc859d067a194c25484f700bd01961ff83ad1235016e16d8dc68063001c01680210a7a0672016c0210a7a00b40188363024d00c600e80f9006e05f407b817b0042007c10e80310be22fac32a4031806e05f40bd821d005a067c922801d01f20e9c07b8021003e47dc033803100b6366c6cb8d9d1b2218f44bf894b08861c3202dc03702f603dc07c802d033e49140be821d003e47dc033803100b60182018c03100b601940379205041a08141458c8b038621ba037c8c71e9e2292032c19f1976417c4e58fc880b700741d3802112fe118c4d18443118e22b445a873d0806179485a4031803a0e9c010803112fe118c2218735051637246d6820f0e7900c60cf8c2b1bb6361c6db81c3051621ba016c0f9006e05f407b817b005a17c4018821d00ce25f402d4061974e012c6cb405b803a008401985b712fd00ce6ed804b20bd00c601080bd0006075491c402d803e0722010c02100ee01fc03780650042007c00385ef005a0bac32983a1025500b6016806500de00842f7801d0a9216844be803102460b14030403180ca01bc01085ef0066135426b812f1476016c05f817520420a24847402d80ca01bc01085ef006200cc00f8007000645f40e08123162a0f442ea84d700b647c42ae917112fa00b40ed81750286423a037c065011601bc16e802081170084160807706720a6c03fc11905d501de01087010042080c1754067803a00dc00f854902fa19ea032cfa5004100c60108fa50061017e58e815280630084380805f0042007401b800700ca17bc2f582c106720a6c0bd8733143a052c01882eb02ca046403f4065803a00dc033806502fe0262032c067066a0cf403240678042019c03282c1267613ba032c97d00c9019e00f865280cb00cc01b879f00ca017c0108067121625a403b8b310ba625342e1809c80ef25a42ea807680cf00dc3cf802114d20baa032c01d074e25244b5892911fe019c4c1405f80ca017c02e4067872e178c0e74065825a008400e80fb012d017602e801d065e047c3ab405f80ba04b40108033003a007c001854900be038c2f780650b4225f41978f6905ca1754183830500ce022c175807109aa4d3c02d86971a85019e00e812d004203ec04a4065803a007c8fb8bd5163a026202fc12d003a008401b817b0e66291c50e85eb098616442ad405d803e05da015c01d033e361c15a8d851b060ffc456402180660084032827f066e00ac07182a105360d6c15f82bd00ba0bac02f8b8b00b5017e25b85d50bba019c5c5805e80cf007c0cf8e4b1c7638a47408e1705aa24543fd887103861da202fc037000e1254098813f02da117403380f100bd019e001926680bf017c047801f01424dd40338cc0814300741d38ed920ea421464c84890216201a033c05f011e4dd416a8c8c80bf007c0cf8f9d1f9a0b547c7405d854200e65cc91f50bd500ae032827f004200cc00e803702f603fc1d38039052e00ac2e9805f00b601749838495027a04c4033808f803e04ea033d307003a019c047826526ea23446168ca9080232c2047c19f1b12012c7c74067a0fe01346dc405d8056019401082eb01fe0f5c26c402b8042019407f8039052e177417584b7003a037c0198249033e134c033827909ca16fc02e80190056028437f880710061ffc408808f0fc90286124801d128e20c44b489271306023e28e85131cbd019e03280390bba00dc01082eb096e007407f83a702f60cdc0198003033e1754173808f2286476401e86fb10c6019a047c01d00ca008407f83a700661754173801f066e00dc01c85eb0caa0bac25b817b01be000c2a4819f0b3a023c02080e10d0e0adc5d4811310c61a9446888a30f9219cc1d7408f803a019401080ff074e00cc2ea82e70072177401b82eb096e05ec06f83370252000c0cf819524da093c00c803d0182015c0b2806702d20acc5bd8113019e1ab45d24067803a4a5c46888df119a0aec21191a6807300dc01082eb00ca03fc0bd8033003a007c8fb86912676206c09682bd1716175400e85490b42001c001803900b602c46ab8877110a16242e64065804200cc00e8037003e001c2a4819f00ca037c0bd810505d6133425184a10ba647dc13c881b00b61684033813d0e6a4c1c098809d028204dc8118fa121b5019e0cf85d304f2016c24a81871c7501960108033006e007c03284db027e0bac03385d5011e17bc70d849b0902016c24a8e3b1d022674725919f1ce5023e033802100ca0bac01b813f164200cc00f91f7011e1c0c24a80b6811f175400e83a712fa2f1c26982e7017e05d4072890b12d225ac03bc8d70b8a0272033c02100ca0bac25b8037027e2c84019801f033e09e407985bf0d9611c43818c071c3647dc4be80671616076c00f80d10512242c4b5896d0bfe424a033c7f911fa23fc48088e510460b2429c4065806600dc00f8007033e019413c85d305d6134c03389bf02a1019e95984e480cb0084032833b0066007401b801f000e067c17580d323ee01dc05083a708be25f409e80c3011e1ed426980d1091a456403380b681a7007c2f685ef0caa133c248406580661754010806505d6028470d805b092a))) (q (ReplayFast.packedGroup 6 0x4e1c2ae8353057e0b0c2f683570baa183c32a403180063c447a08dfb1e42316c0e1806700622c1413f826506e217b40a4801f22d619547b28f3106a20d4c1aa82d504e6076452e40318062017c2bf806680633d8c7908f41051600c4788805f00ce2ad48f684611eaa121c6fd807f84ca46ca02fc0311ec63c84033805f1e8201dc03f8f5480ef005c787807680ff00d40334077802e1b6422b8afa80bf3c8462d8f6300be3c42033cf4d00ee01fc0338dfb26064b347aa803108ca003c018853713d2074c575830b0ab2157412583a905d249ec53c8e8d09020a642f7407f9ec600c47908f4d00ee019c0408f55001e3d0403f86d88103000c1b9800f0062043400540779e9a4c0c0338f4101023d3462d8f210062022c03b8f55075a1ec453c8e8d0902025e2f585ef06720a5c047c229098a0ba42dc855880ef01dc13f82890bde12ac746408b80fe00c2033c0671e9902067a68f6318b602047aa85531e2200c40868f3106e6000c5ce8cf2810300c424383ad14f201fe2328dfa80ef000c1b981490f4a3d7c7b293171e6100ce001861e806300cc018807680fb000c2a6403380ee3d74064803306ea117c3d284fc80ef3c447ae803300ee00040338f4d16e600dc03cd1eb0c5a2b2203bcf5d1e2200cc2a98f4d25de00da037c2830465019e2a98f1080673c840378f4d1e82000c0198f6100ce15447888017227e2b542b680771361019e7ae80671e8101de38183cb07da2fd2037cf2100664c0a033c28b05123d8c2548e8c80c345140dd405f80be37ea019cf5d00c23c44019806680cb1a741c84033890201847888f411eba01947b184a91d1a0a2424d803300de074c0e5855c80df0ddc7aa8c5b080e0eb40df829e80cb01847888f5d09020194033cf4d08e619d2032c0031e823d741ba854d00ca316c29b81d30ad21562032c28b00663d541d6922f07121c74377825903c23cc2030cf5d00c23d8c2548e8d1e820a242a98f4d08e62ad46fd937518b501867ae85531e9a11cc55a8dfb18b6017e0e191d11e81017633e86c880b705ac1d1403380663d0201bc5511ec100d600b8aae80673d740198f11079a2d8c2b08f651ebe3cc40138e8d263e3c82019cf5d006612642a885531ec23d3423983bd156e4c4c1c540338aa23d747b085531e9a03ac97740319e823a347908ab1005733cc798402189022fca00fc003228d00768f9803c80371354269803c800f1154924400380be008400385b3000e1604010841f003a00dc00f80030a92067c2ce859923e217742ac917b00c201ec99b8557088a4dfc4ec801b00ae01cc09f802b006216948e087730f6e4a043f04031a752008420f801d101a25144bd84dd12e100ae49a91c10fa1006e0108549266e25da003c021059a0174030802104fa001c2228076800f006c45e8007003a00dc094801f006a1f1404b818b0caa20fc03e897f237e231a00dc01b0042080400e809701aa019a00dc201000e008400e801f17d605cc02f806100b600ac0328031040a01bc222801b00fa070c85d8ba7203e0b54019406f80c2001c00e806f00ee01f401a818a80ef0644010406f8042156c22386fa8037001c010801d088a01f40c58035003500c602d805f003a08040108beb056a02b401840658042007456c405b80be0074100802117d6007c02d897f0caa0d4c1aa847a80b7268c02f801d040200845f58003088610fc1c7805a80c3001c010853d125a049202fc0210b6e00841ea85568067007448380810f9900c600e820100422fac0b98007003e02ac6cb8ddd1b520a24016c2d5220500ae003801f185631ec6458cbd0cba3142003c0210b6e001a00dc01b0f81001e033802d000e00ac010841f003a00dc00f89d9143a08844bf855707820f2c1ea83fd006200cc03e801b02fa1f4c3e087c50fc61edc3ef9149045a148c19482b70ede44d48aa82ed0c8a0b9416787cc8067067c05a401b803a006c4568869185e329c2008cae80370074040880310ee006c63d820d191500c6016801d006e2874010802b0442001c4bf80310aae0f041fe83d50752067c51980350b56091c1ad812d057e07fc3e185ed09e6015c01991c100c20504145808111d500d6010800306a60d54956916e800f007c32a833f000d00c601093370f4d00b6010801d006e15242cc859d067a001c0bd821d04820b32003c02b006e007c0038809041100ae010801d000615240168031022e00d421e843f088200fc01585990b3a0cf40a7402b804200d4220802d003a0254110807d00be14f432b843f0055017e0108079006100d6018802100061a2c016803100ba0074010805f26fe00d41e18065044201f4015c02b00de25fc0d5406f805a00dc00f80070ca219549c0829902a6041c25484f680cb007401b801f000e000c2a485990b3a4bb419e82e523c2052c03a816c80bf00740108aab089101762db8020806300b4010853d006e007c003803100ba019425484f700bd0196010843f00ee111c221853d17ba16cc00e809500060e3c1d18481003e08841fe865100fa00ac037801d074608841fe8003071e118c02d88ad0e9a0e341458dc080b700741d1821100b617cc03281e880ef007c1b380210a7a00dc003805e80bb00b4010853d006e001c02e805f82a604b4093405d80be01741108031090200b400e801f000e000c27b919708aa) (q (ReplayFast.packedGroup 6 0x16a121c053255108960299066841b083481342099a8a012486841ef80a6429209dd039026f012468940ab819602ac013413580a6011c69f411b940a3e0a056c54f0aa63e3a03ec2d70bf618f403e813503dd01f6146863d149a47dc54f4027823604ec013807d1ba5009e09d811b1b6a009c1128d5f051a04ec08d8137002e364c1048ad4804f04ec08d80ad004e357a056c13b023636d41468da5048637548b186eb21ce09246e780ad1b25092609d811b263e364a121c6e7023604ec6d28dbb0bba013c2a7802b1ba2057e27a815e840b012c829413b823604ec0258204847b153c77a4205804e3b0a09dc11b026e04ec02582048477153c83f4205a056010c304413b823604ea09bc1370776081209dc04b1fad04de09b813b0236361209dc137023604ea09bc137023608ca09bc11b009604da11cc2651c4508de6dd804b207108d66c2823380963e22118c2691ef908b670382671c5108ae253920e84132b4c2b991108237014c08d804d1ab20504104416385162b5208dd2d9009a046c0b18ab1045101f6252807d0bd503f607e8a28815b02b49624225a32e0dbc921407d894a0dcc03e83a722ae0892114c049009a4e72113c04d00a63682112c5950831088e1ae8242824b0494741410b80a2042a10bc37500f9085621d93948037068400d4211857a2b7a055d361093202aa08dc0530235081e4e88f748237487408d8205840a081a106c54f2061046e08d820b809a35fa08dc04d0235082625391570832465a103cab7083210e4888420594962ada101c1991f8107fe20783b883eb1c7487691310af907b6230925e83d709fc30841e79a26039464141e5809234620edc47315690766029902c83af032c0ca41cf80a640da0e5c04f00c1006e979801a839306e489681a68383011c69641ab8aa23b2200dc3cd0035067e1448b048313011c69e401b816a006a0b9c05320f5049e0248d108037006c0c481730aa6067c0d581a3038606b4582827f05120a2c0298ebf208205ec3cf81010946049c2a882c5259640fa0d6c0531c6106ae00d8553011a067a0d1c0531905067e0c48173193a394c0e19067025e2c1413f828905163b7c851817b0f3e04042518127058e101a0cec4ab0f3d065e0d281ba8037065c0b980490aa6014c689800d0aa2006c81f419b9a5633a44eb8d30832f04dc0b980470aa634b400685512142006e7e0801b08f1065602880608327013c8274191808e34e206cc05101b105de0278176831f1204917415787fe055c97a418b80a242720c4c06100a20624030804f008a02dc68b418980c201440c441158aa604520c4c061009e04da0c3c015155d05de0228d1682eb014c6da4173816a05cc0ba8053027505d608d81738096154c0b6c04d207105ae2a98e3082d3158c31885eb0aae1a742bb40fd8aa203f20b1c0531b3d03fe1b880fe82bf2f04961885a80d3158c034415b8aa2154c8504157a24a49720a7c19908b505262b2864903ce492a0a2c5eb138217b20a1c553213905061b980e28277154c6dd41378aa640e2098c553212904be1b9801e825b154c81b412b89020aa2092c10d1d39048e14484890e55047e2308fc1187d006e057801a8237154c6d041158aa240fa089c5532135044606480b6821f0054524410b8092014c67740ff8022002a07dc5ad0af1030e876925c81830ea454340ab85d60f0402d40618056018497d40a18baa192c5a7407f89fa1162030c0ab018600ac03f80a1016a018401580fb04f6112c27f80c109d209e43a782d50aa227fc5484061816a034c1b880e301fe014c79d8f2b1e6a37d427483ff04ca448424085ef04fe018429740ff80a63cba061c0a10056030c98540d3a3da0ef402f40c3815602d406180d3079e0f2c8e7807881f7154479b4061a1da439c030839881f303e40198add095616542f540f989562fca079c26504a9000e0018a9681e3000c5cb40e780062af2072c00315c9038e001814881c3000c8fd40d580062d32068c003227d033e0018b68817b000c8b440b780061a32005c003001501fe97e807f13c600aa03fc0b7014202ac05e802b01aa01fc0678003037e03840d280d107a60f9c2ad8567227d034662b80d122162cfa070c1c3019f033c243808b01c22eca067cf3f23a237e203fcf4b1eb60a2c24380cf18c62ad4230807f1c0903568f683bd01aa038c62b8c3104ca2cfc378874715d22eca071c4e9077a070c5448a990902114c070c7410092439c5618cf081ab033c63140d198b2121c5d940c3805615440298f36817b02ac05b80a10186035401580d10aa2317c29980bc81ab00ac9858371005611cc55a80d30752035462b8c5918620a2c13291e5188a01240649377181d03560e18003029203541458b0514f903567a28f3f1e560ffc89792f481a713f41b440cf83863d2c8e88e04818747b406180cf01a315440e18e0123a23d1a061d1ed01863d0c62e91d71bf9033e2a88c5e818713f435540c18aa23dba05fc00306e2052205ec04919e902de05080b586e2007a050c0a1142102c631e85e6815b06fc8f740a18056154c050405b80b60e92055c02b0143014c785409d8912022e00a83f314f5019e970871c80631abc8d6402b80ce00c40e2802a81031224144829e806f122414491b280633c4401b803100ce0f4c1f3801126f9017e00183710a9a) (ReplayFast.packedGroup 6 0xac6247929c855f0dd4064800a855b005406587ab08de0bac155c3ef10810a8e24e82a280cf019c87241eb828a17ba072c4610752481c8c9406d8232128c1544025804a01b4065808b251a3c2a045c04f01960182012c52d00da0f34036808b03d600947c18e9906ea3dcc7c483ff01ca3e14144839518ce497438e8721015a1bbc33682550376096c0df85d708e2101a012c1eb25ce07ac045806d004a0a9e2548bf2804b3e241ba8f9100a2018407280cf1f063e4c7c2802518cd039607280e0804b0ffc1d6925d00921c5c38d871d19f219e43b586ef0b16080401241eb80a601b40f58ea1079a3e647de931f1eed07fe1ba80f083d707fc036808b1eee3e64107804f00c207ac7de84f516be2f4c133849d02be11fa0f5c04f00c20b54334910104fe3eec0b7c4a90f3d048e107910080db01b47c680531f6e01b6142806d0116048c74c8489055a3e22091c06d03d6014c7cc804b008e3a842448f771b0a33fc1078289131a02bc091816f222501b6142806d03d6022c15582a700a23c2a156cf8507fe153c53891211f1e11842748fc11f250a9e7c283ff1c1211941538a711f221204056804d0bde35fc14b82a900de046423c42a7890e0a9a155c05300d90a9e2278ac50e8101b67c4806d049505162408a7880db07ac7cc806d1f76012c0238d8519fe05ec057809501260fdc1008f77028a43c419e821e80db012c0238d8519fe05ec057809501260fdc100806d1eed07ae0f58f8d00a63edc0f5c08b03d63e146338f8b054e0eb41ff925d0e2e1c4c2a78f8f0e3a1d1438d872f05563e4c7e0846124160e02155c4e923260dfc1f042a79f1207ae029824b01163e8c7da8c6b009636141538ea103d61ec2153c08b1f4631ac1d68fb5055631ac1d682a685571204243879f1f763ddc13f8299041e1dfc1fb870e854f0e6c38e8745089e07ae2328e1080c709fc30a402582f6024c031809b059600940f5825885470bac9bf838b03af11049898a1c811714b404581d71f0500c62478030853f014c7cc42678952117a0ebc0531f32022e1338f890116075c1338f89009202dc67c426780a6022c133828781aa092a045c08b050b0a147c5408b81163e247b9829f050e3a6214fc3ff09120a2492881f51c110a1e7c480511e160dc40678f89002a0382142c0531f69022e029808b06e2099c067824884cf00540cd41ff80963612045cea10912022c0cd41a38512493424481f48163123c05840ab97562872035c06b034603ac05b826680d701ac145801b0346079405581c315862c1436480490e8e03ac54c80b709022ecc67240ab83ca01ac026828b0346006c055804901d62a6455780b70902307c60591790c562b32035c1a3155e005454c8ab707ee12041de812f03ca0a142748bb30aa21d0c0248cc70e5e34340ff83e10d9601aa142caaf050700540248d0e84d701240298cd68347154c13582830516068c0e18b0503590a0e2a980a885031d245d941a38156068a13ec04900a630520f2c02704fa014c0f2425181c639c20f2c02704a2061c0f24251804e1faa09bd2cd026e08ec7cc823b026e154c8f69066847747b496681370502018412880c70476043490783c90092013469192ab1b6108ee09b823a84a304dc024837301ca2a8c691423b804e08ec8344137a59a47b4055802706e60a0c09b8fa3024203940cdc04719fd04de2a98137003602ac14183730336428c071825101f23b7a141c0ab1f12154c0559038833702ac7298265026e006c852828b167e1bac90783c90efa12048d68a87213d04de05582311fe102ae8f68053259a02ac1b98027024203942a980e1809233e2055d2cd025e0a14143813701c20a0c2ee8395015601246998cdb0336483c2748265051212048d7845281c30dcc07280e125460f2492b822685074a8c0138373241e0f24255804d009236f41418d2e826f04dc1b9828501c2009c90783c9220a12c429e84d10aae1dc42d684188523099459f4287804e02a4090837301ca002c00780490aa633da142c281259a0182141d25701c90a068f68283009e014414042838aa60362140d2cd1f1109f60298f8a84eb1bcc34a423b8aa63e6a115c23b20cd016e2a785531f71009e11583cd00b6032425380270c32116c27e819982f60662115c22b00b7009c02d84a5143604bc5f9426b80a64102134c13520aa099e02980491a3d098e0248d1c82ef042c0bb802a84c3276c12fcd0b008e3f5a12ec1371a5a011c81c413780a604da126c363043d00c614980308463154c7bb40ab99fa01247d1405b80b608c405582488463014c02dc05b256202ac795407d8aa63dd202dc02700b6104c1e691f923e23d5a02dc2310f6a08c403e805b079a02ac126804f1ed5016e82a805b208201242a98d1f15623e42118c0ab049608c403e828b05423b1c1e686511d9a18f40558ecd04ba3a1a118c0ab04610946852931f213d08c6125807d054202ac14583cd0ca209ec118905120ae00ac31e8250846301440858ab100c101f603e8af91fbd01f603e80ab1d620144742407d815601f202dc05b004d08b61168265046101f603e83cd0ca20a34150878d04f62a7c029900b0c7a404203ec2a100f9097613d825185ae2a7a03ecfdb079a3f840558f1b04f601f2127c21f001a088a126c04f263e3dc2125c0530493013c015405b877a))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c01b910719d505560788030821703540bb40f183a647ba018c03106ce00c41b740d19be2033c7004043950e2f8c8f740318062010c06880350275034601a81c081470a2415a40a1851212240fa83230655010e02180a105723442050c043008e0282021c0310086158c068825c808700c402180a31a2a344c1b8801702ee033c673832b0e3e1d1c0d980d51a31028e0e0801700a6350416a868900a602fc69d40438062011c024804306ea40e400b800b019605da021d03906e2005c8278177208a38d40678ec30512122434d832a806300c41b3836f0063028c0218031025e4a42051c043025e00c404bc0470145010e0188043012e0ae4051814105ba0b540258053199a34ec027820f263e00ac334910119d609fc0ce8d3e8147014c69a4097808e010e0188377008634546908d1119ae009c0908d1908ca345c02891930a9e33bc3a0874904c6439c3798229012e347c1b0828b1586446c12d81bd037e0b2c10081af0b5e07e48e591071a363ce46734097804e0dcc66b80e301f22fcc24f92cb19ce096c35a4043814200c4021802700924112021c0310085019e8238e33209a3c5c82240438092010c0bb904f208a415c71a846500ce415404b848109160e9476183c503c5025e145844f0e82439c3be8ac3235a06fc8f7905080cf413c71a846506e60ddc2a7826301c603e45f9929b1d8612049658289236900c601883cd012d00c60188155008e0c62018c0970062019c0bb82b906ea014c1a68d4105aa038c69d820f263e19a48808ceb04fe05bc69f406780620eb404b83751a2e34846888cd7009a33240718d1b07fe4974085871d0eda019c673828904ce0ac42408bf31a3d019e065817b029e12042548d1f0516019a018c047012e00c4050c049205500c60bb854f0146032c1d6837506ee0124021905720a6038c82880a104d20a2c0188ec3033203c40bd86eb0f2a136c0a782550c0a001c95d40a197e612042548ec30512099a04bc097014204340c840a1812e04349604097812e0dbc050415584fa306204bc0a10322025c05083ad02ba0db4232854f0f6205520aec3ad059a11942a781a302ab29e4240804700a6092c1a68ceb1a7a05ec10140a1a582025c0ae8e2f08ca32041d68a790902163481987b11a22153c81881550bd618c4050926282bb05741b3c319182905761d6815d19ae11942a7858d14f2347468f84810bd617bc32586312636023a0aec3ad0146068c2a7817702ab0eb42328a790902010c024815d1d86414c154918b1f81025e0aa8191012d05560aa8243012d02ae0558441143905560bb809702aa0d9c1b7c04700a630621b3c3ad059a11942a781a314f2011c24083770096014c6668d3d19d64b2c15484d50bad025e04b92c0833343b4873861724b9025e0bb826b08ca066460a83ad0f62153c53c858d19ce347424080971a3d0666135846502aa0d9c0cc83198092321a0ccc5bf075a1ec453c848102bb010c0248ec303320c620aac17702ba06440ae8243059a1194023834d00a6055416a8d4086db011c66c415584b6095c88b86f109b61a4c06e815502a20534181817f05c905760bb834d04b60d9c138826f02ba0db4960836f04aa0a241b4436f8dd643b41b4803706fa49321b4cce700923b0a0aed10702ba0da21b6ce2f205a32045ca8ebc86d30ba40be836b0dae2e121b3c54f04c50d866888b3f1a3d02c676c80b1211d070602981c08313014c0c4435d8802100c84c43598512440a1abd0a3216a0d5608680bc86a3193c2d7434f8f42014479641b183e206c21a6c30b008505260a4841686973cbc0678ec080ef413c03b9054868f07dc32c434584964a321a1c3ff07321cb41f043419dce41c485b931f2161010e11480431b490cae36486f126690be600a82f886530dc4078414b818e052a0f2c02703c9075e29e81d68617012c185406b834201aa090c02702410c9e0be82e886471d1c0d9431f86ea038c01242d985b23e8a18cc5d720a50c561f983f882d316b40b443138aa237440298daa840b01342a8820484c7098c829431180a239aa183ccb5075a4292119c233060e35fa119c04d04650c3e24d84068617014c99940438086345a184c015102d0bb62b182ec860f014c6c242ffa1ca0e6c64583ad20790bf6065824a81c3014c070414b82f6052a17dc0251f510be65b982ea85ef15ac56842f580423e32179c0211f6d09ae1358e3485e3014c093412d80a604b2176c635272d0b9e0108fbe85bf00847e540d981b2018216ec0531a810b6e0128faa85b3014c7c242d18aa60092167c0491a410b36029804719b9064602981908287014c0a142c9815e003492a42bd815e003401d42bb80a6011c67542b980a6349215bc053008e350215ac4890d09099e1da8aac847711d41c540218b0200820cdc053033508d6064826680430084097820b804a16a20f2c1e51f69008601092c900c100860128235004208ec2a54021846a082c15a8235056e0ae40f282bb09d2014c7048c671ee63e145a187411f8a1df415e8e991e720a247c8802115590af690880f903c63e44240920c8577014c7c9420b80a6082a15cc0531f050ade15a8235056e01240c38cf8856f014c11a42b5846a00942a54235846a00947d48f891f323ef47bb813705aa083c98f8ea1242219a40f1828b09563eea055c0ab0e65) (ReplayFast.packedGroup 6 0x71409081ac805f052c0d7910904de07ec0e2801f0a6e02cc018806300ba158c3188fc100ce460492492f3018608445588105005d01760318031003e06bc0fd853723be06fc0e2808500ba06b498e807700a638dc61b84e901460eb41bf8342810b007c0fd8537029602cc0e28013150e02140218a85087a0e1c1ec80e326c6002410d91cb0c9e0cfc0818ab102c637ca031c01f006206bc558806280ef014c719406382de00ba02ece651cb638fc73e8157188500c6727801f80ba018c0188013038a01dc00f803103f6004c0b1401f811a00c402e8063038a004c0138373072a007c55880a101f20d5c86240a182423b7a046c03100ba018c0e2801300ef009c0d880bc80c700c40e2801300ba018c558812100a60d3c75f406380620714009805d00c60d540464063804e0762018c05d026e00c202ec14b033a004c03181c52212477c0fd825b00ba41c482290950166074c6528163216a01dc857810d08ca013c01586b51dce0a640be80cf0bda192c9c085a680ef000c0ae82a7068101760ce91df03f6071403180130142058c02e81d301ba03ec03b90a3218a32cc025804f15aa11941d68dd3005609fc0a240fb81ba06740e28063029602cc02e80a12212096c14c80cf0bda192c9c0833f01f600ac027903920ae4c3482740fb818e169a06ec19d002607ec050816300c603745588ef681bb06748ef81d300ba02840fd81c500c6004c5588ad51de23b7c627827f08ca0eb40f540cf8c9e17b202ec19d002607ec050816300c6052c1ba80e3019e4154125816f02be0172067c37501c60574153805d81420674031805d15623b0a02ec37501c606748ef81d3014206fc0e280630026017416a8ab10d123bca02ec307196a433477c805d25e902860ce91df038a018c83380a1019e41ec243846514f20eb499340cf838a419c8ef81bf03a63254333816f1da502860ce81c500c6419c8ef814b2102028483d84650166074c64a83ad0f623b4c14c81ea8143018c840819d038a419c81591df037e000c83e92f50d921c7c0e9815d192a063c5f9407780c60674009904f20aa01dc36c84652071026619a923680c70674009814b00c6026405080b300a607142b186311f82477c0fd83f10af2074c2aa815d003e058c92480c32096410482f8c8f082a0ffc1d6891c8187192c2f540b380262bac0f88155036a073431940a18296018c033819c81332a2c0ce9319033a018c0e28053204e32041d68099205a11943d8858d1d7a40cc050902f07fe0e6438b871d0e261d145a183df0701028693086491656101c2f68481037e1aa204ccc81075a1b9c0b7902f1d7a0ffc1cc87170cf24c8401440678aca18c40fd80fa80c7018c04c8053009a368a031c09901420674009814b15d6018c04c81b701664424138834704b6014c823903709d211940868067222e1cfc16586c30d1e05fc99880dc816705bc0298ab11d810286029904c8133067498c8063033a06640e8809900a60714050804d1b5d02866d3804d1b4211940514099833a018c0cc81d10026014c05083ad013211940d18a790902028c76681fb15aa09fc028879f1e75028e1d684e9232611443a083dd01850266009814b15d62ac488481fb1d8a09c40b18ad5068e416c13f81810bda193c19e8099012602cc20a40a18332067403180530026028c82e9043014201441b88ecd019e3cea051c199033a018c0e880530026052c57581b7207613a40288f2d01463afc06381e32082477c262829926d5078e2438275050107460e880130296014c6488c8909d20714641805108ca04345a18c550db21cfc6478ab12212477c262868f1892096c14c80db02122f920ccc063033a066400980d523310746029804d184906661ba816f00a6004c55881fb01c6058c7658bf309361b4c17580b300e9018e545819d263207440f18053206a3204816805108ca01343d88f2b2326367c75e874121da0664031922e83c707440ce805303c605bc75e41e399020eb41ba91df01c606fc817802907fe19fa0e8c08d036f07140cec00f033a06be00782f0833b090c81540a1802e02820c8c1d117e1052e0d7814b20a606443fa416f86ea06720a5c16f002606bc0c8910923be06dc55882c304ee0c34181814b03a648ca0a5c1e30a9e3b24028814b1e6d078e75f805102963cb20dbc191035e08320d8d067021a41ea0d7c16f0026014c0c8910923be07ec4cc82c304ee0c340d781d314c106be88491df058609dc181830d04562ac40d7804f0056052c11e41af9dbe052c124419d819204e20c8c1c502dd048609080bc82df05bc0079031006215fc2a7902682df014c007803120fe15fc2a7906682bb158c5b14155802606c20a6c0471a5d04ee276802a801f00c49668177006215fc00740f1812605ec92a400f8062003c0858155006203c46898d171a32153c0868d1d029a013466440f1869a0554018800f0276280423e81d30a6e27a40788bb703e609dc1a982c521f6087c02083a902ba033c005816f206e38c481d81a31d7d05be2a7810d20b1057643d88f1036e22ca09dc14d02760434947414d801e074c29b89e915d62edc0fb817f06d60b8427b935f029905560aa857f0061055601892cd02aa07020a2c1450f3d055602380970062003c0aa810b13d2096c00781d3176e014c69d8191059a05dc1a6868908ca)) (q (ReplayFast.packedGroup 6 0x299400e40b18072052c0a2800d015e43dc04a833b043e088c50e80b0828b154c1108373083a058c1b88ff103d20d74457413b84723f9a08fc37506e20dcc2eb813a82370dd41b88b3508fa254a089c16325f2060c3cd40c3828a2352042c297242501b641a8856807300e403f8371023500e60b0803906e6044c036808501860024127838502321b4c33140d786a60932042c0af06ea299427b819d0f1101b608980d702c200e41ba84f700da018413d811f00a2057c48880852611047e01c816101ae01b4030811f0aa60dd41b8818a823f00e40b080d7032201b6036811e83230dd40b9c1951f69044e0b9811282f7014c05641738036035c0b0803906e601b408f820a8227018400d834481af0584057803906ea0dcc0828117023205cc089817b095a064406b801b02aa3ea47dd8487051623d206bc19706ea4ca40cb806101ae39b4869930f1f75035e1ba84ff06e60a2c47a88f9090e035a0cbc37506e20dcc7d19095213a428c00d848709fe3c4c4b1419182f60652089c37500120dcc2568106820b02bc00482bd0ee2309c082811302e705cc14e416184660dc42a982370466154c1b8822682670dd41b884788227002408b82bf020900e6006813306a60d6c089816702c2065c01c91a302c208cc004817905ca064403041978bde171c08e842082cf0dd41b981890bde12bc043857a82270dd41b984b50542044c0b3811306ea0a841b88ded06ea0dcc25a83710331044e1b88b0b06ea0a841b984b5032e06c483b8fb10512044c47a419786ea0dc4522413386ea0dc41b98133096a0a840cb81af148a0dcc59681b186e2122447a82890b9506be1b88b0a832f0dd409982a106e612d41b88167032e06660cc8ea51d3d06661b8848711ea0a2c4f7419786ea0dc46f6416786ea0dc41b9829311ea123c24585c082270dd41b881670a3e0dc41b984890225059e1b88a4282670dcc099819902ce08cc05790f7012605fc14d85ed0112192420a81fd23b50226004800d234602220b3c19902660024006801b02ce02bc87b809302fe0a6c8d185ed0113065c32a84111442151c17482c904e6091c2ec926b011215e20b3c01b03320dd4004816705360cb419b85a682cf006c0cc800902ce06bc8d18178835f0dd40b3801b033200242d383330bd9066609981ad046605840cc41ad815e379c049817324e617b20ccc37509fe018413d819183320644488419986e20a9204cc3750012066404c419186ea0dc44d34133826602660068099043a02e4120925482670dd40048133032206660cc819d035a05fc2d341ad8162087a0cec32f13e20b920ccc3750012003410c821b09ee0ba40cbc16513aa49920c8c01b03220094324821b053617b20c8c3730b5104ce125806106ea0dc40288132831f3eb481b41818302062616082bf05790606196800d0a8a0ba4182926482fb02bc18181751ed214a41744175858a0b0c15e4173866a0cdc0494169891e0a341334163a5b2364a0b0c00f003608ca0afc2d305ae415a099cec3205640e4099904e82bb0b4c96d415788c23f0459a4155a012003c00d8fb4829f040408381911705052e0108f7a828b08b4103413b896a2cd441a894e824319240b4411f815e05ec1a44111801e0a24119819704a903f696c8fd70096364a07dc0cb06110376007802501ba000c7c540dd801e02b406e8f9281cf003c05f802481bb13a4012823300a216b403085570ab20ea488f8e99019e12045f182a8819f1c645d940ad801e006c067802501f6039c007801b004a02b47c88f8b023e0372056c6490bd20dc47c28169015903ee00d800f063e033e2fd80cf0036003c28a82f481bb003c04e802481a70ef406e800f01f6034c8f680fd15120444035807f059d044665a8103a1a6475c03f905681fb003c07d80d3077a037407e806b1cdd03f603f8e3e81f70ef45448209077a154406ec00f01460a3c11940cf801e3e1c00d904c818743dc060c415086a198a058c36304820b2203fc07f0aa6089403181870485028e00782de80c7018c2a9807e81430c3c5f9409d81821632031c04b02ea0894368804f00c602840078061018e0272031c06302e502860508224813b014c121809d1da5028605b8242811b003c030408589d204ea033c0bf0415018e17e8063010a08949c292ef001e019c105801b09fa11cc046809b879e08ec2e985d70c6e15bc77082c30abd019e00781cb06124bbc033938d0965023617584b303ae084a042c00f01fa018c03f801b048604442a883152122422c058907480ff003c14f406781fe07fc0bd814f08aa0a8a031c06300360dd400785e90415018e112806300ce0044143406780ce000402fd2ef001e017c03cc3cb239d019e2398ad122e2035403f869d00f1018e0018063055a092a031c00f041601762a8818880632c5c25482350d8e05ec27e402f9946313464f931f1905007e42d83331781003e00f802f1c8a003c0ce8013038a0484729400f803e00bc7228e5d1c6a003c00981c52212477c0fd8bc51ca6096c0df81d3187a0eb40188e67021a43f404090a90096013c13f8deb1cda35349b5802a8063007c0178e5d1c8a003c0e28e5323be074c61e83ad037e07ec0098e3508960dd40718e69041e4bd402781610d924a0c04d871f0dba01d491783e309022dac1c0402f835e00bc00f80310026) (q (ReplayFast.packedGroup 6 0x1ee064849d270a4c4c27e80ab069901e602f82d500ce011c130805319d630640e1835880cf009c033407580de11cc03c838a80e70984121812700e301fc815406fa5de032c239810f02ed017e02f801d00be1a84141805f0d42205c06580511e51017e013800f00be006c373820a80bf009c0379079004e003c0378fb31cca11cc55a8cab00be475c860406f88e601bc038806f001e11cc55a80510092018407d8c1e80e32ad465a406f80e20064007805f00de005406a806100a2040c737406f88e601bc390807315920d941c5407388e6026c1f682ea80e302fc051406f801e1bcc0ed806f00e201cc03a819b1f2501d633681c31586351c02490d280e7003c6218cc3052231c2038c07f1a42012482b406f83b6017e23985d300be085c00082f680db3f547e98c731d521ec47ec40698aa200ea01fc54f007700740298fdc8073014c00ec00d1eee17d400e8ff100723f5a00ec231001b097c0e28ff10a9e403400e9009021a004c0d0800d017a3ff200ec25f00763fc4013801d1ff900f602b82608073263c05b80eb007100ee239810e80733ff400a8a8907e6043c1d48ad108c2402493d860b0d8900762a9800d9eee153c8068fd701fa09841258013001a0354804400d816605fc7f381c51fe20434006800b18f100367118465021a00643d88eb1221207ec12d814f04fe0a648d98487201d002e006800b26320dd4004854700d2007401e803900f600ec2d08599048a08748ea833b0be206a45a4403b80d2151c00e8a8100d200f4327803900f6003410e8241047e01c405c803f00ea135c3164039807a0074034803902c602bc0368a1d00fa01b4034801d015e02542a3800d0b3201bc07b803a80df17b401e406d80d2007487b821b015e025401e8167053617b4324809924e500f600e80690b0200e41ba837106e6015c00c803d00f602bc87b806d25f212d41508835128223d43ed8427014e1a0c8aa806f12de16441c9896680df0c9489d828d040d01b601e8105022e046401c806e807b01a401e81d50a0900f6036801d00d2151c01e859d067a087201ec5ad00d100ee01e8555007501c6006833d043a02e4394406d8072007403485470b421664976824523aa0874197835306ea058c119837304e601b425a8835128223d448688d904a604ec2008fe480db0cec1ba800906e60e1408381190959007600e807300da0074042807102324eac034406f86ea0dc4099806f166a09e40614085803a02440348039010a02bc049807d0bd645d42f6407d80c20dd41b8864909fe09ec79189110cd6057403e4085803a01ce1b9800d082e10ec21a922c80db01b400e8061012201a401c8373010a06b49b180730b8e0222039c3730a8e0a6c19c807281130dd489e85f109fe3c8c3278112810b0074030809100d2160401c837506e6015c00c84b5054220d445b808500f602bc052408586e60dd441a84b525f2058c0b8818510ad01b600e8061012201a401c837506e60d4c1ad82e3010a4be46f38163030605c404484b500d902261ba83730112052427f408986ea4bac089408586a600741ad82e3012201a401c83750032037c08b80710bba0a5c04284ff1e4625d445d891111f2202c265831b052901c6004810518961cc200ec3730162007404880690b0200e402b801900e201ec0498a6502fe027c14d80a50bda192404440a586ea0dcc25a88350fb623d411780a506424a2c341409f86ea0dc4060926b08f101c6048806906ea0024038809f066619341a8409f86e6151c039c59b0872105a038c37326c60244034800d00e201cc92791ca80e700fc163803c80e30dcc9b1800d03fa1d7a00ec00906e6003404f80bb00e2054c0a8816500e64d8c20b8c1b086a00fc01e801d00ea0b1c123832680e7002404f807102a20594034809102a602ec3e3803906ea0dc4006805700f61044532817f05d649ac4598b3500e601d406082e9048e03c2060c17502ce047a039c581238222fc2b785d280e302ec094809106ea003402b80c1012613dc09f85fb103e01c4039857509c62312060c09100720dd41b8837326c611e427b8157116502ee1b980b0813f00e404f80af01f9027e048800d00d202ec1b9854701264d8c04f80750182166c199924f007e00f4163866e818343a48e5409f86e6027a05dc12906e6151c02b82150662051c09e87c700e201cc45d881f060a10d428382e5082e01ec05d859b117e184c3b38301118902ee2a390e90ade186a04fc0930ced0246006809f06e60cec10a809123c2290420b409f86e6027c058c0bb015e105a04fc0690b26165c2c0803906ea00241b883730a8e003404f936318364bb420b803f007a10d4163824108f20ba42bb831700de2cd431c88530fae255c4af85fb0a4e063204fc09f00d2165c01c83750432086c1a480c109ee0bb4174817524d6002408e81890161030693580390012054c0bc817d030218bc08e80b1820217b408f409f80d200341b983750072027c10d85930a8e0d2427c866324d602c403888ed0af102c61ba85470aea282c31085d31e46046a04fd2ed082e10d4332406986e602c420e80c106e602c403491db082901a61b980b1083a0dc41ba81450122035c057807b0072002402b81fd065e054c27b841502ae01a421c847d0fae027c4ab414586e61074057800d082a14f421a84370cc6) (ReplayFast.packedGroup 6 0x14c01140078082016c040800300a6017c003828901ba070c582816a800f017c00c80271fa63f6c1d683ff00a2276c92e8f1b0e2e387433c816900523f7c0df80070141020602d80410102003c01d80910a9e01d47e9409180a6016a040c0810076154403cc05300f1020604080530139020614481c30aa22c1402980550229016e020800d003a0a24040805b038615445828e6a80b7016c01382fb1f460274373831503350206020805f000600942a98023a0720204011909e808301040068ea10aa2154c0488ef48147003c168409180be3b7a020c09106ea0104044409180a601e40488ebf00be06aa048c0910aa60c7a048c0270121027e2a9805f206d026e1898232811715440718e788107154c03e8fd281033e8c00d90a480f3009c03c8f7280ef002c6994071801634f2037c0271f5215442a990b300be425202cc4f70f11000600081e6808b000407f4041800204e2005c001001500fe00080b6806f0b34135402f802a0aaa011d31f00fd0036007800c8013002400e401f817a000697980008013014c7f04001803e00bc7f0804500120004244802f006e007c00e8bb30046276c2998c728003000401b8aaf003e019201bc009003e0312017c039003f00dc00f80f50011007e00f8045051200240178489007e1b248738586807f003c017803f004a0114004801f051212240fa839d07ee2e3201fc01f001201140d18289091207d41ce84230896037c066803f0982020c094810d01e6016437586f1076e3f1487387470e4618340de8453237a146c9ad402f806e007c0228289001e002408680df0082006c07986f100b201c409b806f0b0200ba038c009006e043484a8009021a073a037c7470012043409b8ca3193a327c5d9804d0902286c6144059803e011414493748083002408682d8806f007c0048037008a01640d18001155e0a2403780f304ca2c1437881bf03861a4c0208ca500a63212037c00f00022abc00f8009006e011402c81a30b51016601b8009008a007c144800f021a0164244803f01020e6c88f871d0a0244c437780e90c1a03b412a8259063a0acc2e781a505de11b459c81c680b3000455780771cb900de1d4804523d2118401f8001155e007c144800f006e39747d480f304ca1bc435a8693194a2d840204037a3d2118401f8001155e00dc03b403f803e0114144800909122ff489187410e920fdc7e290e70de603bc0de8541022100de02991e908c200045578045001e002400f803f00b200dc13280e080b302b400091e908c22abc0078f87003e0114144800901e61bc43a38049232634da01fc0ad08c2003c01f8f87003e0114144800901e60994378804d0d6a1a4c3a380db2326042465587711b9500fe2308009003e011401b82650139007e00480450002007c037800f00fe3e0c00d8aaf206a40a4244807100e60564067401f80120434225902700fe00fa004c0590116007c0078009004e01e604d8f8680b301e400485530aa2016404f805f0621027e2a9805900f2014472940798012032c2a8855300b201e2045c01f0012003c0454099997e017c6504095991a017c64140798a62017c6fb405580be38ea00fc0090f32032c97e400980f2026402280df019a007c02a8e77001239c498f8e3680130154004858104a1015602a8009012a038c1734099812a38947bc80558aa6015204ac00f1c310216007803880b3015404280cb0342018402f8058810b032c0d080d880ab015403ccfe900fe40b202ace1900aa4274029903a80ab01141448b05038606fc13282550de2015434980090082038c65b4055808a0a2458281c3037e099412a8be10de2438c3498c89008300041e98ab503da0102022c04500f2031c0648055010a003c0b9405580f2031c0d0806100a2011403c80c7019206840c98060808b00040228aaf021a01e40638055001e036202ac079021a031c02a4045808a021604f801c808b026404a925b012a021404e801b0132043404f90391c6a415c0af826509da011488b8d1708c2043a04fc05101310276007809b81ba3e2204cc079018e023497f409580f2031c1254085810a013c50940859f02284a03cc079012a003c7568095001e04340428095001e0144006409580f2025476f80531d7d02562a98079247a0492044c2bb06d101e603c808900f203ac048c0531d8101e603c932d004a00040488ec3008e154467592e91dea024e365810e812301e49968025016a014c7638ecd07fe1544764805f1d8a0da408780e5151102260008aaf1dcd021674280cb1d6501f602f806880df01bc00e401f803e00ce019807d0dce05ec0aa407d801e006c01981e5079a0b6a031c00f00c500ce01980b5001e006c0bd8fa28067003c00d817b0ac600cc7d482fb00b63f040908461013a3eea01fcfe9021a3f8a00fc01d04c20214003c03f000e007c02980b325ad001e01f80b509ea055c03e83951f82001c23c84d500a64b6493582a900d9021600e80b5015101f6097806580ca0072031c0631f0501e60078075838a0982032c0531fa9017e02f8065001e0034037c0531fa1019602f806525620182032c05f01f601ca02fc473156a01d4037847300ca01d402f83ef05f1017e03c805f04c209ac1b4828900f63e249ba8c8680f70a24070937504f9017e03a806f00be17ec03d407980ea01bc02f85fb00f2)))) (q (q (ReplayFast.packedGroup 5 0xc0008f8b001e3f62003c001000e3f4c0078f84800f0004003801100ea3dca008c00d00020272003c0010036003c00880068037000401a8f7280230004010400780223e32000c0070aa6000412e4007808a00040398027006e05dc003801b0052321c0e1819f004a0222014c1a1000201cc013803702ee001c00d804900f600946734007869a00062a9803f0002001c006903900d6409a000c03f000e00341b98553004e006c02b80f91d7e38c400081c3033e409a003c03f0aa6001c0b68da0800f0684013803f000e04542a9800b1906070c01490411c62474481340298342009c64181c30036410c81c802908c2175c12d80310752033c24085ef04fe43f481340318aba09b42ab40298006068401381c3072a01448c980610e8243b4873835f0376080413f86bf0bde12040438a8705fd009e01c85531fa600fc1304025800600fc27b8328801b00c40128065004e0dc400a800d005238cc0288045069632140e1819f20510036012800d0a95009e00680271f0e00a60298024804f04b4012c00d1f5200fc0984023801e154c0704019890e1c7c3a38afb073a4a9422984c10846145c2808726802308cc2098ab71f09001e3f880038006009c003800d801e02147ea40078006001c013818f0032000e001800d004e018c01c800d004e018c7e8400d800e0044001807f1409000e001800c8023001c4e8855306ea038c0084007808a001c01281a100be0814025400780be0094003802300d1001e0128377000e00fc0148041009a09a40298047006e475c60c404180fa0092018c097252100a61e68030804b009c0128065001e019a012c0e700ea01e400e402380fe400a006c01101460044168800d000e05bc4ed40118022009401180390105008e0118017002200940208029009b001c00d8031009a154404a404d80be297c8eb855100a9010600880250082017c01f805c80830044012801b03de00440038017004a006c15382d50aa2010464f81230131010616a81c300a61bdc851402380220094003802300360104026804b03d2370c16a9101054e3702026cda10097017c04d40418022009400b8023009600a42a8805f0096013482940298036001c6418e3123ae0a9c82040238022009400e807d0151005e005804504b9004600780851fa6005c1578007800e00e400840078022001c007801980a601ba008c007004e3f54013800f1f0e154404f9048800f00640088023000e002c639402384c2004600380190022017c04e85531906002c12e4011813a15446468115002214cc0854019800e00e400c800f063e1544023805300e232c200cc00f0006009402f80410aa6) (q (ReplayFast.packedGroup 4 0x9413f82d50aa2013c0138b7f005a0dc400a802901a100b6000801100120b5412b825b16fe00bc000801105aa175401685ed0c4a1d0c31d86990c0d00be00485510c45009e00780010012001c01181c30dd61bc437490e70e8e1b041af92f503ba069c12d802702b600b62eb8a670bdd009e0138029805e024a013c01100120dc4132808a804b0044000802d001d008e01f80218012154c64e401b804200242a9801a804300240088553004209940048553030e394a010c011001e002400082d504ae1bac37490e70d8200740dc801f83ba069a00ec1870012003c0e18c9c8037004c852800f01a6004e019800e8023003c03f8000801f009c004c001010a002401f819b0001002600480850001002600080390012000c1424009800e3e8c00382f300020024005819a8013001c0048141001a000463583ad00fe08cc0218e1108ca068c53c812b1d410026046804f0001001e0298000800b000c02c40018002003c70e80030022000400f8013001a006c0078c73000e0eb4002837708ca16340368fdf15d6023c14c85ed0bde00743258481019e002200fc0070a9e0004007803a800300047b98013013a003200dc0070002006c7b9800b00463e2200dc00f00160982009c01f000b001400080130042038c7c640138026003c01e8d048023) (ReplayFast.packedGroup 3 0x439c360801f06bd002e0048003000200140a140078002000c003800500a632b2003c04500120004001800b0aa60534002c007000a002c00485530002011c0228d2c800b003c0088001000e00540028289008e006e0098009001e30646a081c30049001600780090002004c027801b008e00ac60c830b19d6070c2a98025038209fc05f93830009006e0008013056d00560088001001e00240038553002a008c0e1801b04ca2c1413f802704ae07840ef81c88037004c01f8e5a802b00440008009001e001c00d800d05aa00a4144835922c6070c37586f1004243b43a38015036500a600080110012003c00380230386))) (q (ReplayFast.packedGroup 2 0x4007804700a60a2c00d40078002004c00380531cdd001e00480010026001402985530016001c869400b8002004c023804500ed001e00080110012003c00991d700a632d2002c0010006004c0028053218e0004001804700160014003803f19bd001e008800f0012000416a8007038609945bf86eb0dd2) (q (ReplayFast.packedGroup 1 0x1c16a800522361bb434c93390de20a2c01281c30016005c0298cad15de007400c800c800b0004002800b00a600fc851400b8002001400b81350022) (ReplayFast.packedGroup 0 0x48553001200040088003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36566 : (runProg 6 (evenMask 217) (s36566,get4 s36566 0) p36566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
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
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h83 h85 h89 h101 h110 h111 h115 h116 h118 h121 h124
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s36566 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4086,(R Z7601 u83 83),(R u65 Z21 65)⟩,⟨Z1148,Z5069,Z1148,Z1148⟩,⟨Z1990,(R Z6628 u101 101),Z1990,Z1990⟩,⟨Z3115,(R Z7199 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z310,(R Z4302 u124 124),(R (R Z7710 u89 89) u101 101),Z310⟩,⟨Z1362,Z5558,Z1362,Z1362⟩,⟨Z2189,(R (R Z6818 u85 85) u89 89),Z2189,Z2189⟩,⟨Z3363,(R Z7291 u74 74),Z3363,Z3363⟩⟩,⟨⟨(R Z559 u67 67),Z4510,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1535 32),Z6046,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z6956,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3596,Z7392,Z3596,Z3596⟩⟩,⟨⟨Z767,Z4720,Z767,Z767⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6320 u101 101),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2787,(R Z7084 u89 89),Z2787,Z2787⟩,⟨Z3855,(R Z7500 u83 83),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z161,Z4138,(R Z7630 u83 83),Z161⟩,⟨(R (R Z1197 u83 83) u85 85),Z5194,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),Z6734,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3156 u121 121),(R (R Z7217 u74 74) u83 83),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z359,Z4366,(R Z7745 u101 101),Z359⟩,⟨(R (R Z1410 u83 83) u89 89),Z5679,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2224,Z6846,Z2224,Z2224⟩,⟨Z3433,(R Z7312 u101 101),Z3433,Z3433⟩⟩,⟨⟨(R Z613 u74 74),Z4566,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1577 32),(R Z6124 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2408 48),(R Z6981 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3651,(R (R Z7415 u83 83) u101 101),Z3651,Z3651⟩⟩,⟨⟨Z883,Z4773,Z883,Z883⟩,⟨(R Z1812 u115 115),Z6397,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R Z2839 u115 115),(R Z7108 u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3875,(R Z7521 u89 89),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4200,(R Z7650 u85 85),(R Z191 u67 67)⟩,⟨(R u96 Z1232 96),Z5226,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R Z6761 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3233,(R (R Z7238 u74 74) u89 89),Z3233,Z3233⟩⟩,⟨⟨Z403,(R Z4410 u124 124),Z7796,Z403⟩,⟨(R u96 Z1445 96),Z5797,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),Z6882,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3488,(R Z7334 u85 85),Z3488,Z3488⟩⟩,⟨⟨Z650,Z4628,Z650,Z650⟩,⟨Z1624,(R Z6193 u74 74),Z1624,Z1624⟩,⟨(R u112 Z2484 112),(R Z7015 u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3699,(R (R Z7436 u89 89) u101 101),Z3699,Z3699⟩⟩,⟨⟨Z990,Z4920,Z990,Z990⟩,⟨(R u116 Z1850 116),(R Z6454 u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u50 Z2957 50),Z7135,(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z3986,Z7549,Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z267,Z4246,(R Z7684 u85 85),Z267⟩,⟨Z1313,Z5414,Z1313,Z1313⟩,⟨Z2136,Z6791,Z2136,Z2136⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7262 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z518,Z4462,Z518,Z518⟩,⟨Z1508,(R Z5870 u124 124),Z1508,Z1508⟩,⟨Z2304,(R Z6914 u74 74),Z2304,Z2304⟩,⟨Z3536,Z7355,Z3536,Z3536⟩⟩,⟨⟨Z695,Z4674,Z695,Z695⟩,⟨(R u96 Z1651 96),Z6253,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7061,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3760,(R Z7465 u101 101),Z3760,Z3760⟩⟩,⟨⟨(R u5 Z1056 5),Z4996,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6528 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z3006,(R (R Z7175 u74 74) u83 83),Z3006,Z3006⟩,⟨(R Z4038 u124 124),(R (R Z7577 u83 83) u85 85),(R Z4038 u124 124),(R Z4038 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R (R Z7605 u83 83) u101 101),(R u65 Z32 65)⟩,⟨Z1155,Z5137,Z1155,Z1155⟩,⟨Z2001,Z6708,Z2001,Z2001⟩,⟨(R Z3128 u57 57),(R (R Z7203 u74 74) u85 85),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z320,Z4318,(R Z7717 u89 89),Z320⟩,⟨Z1374,Z5579,Z1374,Z1374⟩,⟨Z2204,(R Z6822 u85 85),Z2204,Z2204⟩,⟨Z3395,(R Z7296 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z565,Z4526,Z565,Z565⟩,⟨(R u96 Z1549 96),Z6061,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R Z6962 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3616,Z7397,Z3616,Z3616⟩⟩,⟨⟨(R Z774 u111 111),Z4732,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1756,(R Z6353 u85 85),Z1756,Z1756⟩,⟨Z2807,Z7092,Z2807,Z2807⟩,⟨Z3860,(R (R Z7504 u85 85) u101 101),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4154,(R (R Z7634 u85 85) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z1201,Z5202,Z1201,Z1201⟩,⟨(R u48 Z2041 48),Z6738,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3180 u54 54),(R (R Z7224 u74 74) u83 83),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z377,Z4382,Z7753,Z377⟩,⟨(R u32 Z1414 32),Z5707,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2231,Z6853,Z2231,Z2231⟩,⟨Z3439,(R (R Z7320 u83 83) u85 85),Z3439,Z3439⟩⟩,⟨⟨Z618,Z4582,Z618,Z618⟩,⟨(R u32 Z1581 32),(R Z6138 u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2456 48),(R Z6990 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3658,(R Z7422 u83 83),Z3658,Z3658⟩⟩,⟨⟨Z920,Z4778,Z920,Z920⟩,⟨Z1818,(R (R Z6404 u83 83) u85 85),Z1818,Z1818⟩,⟨(R Z2865 u52 52),(R Z7114 u85 85),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3879,(R Z7531 u101 101),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4212,(R Z7657 u85 85),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1241 96),Z5239,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2079,(R Z6767 u85 85),Z2079,Z2079⟩,⟨Z3248,(R (R Z7244 u74 74) u89 89),Z3248,Z3248⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R Z7812 u101 101),(R u65 Z447 65)⟩,⟨(R Z1463 u124 124),(R Z5815 u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u48 Z2260 48),(R Z6889 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3505,(R Z7340 u85 85),Z3505,Z3505⟩⟩,⟨⟨Z663,Z4642,Z663,Z663⟩,⟨(R u32 Z1634 32),(R Z6221 u74 74),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2517 113),(R (R Z7041 u74 74) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3706,(R Z7442 u89 89),Z3706,Z3706⟩⟩,⟨⟨(R Z1014 u52 52),Z4924,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1854 116),(R (R Z6464 u85 85) u101 101),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2962,Z7143,Z2962,Z2962⟩,⟨Z3998,Z7562,Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z289,Z4258,(R Z7690 u89 89),Z289⟩,⟨Z1317,Z5430,Z1317,Z1317⟩,⟨Z2156,(R Z6795 u89 89),Z2156,Z2156⟩,⟨Z3320,(R (R Z7268 u74 74) u101 101),Z3320,Z3320⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4478,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5956,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2312,Z6922,Z2312,Z2312⟩,⟨Z3553,Z7363,Z3553,Z3553⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4682 u124 124),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1655 96),Z6280,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 Z2764 118),Z7068,(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3764,Z7473,Z3764,Z3764⟩⟩,⟨⟨Z1100,Z5046,Z1100,Z1100⟩,⟨(R Z1948 u54 54),(R Z6538 u101 101),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z3044,(R Z7179 u74 74),Z3044,Z3044⟩,⟨Z4054,(R (R Z7581 u83 83) u89 89),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4114,(R (R Z7611 u83 83) u101 101),(R u65 Z65 65)⟩,⟨Z1164,Z5163,Z1164,Z1164⟩,⟨Z2013,Z6717,Z2013,Z2013⟩,⟨Z3134,(R (R Z7207 u74 74) u101 101),Z3134,Z3134⟩⟩,⟨⟨Z346,Z4334,(R Z7731 u89 89),Z346⟩,⟨Z1378,Z5603,Z1378,Z1378⟩,⟨Z2211,(R Z6828 u85 85),Z2211,Z2211⟩,⟨Z3413,Z7303,Z3413,Z3413⟩⟩,⟨⟨Z588,Z4536,Z588,Z588⟩,⟨(R u96 Z1559 96),Z6076,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),(R (R Z6971 u85 85) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3620,(R Z7403 u101 101),Z3620,Z3620⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4737,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1762 u114 114),Z6361,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2822,(R Z7098 u83 83),Z2822,Z2822⟩,⟨Z3864,(R Z7510 u85 85),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z181,(R Z4178 u124 124),(R (R Z7640 u85 85) u89 89),Z181⟩,⟨(R u32 Z1210 32),Z5212,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),(R Z6749 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z3189 118),(R (R Z7228 u74 74) u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z382,Z4394,(R Z7772 u101 101),Z382⟩,⟨(R u32 Z1424 32),Z5742,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2238 u111 111),(R Z6860 u101 101),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3455,(R (R Z7324 u83 83) u101 101),Z3455,Z3455⟩⟩,⟨⟨Z628,Z4598,Z628,Z628⟩,⟨(R u96 Z1601 96),Z6156,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2463 48),Z6999,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3671,(R (R Z7426 u85 85) u101 101),Z3671,Z3671⟩⟩,⟨⟨(R Z932 u114 114),Z4900,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1827,(R (R Z6420 u83 83) u101 101),Z1827,Z1827⟩,⟨(R u118 Z2870 118),(R Z7118 u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3884,Z7537,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4226,(R (R Z7663 u85 85) u101 101),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1247 96),Z5259,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6775,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3258 u111 111),(R Z7248 u74 74),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z472,Z4438,(R Z7816 u101 101),Z472⟩,⟨Z1477,Z5852,Z1477,Z1477⟩,⟨(R u112 Z2275 112),Z6898,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3512,(R Z7344 u89 89),Z3512,Z3512⟩⟩,⟨⟨(R Z669 u69 69),Z4654,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1643 96),(R Z6232 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7050 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3721,Z7451,Z3721,Z3721⟩⟩,⟨⟨(R u116 Z1030 116),Z4929,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1859,(R Z6480 u85 85),Z1859,Z1859⟩,⟨Z2991,(R Z7149 u101 101),Z2991,Z2991⟩,⟨Z4014,(R (R (R Z7567 u83 83) u85 85) u89 89),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4270,(R (R Z7697 u89 89) u101 101),(R Z294 u69 69)⟩,⟨Z1351,Z5453,Z1351,Z1351⟩,⟨Z2165,Z6805,Z2165,Z2165⟩,⟨Z3333,(R Z7274 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z539,Z4488,Z539,Z539⟩,⟨(R u32 Z1521 32),(R Z6000 u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2318,(R Z6935 u89 89),Z2318,Z2318⟩,⟨Z3560,(R Z7370 u101 101),Z3560,Z3560⟩⟩,⟨⟨Z735,Z4694,Z735,Z735⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6288,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 Z2775 118),Z7073,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3827,Z7488,Z3827,Z3827⟩⟩,⟨⟨Z1133,Z5057,Z1133,Z1133⟩,⟨(R u118 Z1966 118),Z6568,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7185 u74 74),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z4064,(R (R Z7589 u83 83) u101 101),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4126,(R Z7617 u83 83),Z141⟩,⟨Z1184,Z5182,Z1184,Z1184⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z6723 u101 101),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z3151,(R Z7213 u74 74),Z3151,Z3151⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4350,Z7737,(R (R Z352 u67 67) u69 69)⟩,⟨Z1405,Z5649,Z1405,Z1405⟩,⟨Z2217,(R Z6836 u89 89),Z2217,Z2217⟩,⟨Z3427,(R Z7308 u85 85),Z3427,Z3427⟩⟩,⟨⟨Z600,Z4550,Z600,Z600⟩,⟨(R u32 Z1573 32),Z6111,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),(R Z6975 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3644,Z7410,Z3644,Z3644⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4768,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6372 u101 101),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2834 u115 115),(R Z7104 u83 83),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3869,(R (R Z7514 u89 89) u101 101),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z187,Z4192,(R (R Z7644 u85 85) u101 101),Z187⟩,⟨(R u32 Z1218 32),Z5217,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3207 u110 110),(R (R Z7234 u74 74) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z391,Z4402,Z7780,Z391⟩,⟨(R u32 Z1431 32),Z5752,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),Z6878,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3463,(R Z7330 u83 83),Z3463,Z3463⟩⟩,⟨⟨(R u5 Z638 5),Z4614,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1605 96),(R Z6179 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2469 48),(R Z7009 u101 101),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3680,(R Z7432 u85 85),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4907,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1845,(R (R Z6449 u85 85) u89 89),Z1845,Z1845⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z7125 u89 89),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,⟨Z3976,(R Z7543 u101 101),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4234,(R Z7670 u85 85),(R u5 Z249 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5309,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2130 u121 121),Z6784,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3264,(R Z7255 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4448,Z7832,(R (R Z481 u2 2) u9 9)⟩,⟨Z1486,Z5864,Z1486,Z1486⟩,⟨(R Z2292 u124 124),(R (R Z6906 u74 74) u89 89),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3521,(R Z7350 u89 89),Z3521,Z3521⟩⟩,⟨⟨Z689,(R Z4662 u124 124),Z689,Z689⟩,⟨(R u96 Z1647 96),(R Z6245 u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R Z7056 u85 85),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124)⟩,⟨Z3739,Z7459,Z3739,Z3739⟩⟩,⟨⟨(R Z1036 u83 83),Z4935,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1866,(R Z6496 u89 89),Z1866,Z1866⟩,⟨(R (R Z2997 u114 114) u121 121),Z7167,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z4026,(R (R Z7571 u83 83) u85 85),Z4026,Z4026⟩⟩⟩,⟨⟨⟨Z299,Z4286,(R Z7704 u89 89),Z299⟩,⟨(R (R Z1357 u74 74) u89 89),Z5505,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z6810 u83 83) u101 101),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3351,(R Z7287 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z545,Z4496,Z545,Z545⟩,⟨(R u32 Z1531 32),Z6029,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),(R Z6947 u85 85),(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3572,(R Z7376 u101 101),Z3572,Z3572⟩⟩,⟨⟨Z749,Z4706,Z749,Z749⟩,⟨Z1723,(R Z6308 u89 89),Z1723,Z1723⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7080,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3831,(R Z7494 u83 83),Z3831,Z3831⟩⟩,⟨⟨(R u118 Z1139 118),Z5064,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1978,(R Z6602 u101 101),Z1978,Z1978⟩,⟨(R Z3078 u52 52),(R Z7193 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z4074,(R Z7595 u83 83),Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R Z7602 u83 83),(R u65 Z22 65)⟩,⟨Z1149,(R Z5070 u124 124),Z1149,Z1149⟩,⟨Z1993,Z6641,Z1993,Z1993⟩,⟨Z3121,(R Z7200 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u5 Z314 5),Z4306,(R (R Z7711 u89 89) u101 101),(R u5 Z314 5)⟩,⟨Z1368,Z5561,Z1368,Z1368⟩,⟨Z2199,(R Z6819 u85 85),Z2199,Z2199⟩,⟨Z3392,Z7293,Z3392,Z3392⟩⟩,⟨⟨(R Z560 u67 67),Z4514,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1546 96),Z6048,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z6957,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3613,Z7393,Z3613,Z3613⟩⟩,⟨⟨Z771,(R Z4722 u124 124),Z771,Z771⟩,⟨Z1749,Z6324,Z1749,Z1749⟩,⟨Z2795,Z7086,Z2795,Z2795⟩,⟨Z3856,(R (R Z7501 u85 85) u89 89),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4142,(R Z7631 u83 83),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1198 u85 85),Z5197,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),(R Z6735 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3157 u121 121),(R (R (R Z7219 u74 74) u83 83) u101 101),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z366,Z4370,(R Z7746 u101 101),Z366⟩,⟨(R Z1411 u83 83),Z5692,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2225,Z6847,Z2225,Z2225⟩,⟨Z3434,Z7313,Z3434,Z3434⟩⟩,⟨⟨(R Z614 u74 74),Z4570,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1578 32),(R Z6127 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2409 48),(R Z6982 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3652,(R Z7416 u83 83),Z3652,Z3652⟩⟩,⟨⟨Z894,Z4774,Z894,Z894⟩,⟨(R (R Z1814 u67 67) u115 115),Z6400,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2840,(R Z7109 u85 85),Z2840,Z2840⟩,⟨Z3876,(R Z7523 u101 101),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4202,(R Z7651 u85 85),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1235 96),Z5228,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R Z6763 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3234,(R (R Z7239 u74 74) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z404,Z4414,(R Z7799 u101 101),Z404⟩,⟨(R u96 Z1450 96),Z5800,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z6883,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3498,(R (R Z7335 u85 85) u101 101),Z3498,Z3498⟩⟩,⟨⟨Z651,Z4630,Z651,Z651⟩,⟨(R u32 Z1627 32),(R (R Z6202 u74 74) u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2485 112),Z7034,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3701,(R Z7437 u89 89),Z3701,Z3701⟩⟩,⟨⟨Z992,Z4921,Z992,Z992⟩,⟨Z1851,(R Z6458 u85 85),Z1851,Z1851⟩,⟨Z2958,Z7136,Z2958,Z2958⟩,⟨Z3990,Z7550,Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z284,Z4248,(R Z7685 u85 85),Z284⟩,⟨Z1314,Z5417,Z1314,Z1314⟩,⟨Z2144,Z6792,Z2144,Z2144⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7263 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z519,Z4466,Z519,Z519⟩,⟨(R (R Z1513 u85 85) u89 89),Z5871,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2306,(R Z6915 u74 74),Z2306,Z2306⟩,⟨Z3540,Z7359,Z3540,Z3540⟩⟩,⟨⟨Z697,Z4676,Z697,Z697⟩,⟨(R u96 Z1652 96),Z6260,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7064,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3761,(R Z7466 u101 101),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5005,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1924,(R Z6532 u89 89),Z1924,Z1924⟩,⟨Z3009,(R (R Z7176 u74 74) u85 85),Z3009,Z3009⟩,⟨Z4046,(R (R Z7578 u83 83) u89 89),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4104,(R (R Z7608 u83 83) u101 101),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1159,Z5147,Z1159,Z1159⟩,⟨Z2002,Z6713,Z2002,Z2002⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7204 u74 74) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z334,Z4322,(R Z7727 u89 89),Z334⟩,⟨Z1375,Z5583,Z1375,Z1375⟩,⟨Z2205,(R Z6825 u85 85),Z2205,Z2205⟩,⟨Z3397,Z7298,Z3397,Z3397⟩⟩,⟨⟨Z567,Z4530,Z567,Z567⟩,⟨(R u96 Z1556 96),Z6065,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R (R Z6963 u83 83) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3617,(R Z7399 u85 85),Z3617,Z3617⟩⟩,⟨⟨(R Z775 u111 111),Z4733,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1759 u114 114),(R Z6354 u85 85),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7095 u83 83) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3861,(R Z7505 u85 85),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z178,Z4158,(R (R (R Z7635 u85 85) u89 89) u101 101),Z178⟩,⟨(R u32 Z1203 32),Z5203,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z6744,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3181,(R (R Z7225 u74 74) u83 83),Z3181,Z3181⟩⟩,⟨⟨Z378,Z4386,Z7764,Z378⟩,⟨(R u32 Z1418 32),Z5724,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2235,Z6855,Z2235,Z2235⟩,⟨Z3451,(R (R Z7321 u83 83) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R u5 Z620 5),Z4586,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1582 32),(R Z6140 u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2457 48),Z6992,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3660,(R (R Z7423 u85 85) u89 89),Z3660,Z3660⟩⟩,⟨⟨Z926,Z4779,Z926,Z926⟩,⟨Z1820,(R (R Z6408 u83 83) u89 89),Z1820,Z1820⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7115 u85 85),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,⟨Z3880,Z7532,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4214,(R Z7658 u85 85),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u96 Z1242 96),Z5241,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,(R Z6768 u89 89),Z2083,Z2083⟩,⟨Z3250,(R (R Z7245 u74 74) u89 89),Z3250,Z3250⟩⟩,⟨⟨(R u65 Z450 65),Z4426,(R Z7813 u101 101),(R u65 Z450 65)⟩,⟨Z1466,Z5816,Z1466,Z1466⟩,⟨(R u48 Z2261 48),Z6892,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3506,(R Z7341 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R Z665 u69 69),Z4646,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1637 32),(R Z6223 u74 74),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u113 Z2520 113),(R (R Z7042 u74 74) u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3708,(R Z7443 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R Z1015 u52 52),Z4926,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1856 116),(R Z6465 u85 85),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u50 Z2964 50),Z7144,(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z4002,Z7563,Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z290,Z4260,(R Z7694 u89 89),Z290⟩,⟨Z1327,Z5432,Z1327,Z1327⟩,⟨Z2159,(R Z6798 u101 101),Z2159,Z2159⟩,⟨Z3324,(R (R Z7269 u74 74) u101 101),Z3324,Z3324⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4482,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z5964 u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2313,(R Z6924 u101 101),Z2313,Z2313⟩,⟨Z3555,Z7367,Z3555,Z3555⟩⟩,⟨⟨(R Z721 u110 110),Z4686,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1656 96),Z6284,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2768 118),(R Z7069 u83 83),(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3821,Z7484,Z3821,Z3821⟩⟩,⟨⟨Z1101,Z5053,Z1101,Z1101⟩,⟨(R Z1950 u54 54),Z6541,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R (R Z3046 u115 115) u121 121) u124 124),(R (R Z7180 u74 74) u101 101),(R (R (R Z3046 u115 115) u121 121) u124 124),(R (R (R Z3046 u115 115) u121 121) u124 124)⟩,⟨Z4056,(R (R Z7584 u83 83) u89 89),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4118,(R Z7614 u83 83),(R u65 Z67 65)⟩,⟨Z1167,Z5164,Z1167,Z1167⟩,⟨Z2022,(R Z6718 u83 83),Z2022,Z2022⟩,⟨Z3135,(R Z7208 u74 74),Z3135,Z3135⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4338,(R Z7732 u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨Z1380,Z5606,Z1380,Z1380⟩,⟨Z2212,(R Z6830 u89 89),Z2212,Z2212⟩,⟨Z3418,Z7305,Z3418,Z3418⟩⟩,⟨⟨Z590,Z4538,Z590,Z590⟩,⟨(R u96 Z1560 96),Z6092,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),(R Z6972 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3632,Z7404,Z3632,Z3632⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4740,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1763 u114 114),Z6365,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2823,(R (R Z7099 u83 83) u101 101),Z2823,Z2823⟩,⟨Z3866,(R Z7511 u85 85),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z184,Z4182,(R (R Z7641 u85 85) u89 89),Z184⟩,⟨(R u32 Z1212 32),Z5213,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),(R Z6750 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3191,(R (R Z7229 u74 74) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z383,Z4396,(R Z7773 u101 101),Z383⟩,⟨(R u32 Z1425 32),Z5743,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2240 u111 111),(R Z6861 u101 101),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3456,(R Z7325 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u5 Z632 5),Z4602,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1602 96),Z6159,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2464 48),Z7000,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3672,(R Z7427 u85 85),Z3672,Z3672⟩⟩,⟨⟨(R Z933 u114 114),Z4903,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R Z1842 u52 52),(R Z6440 u83 83),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2872 116),(R Z7119 u89 89),(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3885,Z7538,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4228,(R (R Z7664 u85 85) u101 101),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1255,Z5261,Z1255,Z1255⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6777,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3260 u111 111),(R (R Z7249 u74 74) u101 101),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z475,Z4442,(R Z7817 u101 101),Z475⟩,⟨Z1483,Z5859,Z1483,Z1483⟩,⟨(R u112 Z2279 112),(R Z6903 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3514,(R (R Z7345 u89 89) u101 101),Z3514,Z3514⟩⟩,⟨⟨(R Z670 u69 69),Z4656,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1644 96),Z6234,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7053,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3724,Z7452,Z3724,Z3724⟩⟩,⟨⟨(R u116 Z1031 116),Z4930,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1860 116),(R Z6484 u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R Z2993 u114 114) u121 121) u124 124),(R Z7150 u101 101),(R (R (R Z2993 u114 114) u121 121) u124 124),(R (R (R Z2993 u114 114) u121 121) u124 124)⟩,⟨Z4018,(R (R Z7568 u83 83) u85 85),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4274,(R Z7701 u89 89),(R Z295 u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5484,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2170,(R (R Z6806 u83 83) u85 85),Z2170,Z2170⟩,⟨Z3335,(R Z7275 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z541,Z4490,Z541,Z541⟩,⟨(R u32 Z1522 32),Z6004,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2319,(R Z6938 u101 101),Z2319,Z2319⟩,⟨Z3561,(R Z7373 u101 101),Z3561,Z3561⟩⟩,⟨⟨Z745,(R Z4698 u124 124),Z745,Z745⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6292,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 Z2776 118),(R Z7074 u101 101),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3828,(R (R Z7489 u83 83) u85 85),Z3828,Z3828⟩⟩,⟨⟨(R u118 Z1134 118),Z5058,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1969 118),(R Z6572 u101 101),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z3073 u52 52),(R Z7186 u74 74),(R Z3073 u52 52),(R Z3073 u52 52)⟩,⟨Z4066,(R Z7590 u83 83),Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4130,(R Z7627 u83 83),Z158⟩,⟨Z1194,Z5186,Z1194,Z1194⟩,⟨(R Z2028 u111 111),Z6727,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z3152 u121 121),(R Z7214 u74 74),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z353,Z4354,Z7739,Z353⟩,⟨(R (R Z1407 u83 83) u89 89),Z5652,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2218,(R Z6837 u89 89),Z2218,Z2218⟩,⟨Z3428,(R Z7309 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z601,Z4558,Z601,Z601⟩,⟨(R u32 Z1574 32),Z6115,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),(R Z6978 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3645,(R (R Z7411 u83 83) u85 85),Z3645,Z3645⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4769,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6389,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2835 u115 115),(R Z7105 u83 83),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3872,(R Z7515 u89 89),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4194,(R Z7645 u85 85),(R Z188 u67 67)⟩,⟨(R u32 Z1219 32),Z5222,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R Z6754 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3211,(R (R Z7235 u74 74) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z392,Z4404,Z7781,Z392⟩,⟨(R u32 Z1432 32),Z5785,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),Z6879,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3464,(R Z7331 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z645,Z4618,Z645,Z645⟩,⟨(R u96 Z1606 96),(R (R Z6185 u74 74) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2471 48),(R Z7012 u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3684,(R Z7433 u85 85),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4911,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1846,(R (R Z6450 u85 85) u89 89),Z1846,Z1846⟩,⟨(R u118 Z2882 118),(R Z7129 u101 101),(R u118 Z2882 118),(R u118 Z2882 118)⟩,⟨Z3978,(R Z7544 u101 101),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z261,Z4236,(R Z7671 u85 85),Z261⟩,⟨Z1307,Z5312,Z1307,Z1307⟩,⟨(R Z2133 u121 121),(R Z6785 u101 101),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7256 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4450,Z7850,(R (R Z483 u2 2) u9 9)⟩,⟨Z1489,Z5865,Z1489,Z1489⟩,⟨Z2295,(R Z6907 u74 74),Z2295,Z2295⟩,⟨Z3528,(R Z7351 u89 89),Z3528,Z3528⟩⟩,⟨⟨Z692,Z4666,Z692,Z692⟩,⟨(R u96 Z1648 96),(R Z6246 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7057 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3756,Z7460,Z3756,Z3756⟩⟩,⟨⟨Z1044,Z4959,Z1044,Z1044⟩,⟨Z1873,(R (R Z6502 u89 89) u101 101),Z1873,Z1873⟩,⟨(R (R Z2998 u114 114) u124 124),Z7168,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩,⟨Z4028,(R (R Z7574 u83 83) u85 85),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z300,Z4288,(R (R Z7705 u89 89) u101 101),Z300⟩,⟨(R (R Z1358 u74 74) u89 89),Z5508,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6814 u83 83),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3352,(R Z7288 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z548,Z4498,Z548,Z548⟩,⟨(R u32 Z1532 32),(R Z6036 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6948 u89 89),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3589,Z7380,Z3589,Z3589⟩⟩,⟨⟨Z761,(R Z4710 u124 124),Z761,Z761⟩,⟨(R u50 Z1724 50),Z6313,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7081,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3832,(R Z7497 u83 83),Z3832,Z3832⟩⟩,⟨⟨(R u118 Z1140 118),Z5065,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1983,(R Z6613 u101 101),Z1983,Z1983⟩,⟨Z3105,(R (R Z7194 u74 74) u101 101),Z3105,Z3105⟩,⟨Z4078,(R Z7596 u83 83),Z4078,Z4078⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R Z7603 u83 83),(R u65 Z23 65)⟩,⟨Z1151,Z5071,Z1151,Z1151⟩,⟨Z1994,Z6652,Z1994,Z1994⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7201 u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u5 Z315 5),Z4310,(R Z7715 u89 89),(R u5 Z315 5)⟩,⟨Z1369,Z5564,Z1369,Z1369⟩,⟨Z2200,(R Z6820 u85 85),Z2200,Z2200⟩,⟨Z3393,(R Z7294 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R Z562 u67 67),Z4518,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1547 96),(R Z6054 u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R (R Z6959 u83 83) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3614,Z7395,Z3614,Z3614⟩⟩,⟨⟨(R Z772 u111 111),(R Z4726 u124 124),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1751,Z6348,Z1751,Z1751⟩,⟨Z2796,(R Z7087 u101 101),Z2796,Z2796⟩,⟨Z3858,(R Z7502 u85 85),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4146,(R Z7632 u83 83),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1199 u83 83),Z5198,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2038 48),(R Z6736 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3158,(R (R Z7220 u74 74) u83 83),Z3158,Z3158⟩⟩,⟨⟨Z374,Z4374,(R Z7747 u101 101),Z374⟩,⟨(R (R Z1412 u83 83) u89 89),Z5704,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2229,(R Z6848 u101 101),Z2229,Z2229⟩,⟨Z3436,Z7317,Z3436,Z3436⟩⟩,⟨⟨Z616,Z4574,Z616,Z616⟩,⟨(R u32 Z1579 32),Z6129,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2410 48),(R (R Z6984 u89 89) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3654,(R Z7419 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R u50 Z898 50),Z4775,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6401 u83 83) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z2861 u52 52) u54 54),(R (R Z7110 u85 85) u101 101),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩,⟨Z3877,Z7524,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4206,(R (R Z7652 u85 85) u101 101),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1236 96),Z5236,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z6764,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3235,(R (R (R Z7240 u74 74) u89 89) u101 101),Z3235,Z3235⟩⟩,⟨⟨Z405,Z4416,(R Z7801 u101 101),Z405⟩,⟨(R u96 Z1451 96),Z5810,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),Z6887,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3500,(R Z7336 u85 85),Z3500,Z3500⟩⟩,⟨⟨Z654,Z4634,Z654,Z654⟩,⟨(R u32 Z1629 32),(R Z6205 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z7035,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3703,(R Z7440 u89 89),Z3703,Z3703⟩⟩,⟨⟨Z995,Z4922,Z995,Z995⟩,⟨(R u116 Z1852 116),(R Z6460 u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2959,Z7138,Z2959,Z2959⟩,⟨Z3994,Z7551,Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z287,Z4250,(R Z7688 u89 89),Z287⟩,⟨Z1315,Z5423,Z1315,Z1315⟩,⟨Z2145,(R Z6793 u83 83),Z2145,Z2145⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7264 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z522,Z4470,Z522,Z522⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5872 u124 124),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2307,(R Z6916 u74 74),Z2307,Z2307⟩,⟨Z3542,Z7360,Z3542,Z3542⟩⟩,⟨⟨Z705,Z4678,Z705,Z705⟩,⟨(R u96 Z1653 96),(R Z6262 u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2718 113),Z7066,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3762,(R Z7467 u101 101),Z3762,Z3762⟩⟩,⟨⟨Z1095,Z5011,Z1095,Z1095⟩,⟨Z1931,Z6533,Z1931,Z1931⟩,⟨Z3018,(R (R Z7177 u74 74) u89 89),Z3018,Z3018⟩,⟨Z4050,(R (R Z7579 u83 83) u89 89),Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4106,(R (R Z7609 u83 83) u101 101),(R u65 Z62 65)⟩,⟨Z1160,Z5158,Z1160,Z1160⟩,⟨Z2009,(R Z6714 u74 74),Z2009,Z2009⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7205 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z335,Z4326,(R Z7728 u89 89),Z335⟩,⟨Z1376,Z5586,Z1376,Z1376⟩,⟨Z2208,(R Z6826 u85 85),Z2208,Z2208⟩,⟨Z3399,(R Z7299 u101 101),Z3399,Z3399⟩⟩,⟨⟨Z568,Z4532,Z568,Z568⟩,⟨(R u96 Z1557 96),(R Z6070 u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z6968 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3618,(R Z7400 u89 89),Z3618,Z3618⟩⟩,⟨⟨Z777,Z4734,Z777,Z777⟩,⟨Z1760,(R Z6355 u85 85),Z1760,Z1760⟩,⟨Z2815,(R (R Z7096 u83 83) u89 89),Z2815,Z2815⟩,⟨Z3862,(R Z7508 u85 85),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z179,Z4162,(R (R Z7636 u85 85) u89 89),Z179⟩,⟨(R u32 Z1206 32),Z5206,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z6745,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3182 u54 54),(R (R Z7226 u74 74) u83 83),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z379,Z4390,Z7768,Z379⟩,⟨(R u32 Z1419 32),Z5733,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2236 u111 111),(R Z6856 u101 101),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3452,(R Z7322 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z621,Z4590,Z621,Z621⟩,⟨(R u96 Z1599 96),Z6153,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2460 48),(R Z6993 u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3663,(R Z7424 u85 85),Z3663,Z3663⟩⟩,⟨⟨Z930,Z4782,Z930,Z930⟩,⟨Z1822,(R Z6412 u83 83),Z1822,Z1822⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z7116 u85 85),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,⟨Z3881,Z7535,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4218,(R Z7659 u85 85),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1244 96),Z5247,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,Z6769,Z2084,Z2084⟩,⟨Z3252,(R (R Z7246 u74 74) u89 89),Z3252,Z3252⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4430,(R Z7814 u101 101),(R (R Z455 u74 74) u89 89)⟩,⟨Z1471,Z5837,Z1471,Z1471⟩,⟨(R u112 Z2269 112),(R Z6893 u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3508,(R Z7342 u85 85),Z3508,Z3508⟩⟩,⟨⟨(R Z666 u69 69),Z4650,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1639 32),(R Z6224 u74 74),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R Z7045 u74 74) u101 101),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3716,(R Z7445 u101 101),Z3716,Z3716⟩⟩,⟨⟨(R u116 Z1028 116),Z4927,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1857,(R Z6466 u85 85),Z1857,Z1857⟩,⟨Z2965,(R Z7145 u101 101),Z2965,Z2965⟩,⟨Z4006,Z7565,Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z291,Z4262,(R Z7695 u89 89),Z291⟩,⟨Z1333,Z5436,Z1333,Z1333⟩,⟨Z2162,Z6803,Z2162,Z2162⟩,⟨Z3328,(R (R Z7270 u74 74) u101 101),Z3328,Z3328⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4484,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1519,(R Z5988 u89 89),Z1519,Z1519⟩,⟨Z2314,Z6930,Z2314,Z2314⟩,⟨Z3557,Z7368,Z3557,Z3557⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4690,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1657 96),Z6285,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 Z2770 118),(R Z7070 u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3823,Z7485,Z3823,Z3823⟩⟩,⟨⟨(R Z1119 u54 54),(R Z5055 u124 124),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1962 118),Z6557,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R (R Z3047 u115 115) u121 121) u124 124),(R Z7181 u74 74),(R (R (R Z3047 u115 115) u121 121) u124 124),(R (R (R Z3047 u115 115) u121 121) u124 124)⟩,⟨Z4058,(R (R Z7585 u83 83) u89 89),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4122,(R Z7615 u83 83),(R u65 Z68 65)⟩,⟨Z1172,Z5173,Z1172,Z1172⟩,⟨(R (R Z2024 u101 101) u111 111),(R Z6719 u85 85),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3141,(R Z7211 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4342,(R Z7733 u101 101),(R (R Z348 u67 67) u69 69)⟩,⟨Z1385,Z5624,Z1385,Z1385⟩,⟨Z2213,(R (R Z6831 u89 89) u101 101),Z2213,Z2213⟩,⟨Z3420,Z7306,Z3420,Z3420⟩⟩,⟨⟨Z591,(R Z4542 u124 124),Z591,Z591⟩,⟨(R u96 Z1561 96),(R Z6104 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),(R Z6973 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3639,Z7408,Z3639,Z3639⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4750,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z6368,Z1765,Z1765⟩,⟨Z2827,(R Z7100 u83 83),Z2827,Z2827⟩,⟨Z3867,(R Z7512 u89 89),Z3867,Z3867⟩⟩⟩,⟨⟨⟨Z185,Z4186,(R (R Z7642 u85 85) u89 89),Z185⟩,⟨(R u32 Z1215 32),Z5215,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R (R Z6751 u74 74) u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 Z3193 118),(R (R (R Z7230 u74 74) u85 85) u101 101),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z385,Z4398,(R Z7774 u101 101),Z385⟩,⟨(R u32 Z1426 32),Z5746,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2241 u111 111),(R Z6862 u101 101),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3460,(R Z7328 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u5 Z633 5),Z4606,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1603 96),(R Z6172 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2465 48),(R Z7001 u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3675,(R Z7430 u85 85),Z3675,Z3675⟩⟩,⟨⟨(R Z934 u114 114),Z4904,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R Z1843 u52 52),(R Z6444 u83 83),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2873 116),(R (R Z7120 u89 89) u101 101),(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3886,(R Z7539 u101 101),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u5 Z218 5),Z4230,(R (R Z7665 u85 85) u101 101),(R u5 Z218 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5266,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2110,(R Z6781 u85 85),Z2110,Z2110⟩,⟨(R Z3261 u111 111),(R Z7253 u74 74),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z478,Z4444,Z7828,Z478⟩,⟨Z1484,(R Z5861 u124 124),Z1484,Z1484⟩,⟨(R u112 Z2281 112),(R (R Z6904 u74 74) u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3515,(R Z7346 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z671,Z4658,Z671,Z671⟩,⟨(R u96 Z1645 96),Z6236,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2673 116),Z7054,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3733,(R Z7453 u101 101),Z3733,Z3733⟩⟩,⟨⟨(R u116 Z1034 116),Z4931,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1863 116),(R Z6488 u85 85),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R Z2994 u114 114) u121 121) u124 124),(R Z7151 u101 101),(R (R (R Z2994 u114 114) u121 121) u124 124),(R (R (R Z2994 u114 114) u121 121) u124 124)⟩,⟨Z4022,(R (R Z7569 u83 83) u85 85),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4278,(R Z7702 u89 89),(R Z296 u69 69)⟩,⟨(R Z1355 u89 89),Z5487,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2176,(R (R Z6807 u83 83) u89 89),Z2176,Z2176⟩,⟨Z3337,(R Z7276 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z542,Z4492,Z542,Z542⟩,⟨(R u32 Z1523 32),Z6020,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,Z6943,Z2340,Z2340⟩,⟨Z3564,(R Z7374 u101 101),Z3564,Z3564⟩⟩,⟨⟨Z747,(R Z4700 u124 124),Z747,Z747⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6302 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2780 118),Z7075,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3829,(R (R Z7490 u83 83) u89 89),Z3829,Z3829⟩⟩,⟨⟨(R u118 Z1137 118),Z5059,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1972 u101 101) u110 110),Z6588,(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨Z3075,(R (R Z7190 u74 74) u85 85),Z3075,Z3075⟩,⟨Z4068,(R Z7593 u83 83),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4134,(R Z7628 u83 83),Z159⟩,⟨(R (R Z1195 u83 83) u85 85),Z5189,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2029 u101 101) u111 111),Z6729,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R Z3153 u121 121),(R (R (R Z7215 u74 74) u83 83) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z354,(R Z4358 u124 124),(R Z7741 u101 101),Z354⟩,⟨(R (R Z1408 u83 83) u89 89),Z5656,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2219,(R Z6840 u101 101),Z2219,Z2219⟩,⟨Z3430,Z7310,Z3430,Z3430⟩⟩,⟨⟨Z611,Z4560,Z611,Z611⟩,⟨(R u32 Z1575 32),(R Z6120 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2406 48),(R Z6979 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3647,(R (R Z7412 u83 83) u89 89),Z3647,Z3647⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4770,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6392,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2836 u115 115),(R Z7106 u83 83),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3873,(R Z7519 u89 89),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4196,(R Z7648 u85 85),(R Z189 u67 67)⟩,⟨(R u32 Z1221 32),Z5224,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R (R Z6756 u74 74) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3222,(R (R Z7236 u74 74) u85 85),Z3222,Z3222⟩⟩,⟨⟨Z398,Z4406,Z7792,Z398⟩,⟨(R u96 Z1440 96),Z5788,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z6880,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3465,(R (R Z7332 u85 85) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z647,Z4622,Z647,Z647⟩,⟨(R u96 Z1607 96),(R (R Z6186 u74 74) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),(R Z7013 u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3688,(R Z7434 u89 89),Z3688,Z3688⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4913,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1847 116),(R (R Z6452 u85 85) u89 89),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2885 116),Z7130,(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3982,(R Z7545 u101 101),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z262,Z4238,(R Z7672 u85 85),Z262⟩,⟨Z1309,Z5341,Z1309,Z1309⟩,⟨(R Z2134 u121 121),Z6786,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7257 u74 74) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4454,Z7851,(R (R Z484 u2 2) u9 9)⟩,⟨Z1490,(R Z5867 u124 124),Z1490,Z1490⟩,⟨Z2302,(R (R Z6909 u74 74) u101 101),Z2302,Z2302⟩,⟨Z3531,Z7353,Z3531,Z3531⟩⟩,⟨⟨Z693,Z4670,Z693,Z693⟩,⟨(R u96 Z1649 96),(R Z6248 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),Z7059,(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124)⟩,⟨Z3758,(R Z7461 u101 101),Z3758,Z3758⟩⟩,⟨⟨(R u5 Z1045 5),Z4967,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R u5 Z1875 5),(R Z6524 u89 89),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2999,Z7169,Z2999,Z2999⟩,⟨Z4030,(R (R Z7575 u83 83) u85 85),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z308,Z4290,(R (R Z7708 u89 89) u101 101),Z308⟩,⟨(R Z1359 u74 74),Z5535,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6816 u83 83),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3357,(R Z7289 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z550,(R Z4502 u124 124),Z550,Z550⟩,⟨(R u32 Z1533 32),Z6040,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),Z6949,(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3591,Z7381,Z3591,Z3591⟩⟩,⟨⟨Z762,Z4714,Z762,Z762⟩,⟨(R u50 Z1726 50),Z6315,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7082 u83 83),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3852,(R Z7498 u83 83),Z3852,Z3852⟩⟩,⟨⟨(R u118 Z1141 118),Z5066,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1988,(R Z6616 u101 101),Z1988,Z1988⟩,⟨Z3108,(R Z7195 u74 74),Z3108,Z3108⟩,⟨Z4080,(R (R Z7597 u83 83) u101 101),Z4080,Z4080⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4098,(R Z7604 u83 83),(R u65 Z31 65)⟩,⟨Z1154,Z5072,Z1154,Z1154⟩,⟨Z1996,Z6692,Z1996,Z1996⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7202 u74 74) u83 83),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u5 Z316 5),Z4314,(R Z7716 u89 89),(R u5 Z316 5)⟩,⟨Z1371,Z5565,Z1371,Z1371⟩,⟨Z2203,(R (R Z6821 u85 85) u101 101),Z2203,Z2203⟩,⟨Z3394,(R Z7295 u85 85),Z3394,Z3394⟩⟩,⟨⟨(R Z564 u67 67),Z4522,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1548 96),(R Z6056 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R Z6961 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3615,Z7396,Z3615,Z3615⟩⟩,⟨⟨(R Z773 u111 111),Z4730,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1753,(R Z6352 u83 83),Z1753,Z1753⟩,⟨Z2797,Z7091,Z2797,Z2797⟩,⟨Z3859,(R Z7503 u85 85),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4150,(R (R Z7633 u85 85) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1200 u83 83) u85 85),Z5200,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2039 48),(R Z6737 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3179 u54 54),(R (R Z7223 u74 74) u83 83),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z375,Z4378,Z7752,Z375⟩,⟨Z1413,(R Z5706 u124 124),Z1413,Z1413⟩,⟨Z2230,Z6852,Z2230,Z2230⟩,⟨Z3437,Z7318,Z3437,Z3437⟩⟩,⟨⟨(R Z617 u74 74),(R Z4578 u124 124),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1580 32),Z6133,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2411 48),(R Z6989 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3656,(R Z7421 u83 83),Z3656,Z3656⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4777,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6402 u83 83) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2862 u52 52) u54 54),(R Z7111 u85 85),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩,⟨Z3878,Z7528,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4210,(R Z7653 u85 85),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u96 Z1238 96),Z5237,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R Z6766 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3236,(R (R Z7241 u74 74) u89 89),Z3236,Z3236⟩⟩,⟨⟨(R u65 Z443 65),Z4418,(R Z7802 u101 101),(R u65 Z443 65)⟩,⟨(R u96 Z1456 96),Z5813,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),(R Z6888 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3503,(R Z7339 u85 85),Z3503,Z3503⟩⟩,⟨⟨Z660,(R Z4638 u124 124),Z660,Z660⟩,⟨(R u32 Z1630 32),(R Z6208 u74 74),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2516 113),Z7036,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3704,(R Z7441 u89 89),Z3704,Z3704⟩⟩,⟨⟨Z997,Z4923,Z997,Z997⟩,⟨Z1853,(R (R Z6462 u85 85) u101 101),Z1853,Z1853⟩,⟨(R u50 Z2961 50),Z7141,(R u50 Z2961 50),(R u50 Z2961 50)⟩,⟨Z3996,Z7561,Z3996,Z3996⟩⟩⟩,⟨⟨⟨Z288,Z4254,(R (R Z7689 u89 89) u101 101),Z288⟩,⟨Z1316,Z5427,Z1316,Z1316⟩,⟨Z2146,(R Z6794 u85 85),Z2146,Z2146⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7265 u74 74) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z531,Z4474,Z531,Z531⟩,⟨(R Z1516 u85 85),Z5955,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2310,(R Z6920 u85 85),Z2310,Z2310⟩,⟨Z3543,(R Z7362 u101 101),Z3543,Z3543⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4680,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1654 96),Z6268,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 Z2763 118),Z7067,(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3763,Z7470,Z3763,Z3763⟩⟩,⟨⟨Z1096,Z5045,Z1096,Z1096⟩,⟨Z1946,Z6536,Z1946,Z1946⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7178 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4052,(R (R (R Z7580 u83 83) u89 89) u101 101),Z4052,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4110 u124 124),(R (R Z7610 u83 83) u101 101),(R u65 Z64 65)⟩,⟨Z1161,Z5160,Z1161,Z1161⟩,⟨Z2010,Z6716,Z2010,Z2010⟩,⟨Z3133,(R Z7206 u74 74),Z3133,Z3133⟩⟩,⟨⟨Z336,Z4330,(R Z7730 u89 89),Z336⟩,⟨Z1377,Z5597,Z1377,Z1377⟩,⟨Z2209,(R Z6827 u85 85),Z2209,Z2209⟩,⟨Z3412,Z7300,Z3412,Z3412⟩⟩,⟨⟨Z587,Z4534,Z587,Z587⟩,⟨(R u96 Z1558 96),(R Z6072 u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R Z6970 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3619,Z7401,Z3619,Z3619⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4736,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1761 u114 114),(R Z6357 u89 89),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2821,(R Z7097 u83 83),Z2821,Z2821⟩,⟨Z3863,(R Z7509 u85 85),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z180,Z4166,(R (R Z7639 u85 85) u89 89),Z180⟩,⟨(R u32 Z1209 32),Z5208,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),(R Z6748 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3184 u54 54),(R (R (R Z7227 u74 74) u85 85) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z380,Z4392,(R Z7769 u101 101),Z380⟩,⟨(R u32 Z1420 32),Z5737,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2237 u111 111),(R Z6859 u101 101),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3454,(R Z7323 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z622,Z4594,Z622,Z622⟩,⟨(R u96 Z1600 96),Z6154,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2462 48),Z6994,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3665,(R Z7425 u85 85),Z3665,Z3665⟩⟩,⟨⟨(R Z931 u114 114),Z4875,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1825,(R (R Z6418 u83 83) u101 101),Z1825,Z1825⟩,⟨(R u118 Z2869 118),(R Z7117 u85 85),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3883,Z7536,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4222,(R (R Z7660 u85 85) u101 101),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1245 96),Z5258,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6771 u101 101),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3255,(R (R Z7247 u74 74) u89 89),Z3255,Z3255⟩⟩,⟨⟨Z471,Z4434,(R Z7815 u101 101),Z471⟩,⟨Z1473,Z5849,Z1473,Z1473⟩,⟨(R u112 Z2273 112),Z6897,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3510,(R Z7343 u89 89),Z3510,Z3510⟩⟩,⟨⟨(R Z668 u69 69),Z4652,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1642 32),(R Z6228 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7049 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3719,Z7446,Z3719,Z3719⟩⟩,⟨⟨Z1029,Z4928,Z1029,Z1029⟩,⟨(R u116 Z1858 116),(R Z6468 u85 85),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u50 Z2966 50),(R Z7148 u101 101),(R u50 Z2966 50),(R u50 Z2966 50)⟩,⟨Z4010,Z7566,Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z293,Z4266,(R Z7696 u89 89),Z293⟩,⟨Z1348,Z5441,Z1348,Z1348⟩,⟨Z2164,Z6804,Z2164,Z2164⟩,⟨Z3331,(R (R Z7271 u74 74) u101 101),Z3331,Z3331⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4486,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),(R Z5997 u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2315,(R Z6934 u85 85),Z2315,Z2315⟩,⟨Z3559,Z7369,Z3559,Z3559⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨(R u96 Z1658 96),Z6287,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 Z2774 118),(R Z7071 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3826,Z7487,Z3826,Z3826⟩⟩,⟨⟨(R Z1121 u54 54),Z5056,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1963,Z6560,Z1963,Z1963⟩,⟨(R (R (R Z3049 u115 115) u121 121) u124 124),(R Z7184 u74 74),(R (R (R Z3049 u115 115) u121 121) u124 124),(R (R (R Z3049 u115 115) u121 121) u124 124)⟩,⟨Z4062,(R (R Z7586 u83 83) u89 89),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4124,(R Z7616 u83 83),(R u65 Z71 65)⟩,⟨Z1173,Z5176,Z1173,Z1173⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z6720 u89 89),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z3147,(R Z7212 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4346,Z7734,(R (R Z349 u67 67) u69 69)⟩,⟨Z1396,Z5636,Z1396,Z1396⟩,⟨Z2214,(R Z6835 u89 89),Z2214,Z2214⟩,⟨Z3424,(R Z7307 u83 83),Z3424,Z3424⟩⟩,⟨⟨Z599,Z4546,Z599,Z599⟩,⟨Z1572,Z6108,Z1572,Z1572⟩,⟨(R u48 Z2403 48),(R (R Z6974 u85 85) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3642,Z7409,Z3642,Z3642⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4751,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,(R Z6370 u101 101),Z1770,Z1770⟩,⟨Z2833,(R Z7103 u83 83),Z2833,Z2833⟩,⟨Z3868,(R Z7513 u89 89),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z186,Z4190,(R Z7643 u85 85),Z186⟩,⟨(R u32 Z1216 32),Z5216,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R (R Z6752 u74 74) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 Z3202 118),(R (R Z7231 u74 74) u85 85),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z386,Z4400,(R Z7775 u101 101),Z386⟩,⟨(R u32 Z1430 32),Z5749,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,⟨Z3462,(R Z7329 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z634,(R Z4610 u124 124),Z634,Z634⟩,⟨(R u96 Z1604 96),(R Z6177 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2467 48),Z7008,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3677,(R Z7431 u85 85),Z3677,Z3677⟩⟩,⟨⟨Z941,Z4906,Z941,Z941⟩,⟨(R Z1844 u52 52),(R Z6448 u83 83),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7124 u89 89),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,⟨Z3974,(R Z7542 u101 101),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z247,Z4232,(R (R Z7666 u85 85) u101 101),Z247⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5267,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2113,(R Z6782 u89 89),Z2113,Z2113⟩,⟨(R Z3262 u111 111),(R Z7254 u74 74),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4446,Z7830,(R (R Z480 u2 2) u9 9)⟩,⟨Z1485,Z5862,Z1485,Z1485⟩,⟨(R u112 Z2286 112),(R (R Z6905 u74 74) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3519,(R Z7349 u89 89),Z3519,Z3519⟩⟩,⟨⟨Z676,Z4660,Z676,Z676⟩,⟨(R u96 Z1646 96),(R Z6244 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),(R Z7055 u83 83),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124)⟩,⟨Z3735,Z7454,Z3735,Z3735⟩⟩,⟨⟨(R u116 Z1035 116),Z4933,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1864 116),(R Z6492 u85 85),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R (R Z2996 u114 114) u121 121) u124 124),Z7157,(R (R (R Z2996 u114 114) u121 121) u124 124),(R (R (R Z2996 u114 114) u121 121) u124 124)⟩,⟨Z4024,(R (R (R Z7570 u83 83) u85 85) u101 101),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4282,(R Z7703 u89 89),(R Z298 u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5492,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2183 u110 110),(R Z6809 u83 83),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3339,(R Z7277 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z544,Z4494,Z544,Z544⟩,⟨(R u32 Z1530 32),Z6028,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),(R Z6946 u83 83),(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3566,(R Z7375 u101 101),Z3566,Z3566⟩⟩,⟨⟨Z748,Z4702,Z748,Z748⟩,⟨Z1712,(R Z6304 u85 85),Z1712,Z1712⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7078,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3830,(R (R Z7493 u83 83) u101 101),Z3830,Z3830⟩⟩,⟨⟨Z1138,Z5063,Z1138,Z1138⟩,⟨Z1977,Z6592,Z1977,Z1977⟩,⟨(R Z3077 u52 52),(R Z7192 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z4070,(R Z7594 u83 83),Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4136,(R Z7629 u83 83),Z160⟩,⟨(R (R Z1196 u83 83) u85 85),Z5192,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2030,Z6730,Z2030,Z2030⟩,⟨(R Z3154 u121 121),(R (R (R Z7216 u74 74) u83 83) u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z356,Z4362,(R Z7744 u101 101),Z356⟩,⟨(R Z1409 u89 89),Z5662,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2223,Z6844,Z2223,Z2223⟩,⟨Z3432,Z7311,Z3432,Z3432⟩⟩,⟨⟨(R Z612 u74 74),Z4562,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1576 32),(R Z6122 u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2407 48),(R Z6980 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3649,(R Z7413 u83 83),Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4771,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1796,Z6393,Z1796,Z1796⟩,⟨(R Z2838 u115 115),(R (R Z7107 u85 85) u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3874,(R Z7520 u89 89),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4198,(R Z7649 u85 85),(R Z190 u67 67)⟩,⟨(R u96 Z1229 96),Z5225,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6760 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3223,(R (R Z7237 u74 74) u85 85),Z3223,Z3223⟩⟩,⟨⟨Z401,Z4408,Z7794,Z401⟩,⟨(R u96 Z1444 96),Z5795,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z6881,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3467,(R Z7333 u85 85),Z3467,Z3467⟩⟩,⟨⟨Z648,Z4626,Z648,Z648⟩,⟨(R u96 Z1608 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),(R Z7014 u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3697,(R Z7435 u89 89),Z3697,Z3697⟩⟩,⟨⟨Z989,Z4915,Z989,Z989⟩,⟨Z1848,(R Z6453 u85 85),Z1848,Z1848⟩,⟨Z2946,Z7133,Z2946,Z2946⟩,⟨Z3984,Z7548,Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z263,(R Z4242 u124 124),(R Z7683 u85 85),Z263⟩,⟨Z1312,Z5362,Z1312,Z1312⟩,⟨(R Z2135 u121 121),Z6790,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7258 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z512,(R Z4458 u124 124),Z7852,Z512⟩,⟨Z1502,Z5868,Z1502,Z1502⟩,⟨Z2303,(R Z6910 u74 74),Z2303,Z2303⟩,⟨Z3533,(R Z7354 u101 101),Z3533,Z3533⟩⟩,⟨⟨Z694,Z4672,Z694,Z694⟩,⟨(R u96 Z1650 96),(R Z6252 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u116 (R Z2680 u114 114) 116) u124 124),(R Z7060 u101 101),(R (R u116 (R Z2680 u114 114) 116) u124 124),(R (R u116 (R Z2680 u114 114) 116) u124 124)⟩,⟨Z3759,(R Z7464 u101 101),Z3759,Z3759⟩⟩,⟨⟨(R u5 Z1050 5),Z4984,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R u5 Z1880 5),(R Z6525 u89 89),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z3005,(R Z7174 u74 74),Z3005,Z3005⟩,⟨Z4034,(R (R Z7576 u83 83) u85 85),Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z309,Z4294,(R (R Z7709 u89 89) u101 101),Z309⟩,⟨Z1360,Z5541,Z1360,Z1360⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6817 u83 83),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3359,(R Z7290 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z557,Z4506,Z557,Z557⟩,⟨(R u32 Z1534 32),Z6045,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z6951 u101 101),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3595,Z7382,Z3595,Z3595⟩⟩,⟨⟨Z764,Z4718,Z764,Z764⟩,⟨(R u50 Z1729 50),(R Z6318 u101 101),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7083 u85 85),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3854,(R Z7499 u83 83),Z3854,Z3854⟩⟩,⟨⟨(R Z1142 u85 85),Z5067,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1989,(R Z6624 u101 101),Z1989,Z1989⟩,⟨Z3109,(R Z7198 u74 74),Z3109,Z3109⟩,⟨Z4082,(R Z7598 u83 83),Z4082,Z4082⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36566 ok36566)
