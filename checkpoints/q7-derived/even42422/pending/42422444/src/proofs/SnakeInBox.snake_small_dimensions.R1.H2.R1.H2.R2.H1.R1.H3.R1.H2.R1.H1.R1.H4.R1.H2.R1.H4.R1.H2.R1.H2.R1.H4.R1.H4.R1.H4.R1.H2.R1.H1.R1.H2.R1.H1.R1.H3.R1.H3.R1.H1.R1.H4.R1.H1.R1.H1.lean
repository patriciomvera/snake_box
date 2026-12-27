import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s30816 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3375485) (lf 2113542) (lf 2113542)) (node (lf 19998818348) (lf 6863008536317934354460) (lf 19998818348) (lf 19998818348)) (node (lf 990906280989769924) (lf 945844441829752844) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1126035163149394130) (lf 738675003700232214) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 95117487743109) (lf 810737553727979550) (lf 95117487743109) (lf 95117487743109)) (node (lf 1098981675520925860) (lf 8855419026968287068190) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 990910679573217476) (lf 1125990077601628196) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204713140443) (lf 1107970178648227866) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 47830836387863) (lf 963870386754863158) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107381) (lf 9150666020136072118318) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 141303753916526) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178765) (lf 135253084520516) (lf 3178765) (lf 3178765))) (node (node (lf 855771900802187406) (lf 9371864802941729341456) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125908377247941) (lf 8855419052257054507084) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777825) (lf 7231871351402665394188) (lf 1777825) (lf 1777825)) (lf 3195205))) (node (node (node (lf 1543577607) (lf 756694357259911184) (lf 1543577607) (lf 1543577607)) (node (lf 103365905588364) (lf 7896125283639350624284) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465169) (lf 141296774512654) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 13153894422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 25840603766799) (lf 927833893154439208) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252279746726) (lf 9371729710346070769708) (lf 135252279746726) (lf 135252279746726)) (node (lf 1108007568621101266) (lf 13154656324) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 114852675792889672121417788) (lf 7748515306650433257508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 32437673631771) (lf 1117004868713644108) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309039) (lf 7822347327737772490804) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 7453124191697502322696) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 16778215532) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 8043492068447412797464) (lf 1351717) (lf 1351717)) (node (lf 1477229061658451976) (lf 9372026969911710318676) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 15369543845) (lf 909804097925365772) (lf 15369543845) (lf 15369543845)) (lf 3490125))) (node (node (node (lf 92918464454789) (lf 810737553325326360) (lf 92918464454789) (lf 92918464454789)) (node (lf 855780697969049742) (lf 8043555122140730982430) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948497) (lf 10805428246) (lf 16174948497) (lf 16174948497)) (node (lf 13798732086666477617206) (lf 115456103563286) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 927837190414786698) (lf 963864889196724268) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622839) (lf 8855355984270085161004) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 16778215457) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711701987074490430) (lf 1125990074984267812) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 120407194820755) (lf 1135026963804553306) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371806279240076607646) (lf 9372026953419035902006) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604059) (lf 747672312316477448) (lf 8523604059) (lf 8523604059)) (node (lf 3473695) (lf 1107993268392394820) (lf 3473695) (lf 3473695))) (node (node (lf 1368103) (lf 9298275989428408090648) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 141304022384673) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664285675688) (lf 90169483231246) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3514795))) (node (node (node (lf 10403045515) (lf 783715955829489692) (lf 10403045515) (lf 10403045515)) (node (lf 16174686383) (lf 8855274911780210950174) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970819895442) (lf 1157559254988521498) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16712130805) (lf 9224119719063502241818) (lf 16712130805) (lf 16712130805))) (node (node (lf 7674566190327676371080) (lf 1135002774548742190) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 9372080991117006307372) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072629275) (lf 1107996569813041226) (lf 67626072629275) (lf 67626072629275)) (node (lf 3187075) (lf 9224254833649393369126) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730829) (lf 7600761199080276983824) (lf 121508719730829) (lf 121508719730829)) (node (lf 2105529) (lf 9298140900131284402234) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 78074720927756) (lf 778329) (lf 778329)) (lf 3457325)) (node (node (lf 10920724719606218129416) (lf 9297870667660967264284) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59928820162635) (lf 141296371875848) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523735087) (lf 134149948997646) (lf 8523735087) (lf 8523735087)) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 3288703013) (lf 7379535384781250838556) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 88520082178060) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 882795691481792534) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112711552868493) (lf 954852741804097566) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675520925860) (lf 9150666011339979096094) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716100) (lf 11141128230) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 138004481663163) (lf 747687705345048612) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10256777031044749778950) (lf 1135007172595253302) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12685058221) (lf 9372062977818008420398) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 1157562559563251828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 13556891722) (lf 3244303) (lf 3244303))) (node (node (lf 999903581619609742) (lf 9298275985030361579536) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 954875284611965060) (lf 9372026965513663807564) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1925349) (lf 107761535320076) (lf 1925349) (lf 1925349)) (lf 3342661))) (node (node (node (lf 2617434119) (lf 819744752043212816) (lf 2617434119) (lf 2617434119)) (node (lf 4228243495) (lf 9371864809538799108124) (lf 4228243495) (lf 4228243495)) (node (lf 7583965257) (lf 1107974028549603342) (lf 7583965257) (lf 7583965257)) (node (lf 9150688575524852891828) (lf 901142) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 43433863667727) (lf 1080956280485314600) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655861) (lf 8855247897879028072492) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 14094180434) (lf 5973401625) (lf 5973401625)) (node (lf 139104664395965) (lf 9076680879959936892964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1270064574955225115) (lf 1144027565989544014) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341871) (lf 9372026952319524274228) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 738665108095549448) (lf 16980353243) (lf 16980353243)) (node (lf 3244315) (lf 135256305746036) (lf 3244315) (lf 3244315))) (node (node (lf 160531650773029) (lf 7527082313574408159256) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646789) (lf 9372026971011221946454) (lf 1646789) (lf 1646789)) (node (lf 16175112393) (lf 76973196804108) (lf 16175112393) (lf 16175112393)) (lf 3277139))) (node (node (node (lf 92919001391241) (lf 918823944382414872) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719401) (lf 8043564129339985739806) (lf 3288719401) (lf 3288719401)) (node (lf 185823505580115) (lf 141303753916438) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775308983) (lf 90170288537626) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9346855575561) (lf 1144008874291871788) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416524441) (lf 8855364991469339918380) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 1157540566109143108) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118423230) (lf 111061815083046) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 8043618172539944263826) (lf 1135043456478969976) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 96718788214909369626001440) (lf 8043681238323460374586) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 115457848393736) (lf 8523604047) (lf 8523604047)) (node (lf 3260709) (lf 1098993765584830546) (lf 3260709) (lf 3260709))) (node (node (lf 2751782919) (lf 6420178592157042720796) (lf 2751782919) (lf 2751782919)) (node (lf 120410416455883) (lf 725157614459142152) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 91268994875406) (lf 68727060930605) (lf 68727060930605)) (lf 3309933))) (node (node (node (lf 1155085) (lf 900809546141335580) (lf 1155085) (lf 1155085)) (node (lf 11879653521) (lf 8043681222930297585694) (lf 11879653521) (lf 11879653521)) (node (lf 5704933445) (lf 747687708901818404) (lf 5704933445) (lf 5704933445)) (node (lf 16712114361) (lf 10335649818) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161240211) (lf 900818892459933748) (lf 14161240211) (lf 14161240211)) (node (lf 137451705688218) (lf 8043618181331607306286) (lf 137451705688218) (lf 137451705688218)) (node (lf 121510733439179) (lf 115459526344786) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 9076707902657212792870) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 7526983229984559317008) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 9372080998813587701818) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 6125012663782550487052) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359031)) (node (node (lf 11342766245) (lf 6862963500321660567580) (lf 11342766245) (lf 11342766245)) (node (lf 59929625469003) (lf 725157614727577612) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946257) (lf 882783599538503694) (lf 62129856946257) (lf 62129856946257)) (lf 3252619)))) (node (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 7315234829) (lf 8043618171436002656284) (lf 7315234829) (lf 7315234829)) (node (lf 114912858300559) (lf 738678859104550926) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407238955171892) (lf 1107975676205760534) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 112711552966797) (lf 1134996726899245086) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 9371765736944066543656) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 91270270517286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372081034554964132026) (lf 111061680865316) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1677910025) (lf 963872585778118714) (lf 1677910025) (lf 1677910025)) (node (lf 16980091053) (lf 8855256909476329340980) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 76974940848136) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 14093746258) (lf 3440913) (lf 3440913))) (node (node (lf 270361) (lf 6346382606463792283672) (lf 270361) (lf 270361)) (node (lf 14430101705) (lf 8855392031758801862734) (lf 14430101705) (lf 14430101705)) (node (lf 1925283) (lf 9396142092) (lf 1925283) (lf 1925283)) (lf 3539273))) (node (node (node (lf 22541666230281) (lf 963859940119330832) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049777679) (lf 9298140883638609985564) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448521) (lf 141298384551958) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 909834881834975254) (lf 8523817079) (lf 8523817079))) (node (node (lf 96216999387275) (lf 783720904101576748) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825639449) (lf 7600896322462261133356) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 901153) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609204125884) (lf 9076707901557701165092) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 102815008792731) (lf 1117009266760155220) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 7822338321638029361206) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 74774172844040) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 909834884250943556) (lf 3375389) (lf 3375389))) (node (node (lf 125905692598437) (lf 9371783742546483036184) (lf 125905692598437) (lf 125905692598437)) (node (lf 1777865) (lf 9372026973210245202010) (lf 1777865) (lf 1777865)) (node (lf 16712081577) (lf 9529638926) (lf 16712081577) (lf 16712081577)) (lf 3359067))) (node (node (node (lf 756688309946753156) (lf 981874339165716504) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3288702993) (lf 6863008537417445982238) (lf 3288702993) (lf 3288702993)) (node (lf 118211795902611) (lf 17248239642) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144050661371822294) (lf 9076536759274302636058) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 82209907429036952849072136) (lf 900815593925050414) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254890043) (lf 9298113870836938735660) (lf 8254890043) (lf 8254890043)) (node (lf 51133398212635) (lf 1157559257807093828) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056893) (lf 134151559610406) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 6346364587667236257808) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 9298077849736501100602) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 135249057988616) (lf 17114587355) (lf 17114587355)) (lf 3522857)) (node (node (lf 95668787273890) (lf 7379409283991684235292) (lf 95668787273890) (lf 95668787273890)) (node (lf 129207314800843) (lf 10805641224) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329504812) (lf 747675610717143054) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 981874339434151964) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639461) (lf 8855355976573503766558) (lf 3825639461) (lf 3825639461)) (node (lf 7852433477) (lf 1157536165915082788) (lf 7852433477) (lf 7852433477)) (node (lf 69827377979483) (lf 137449289236506) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 5704687641) (lf 963869287243235380) (lf 5704687641) (lf 5704687641)) (node (lf 4094124061) (lf 8855355985369596788782) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 1157562557281550418) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 9002956955159259398182) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915343) (lf 7600833256674315042832) (lf 52228882915343) (lf 52228882915343)) (node (lf 178125984563269) (lf 8855365009061525962828) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105567) (lf 693631315676971020) (lf 2105567) (lf 2105567)) (lf 3375425)) (node (node (lf 11879653541) (lf 8855211860285916020764) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114897932) (lf 738678858970333196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16174948529) (lf 909805197436993550) (lf 16174948529) (lf 16174948529)) (lf 3473785)))) (node (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 9371783744745506291740) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972559) (lf 17248141326) (lf 14966972559) (lf 14966972559)) (node (lf 139104933028021) (lf 91266713174038) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7527046286980976582794) (lf 810740302842593320) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802505322663) (lf 7527055302971760164908) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038163) (lf 141298385141798) (lf 14967038163) (lf 14967038163)) (node (lf 68727732084845) (lf 134151425392676) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 118759605141657) (lf 954873083104755784) (lf 118759605141657) (lf 118759605141657)) (node (lf 4228341815) (lf 7822338320538517733428) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 6051171642093026263048) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 137453047332946) (lf 3178773) (lf 3178773))) (node (node (lf 1319065) (lf 9297861658262689251352) (lf 1319065) (lf 1319065)) (node (lf 1753294) (lf 9372062995410194464846) (lf 1753294) (lf 1753294)) (node (lf 1876165) (lf 882782500026875916) (lf 1876165) (lf 1876165)) (lf 3260747))) (node (node (node (lf 9740061028098951421958) (lf 734173610880778264) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 855780697969049742) (lf 6862945487022662680606) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 2105366) (lf 16174948557) (lf 16174948557)) (node (lf 8121147447) (lf 111057922768918) (lf 8121147447) (lf 8121147447))) (node (node (lf 113811198697611) (lf 900814494413422636) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639513) (lf 9297996777246626889772) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 16375881844) (lf 14564384969) (lf 14564384969)) (node (lf 69827243663423) (lf 9076743930354720194596) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 102814874558603) (lf 1080981569252753494) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325175) (lf 9371864823832450269238) (lf 17114325175) (lf 17114325175)) (node (lf 9298154428528259072156) (lf 7453223270889304653832) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3490077) (lf 945863681269973060) (lf 3490077) (lf 3490077))) (node (node (lf 8412526040113757855906) (lf 9298077831044803428376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14564270277) (lf 9372081028500401651824) (lf 14564270277) (lf 14564270277)) (node (lf 136355549839528) (lf 6051225688587089690638) (lf 136355549839528) (lf 136355549839528)) (lf 3408225))) (node (node (node (lf 900812294652559497) (lf 1144003925751349272) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703057) (lf 7527109338470707314718) (lf 7583703057) (lf 7583703057)) (node (lf 133605361344659) (lf 88521021685786) (lf 133605361344659) (lf 133605361344659)) (node (lf 2039929) (lf 7748380193164053757978) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059469) (lf 963865988708352046) (lf 114908697059469) (lf 114908697059469)) (node (lf 11585104751533025091610) (lf 9150666019036560490540) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909840411) (lf 111061479817290) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105597) (lf 7748515307749944885286) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280076) (lf 8043465042451602014224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 9371873833230728282170) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 9076707886164538376200) (lf 14967038111) (lf 14967038111)) (lf 3260715)) (node (node (lf 26940786663461) (lf 7895918118056491204636) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173263995018) (lf 945844441561317384) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69826572574799) (lf 111060204470286) (lf 69826572574799) (lf 69826572574799)) (lf 3482023))) (node (node (node (lf 95117487743115) (lf 1144003926019784732) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716799950966136868) (lf 8855364983772758523934) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704470319301) (lf 90170758905892) (lf 134704470319301) (lf 134704470319301)) (node (lf 1702428837122097210) (lf 9224254827052323602458) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 151738242203672) (lf 1135006073083625524) (lf 151738242203672) (lf 151738242203672)) (node (lf 8389107765) (lf 9150512897748741242926) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 141303753916524) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 115461874925636) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550765582) (lf 9371765723749927010320) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125907840344261) (lf 9298113888429124780108) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105565) (lf 7453223273088327909388) (lf 2105565) (lf 2105565)) (lf 3506497)) (node (node (lf 12416524425) (lf 6862999529118679597084) (lf 12416524425) (lf 12416524425)) (node (lf 112713566560397) (lf 10805673996) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 9002956941965119864846) (lf 16443662547) (lf 16443662547)) (lf 3219847))))) (node (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 19998916652) (lf 7527091322972686172188) (lf 19998916652) (lf 19998916652)) (node (lf 8117504253868195217548) (lf 1157540562351046668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 747682203089190934) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787525) (lf 819744752982736926) (lf 112709673787525) (lf 112709673787525)) (node (lf 134153036562613) (lf 9150566932148176764958) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269854716114) (lf 1157562554194542628) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204713140411) (lf 91270471270436) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 47832447000599) (lf 981884785264377910) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 9298239972726016966702) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 137449758998638) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244301) (lf 137452107808836) (lf 3244301) (lf 3244301))) (node (node (lf 999887088878043278) (lf 8855364976076177129488) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 117111747289221) (lf 9298140910026889052236) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105553) (lf 7453232280287582666764) (lf 2105553) (lf 2105553)) (lf 3227973))) (node (node (node (lf 2617319431) (lf 774708755769425936) (lf 2617319431) (lf 2617319431)) (node (lf 103365704188044) (lf 8043699236229295472668) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436448841) (lf 88520216395790) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618513108) (lf 13556596758) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 43432789811215) (lf 954855490918711336) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107989974287311014) (lf 6862999537914772619308) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1777753) (lf 17248583748) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 882795694166409252) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50029859676187) (lf 1135019267223158860) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309023) (lf 8855392017465150701620) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 7748272096877392019464) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 16375513198) (lf 3375385) (lf 3375385))) (node (node (lf 29140078370853) (lf 7527046284777389129752) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101460473106039078920) (lf 9372081013107238862932) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974959) (lf 945832894810177548) (lf 974959) (lf 974959)) (lf 3359055))) (node (node (node (lf 110510650499205) (lf 819744752580083736) (lf 110510650499205) (lf 110510650499205)) (node (lf 104465350049934) (lf 9297933719155262193694) (lf 104465350049934) (lf 104465350049934)) (node (lf 1728595) (lf 17247879190) (lf 1728595) (lf 1728595)) (node (lf 136905775538391) (lf 1098993765584617494) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 927837191354318991) (lf 981879287706239020) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622761) (lf 9150503889449974857772) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 16778535034) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889919) (lf 1107975676206366756) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 120409073901723) (lf 1144034163059310682) (lf 120409073901723) (lf 120409073901723)) (node (lf 516153) (lf 9298276005921082507318) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 9076545756577952743432) (lf 6376087583) (lf 6376087583)) (node (lf 3522847) (lf 945866979804856394) (lf 3522847) (lf 3522847))) (node (node (lf 30239724216359) (lf 9372080980121890029592) (lf 30239724216359) (lf 30239724216359)) (node (lf 181424653697099) (lf 137449759055994) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846250187) (lf 7453223274187839537166) (lf 16846250187) (lf 16846250187)) (lf 3539297))) (node (node (node (lf 13624270987) (lf 810737553593761820) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 9150422816960100646942) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954113170) (lf 1107974029354909722) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130777) (lf 107762474844186) (lf 16712130777) (lf 16712130777))) (node (node (lf 7674638256168252850316) (lf 1144009973803499566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 7600878309163263246382) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357961290) (lf 1157560357721391178) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 7748542329347709157414) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084556) (lf 8043483056850111528976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1450145) (lf 9371927876426256826426) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 639588120148426764) (lf 761945) (lf 761945)) (lf 3506477)) (node (node (lf 97318121824421) (lf 9371657643955939688476) (lf 97318121824421) (lf 97318121824421)) (node (lf 51132458688581) (lf 1157559253780561928) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826438094895) (lf 135249460641806) (lf 69826438094895) (lf 69826438094895)) (lf 3309941)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 4094009381) (lf 7527109337371195686940) (lf 4094009381) (lf 4094009381)) (node (lf 61028197556239) (lf 141296640311308) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329169461) (lf 909817289648668694) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95118293049477) (lf 963859941058854942) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 9372026940224896368670) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 17248337958) (lf 1761367) (lf 1761367)) (node (lf 9372081034555501134042) (lf 747687705479266340) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10256777044238889312262) (lf 1144014371850010678) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12685058205) (lf 9372080992216517935150) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 1126035157578367094) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 134153975529546) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 9372062961325334003728) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 9298276018015710412876) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1990885) (lf 111060070252556) (lf 1990885) (lf 1990885)) (lf 3424585))) (node (node (node (lf 1122313) (lf 900809545336029200) (lf 1122313) (lf 1122313)) (node (lf 3154436111) (lf 8043735265026314502172) (lf 3154436111) (lf 3154436111)) (node (lf 5436416017) (lf 1157560353694859278) (lf 5436416017) (lf 5436416017)) (node (lf 9298262528114529304756) (lf 16375513110) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9961593097067841052678) (lf 1116985077504344104) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 3825655849) (lf 7527091331768779194412) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 17248698450) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606975708) (lf 7748542328248197529636) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1270064576834273307) (lf 963886879429279828) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341855) (lf 9372080995515052818484) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 747672307484508168) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 137455329034356) (lf 3277083) (lf 3277083))) (node (node (lf 160532187643941) (lf 7822230218754297856024) (lf 160532187643941) (lf 160532187643941)) (node (lf 13490495625) (lf 9298276023513268551766) (lf 13490495625) (lf 13490495625)) (node (lf 16711983305) (lf 1098955282677858316) (lf 16711983305) (lf 16711983305)) (lf 3293523))) (node (node (node (lf 110511187435657) (lf 927831143637172248) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 8855220868584682405918) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 1157515274522755098) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310421719) (lf 7453223280784909303834) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 26939175854093) (lf 810743601377476654) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622825) (lf 9371873825534146887724) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 141300398391364) (lf 1794139) (lf 1794139)) (node (lf 1153061708849987774) (lf 115459861659686) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8043618172539944263818) (lf 1144050655733727352) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564861) (lf 7822338323837052616762) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9127690248) (lf 8523603999) (lf 8523603999)) (node (lf 3309861) (lf 9224480037820018114642) (lf 3309861) (lf 3309861))) (node (node (lf 3154436103) (lf 6641539521041959993372) (lf 3154436103) (lf 3154436103)) (node (lf 129206509478091) (lf 738678858701897736) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722466349) (lf 7231871352502177021966) (lf 62129722466349) (lf 62129722466349)) (lf 3342701))) (node (node (node (lf 24740957921293) (lf 918823944650850332) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 7600977379558972555294) (lf 16174686377) (lf 16174686377)) (node (lf 7852433491) (lf 11007172644) (lf 7852433491) (lf 7852433491)) (node (lf 16711884985) (lf 10335666202) (lf 16711884985) (lf 16711884985))) (node (node (lf 14094123155) (lf 918833290969448500) (lf 14094123155) (lf 14094123155)) (node (lf 1548349) (lf 8855274920576303972398) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 141301337931858) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293443) (lf 9224281855247157641254) (lf 3293443) (lf 3293443))) (node (node (lf 17044242358287) (lf 8043492064049366286352) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 9371864833728054919240) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 84671790792716) (lf 1827037) (lf 1827037)) (lf 3359035)) (node (node (lf 11879653543) (lf 7527046286976412385308) (lf 11879653543) (lf 11879653543)) (node (lf 59928551710733) (lf 1157503178955145228) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279995991998988336) (lf 882783599672721422) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3408249)))) (node (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 8855274910680699322396) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448463) (lf 747686058359308302) (lf 14027448463) (lf 14027448463)) (node (lf 139104664576213) (lf 11140382742) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6346382602072256233604) (lf 1144003926154002462) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544570728470) (lf 8043618178033072422952) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564384979) (lf 91266847391777) (lf 14564384979) (lf 14564384979)) (node (lf 9298289549712696230074) (lf 115459727441956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5972893719) (lf 981886984287633466) (lf 5972893719) (lf 5972893719)) (node (lf 16980091037) (lf 9297978767246163886132) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 630578721870413832) (lf 6241869909) (lf 6241869909)) (node (lf 3457297) (lf 14093762642) (lf 3457297) (lf 3457297))) (node (node (lf 270353) (lf 6862891440528599253016) (lf 270353) (lf 270353)) (node (lf 14362984648) (lf 9150666037728258162766) (lf 14362984648) (lf 14362984648)) (node (lf 1990819) (lf 134149814779916) (lf 1990819) (lf 1990819)) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 1080953530431176720) (lf 40133852274697) (lf 40133852274697)) (node (lf 91277957943850287122137102) (lf 9371927859933582409756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948559) (lf 270358) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511255) (lf 945863679390810134) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 96217938927759) (lf 810742501865848876) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639541) (lf 8043618180232095678508) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 1319022) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 9224281854147646013476) (lf 2089087) (lf 2089087))) (node (node (lf 120407194837147) (lf 1135023665269669972) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 7896125297933001785398) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 1107960283042856968) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 9076707919149887209540) (lf 3391773) (lf 3391773))) (node (node (lf 99517145063557) (lf 7822338305145354944536) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564270217) (lf 9372081016405773746266) (lf 14564270217) (lf 14564270217)) (node (lf 16174882985) (lf 909805195020648462) (lf 16174882985) (lf 16174882985)) (lf 3490139))) (node (node (node (lf 900803498022609028) (lf 1080953530968047640) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7583703085) (lf 8043600158137004769310) (lf 7583703085) (lf 7583703085)) (node (lf 120410819158163) (lf 909815645750247450) (lf 120410819158163) (lf 120410819158163)) (node (lf 1144050661371822262) (lf 9224110711864247484442) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 82209907429036952849055752) (lf 918829992434565166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341787) (lf 9371900847131911159852) (lf 4228341787) (lf 4228341787)) (node (lf 52232909905995) (lf 1157560357318737988) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056889) (lf 135251071254566) (lf 1056889) (lf 1056889))) (node (node (lf 1946378253) (lf 6420151563962208682000) (lf 1946378253) (lf 1946378253)) (node (lf 2105535) (lf 9371864826031473524794) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 137448081276936) (lf 14967070879) (lf 14967070879)) (lf 3162411)) (node (node (lf 100066833784994) (lf 7526983236581629083676) (lf 100066833784994) (lf 100066833784994)) (node (lf 1053962173398221003) (lf 9127862280) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1639378441399271468) (lf 747675610851360782) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3408241))) (node (node (node (lf 1206988891270283277) (lf 1080953531236483100) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 4094074917) (lf 9150503881753393463326) (lf 4094074917) (lf 4094074917)) (node (lf 119311307530437) (lf 1157540563961659428) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979451) (lf 7453367395972985421850) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 5704687645) (lf 981883685752750132) (lf 5704687645) (lf 5704687645)) (node (lf 8389107771) (lf 9298077843139431333934) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 10805428332) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 9224317884044176670758) (lf 3416479) (lf 3416479))) (node (node (lf 52231030431771) (lf 7527055287578597376016) (lf 52231030431771) (lf 52231030431771)) (node (lf 178126521434181) (lf 9150512914241415659596) (lf 178126521434181) (lf 178126521434181)) (node (lf 1826977) (lf 9224065668171392303116) (lf 1826977) (lf 1826977)) (lf 3408193)) (node (node (lf 12416524453) (lf 6862972507520915324956) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082885) (lf 1157515273583230988) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753663295664) (lf 9076707889463073259534) (lf 140753663295664) (lf 140753663295664)) (lf 3506553)))) (node (node (node (node (lf 13221798021) (lf 734170311808974864) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580074636) (lf 8043681221830785957916) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999913480378728590) (lf 909815644944941070) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 136905641074869) (lf 91266847391766) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7527046286980775231620) (lf 819747502097350696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 104465954168998) (lf 7600842279266732589100) (lf 104465954168998) (lf 104465954168998)) (node (lf 135804653068499) (lf 1157559255793827878) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727329366109) (lf 135250937036836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 972878685320454280) (lf 981894680869027912) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341807) (lf 8855355988668131672116) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 6124958618387998687240) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 901228) (lf 3277077) (lf 3277077))) (node (node (lf 1319057) (lf 6420178589958019465240) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 9372081009808703979598) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 882782500161093644) (lf 1876133) (lf 1876133)) (lf 3293515))) (node (node (node (lf 9740205143287027277830) (lf 756694357796782104) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 104465417232550) (lf 8043537107742221467678) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027432081) (lf 111061479538710) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 111058056986646) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113811198828687) (lf 918828892922937388) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639157) (lf 9371783753541599313964) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 17248977012) (lf 16711885015) (lf 16711885015)) (node (lf 69826975227999) (lf 9224317882944665042980) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120407060603019) (lf 1117010366271782998) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819226783) (lf 9371900852629469298742) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 9002749773083725561864) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 9224317900536851087428) (lf 3359007) (lf 3359007))) (node (node (lf 8412490009117514285188) (lf 9371864807339775852568) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495625) (lf 9372081032898448162936) (lf 13490495625) (lf 13490495625)) (node (lf 131956697792680) (lf 6125012664882062114830) (lf 131956697792680) (lf 131956697792680)) (lf 3440993))) (node (node (node (lf 9597722763) (lf 734173611149213724) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 7822257243650597011486) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954121427) (lf 141297579819034) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 113643749955258445950812216) (lf 747682207786909722) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 114908697059465) (lf 981880387217866798) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001394393243) (lf 9372026947921477763116) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694859) (lf 141300801044554) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105593) (lf 882796793678037030) (lf 2105593) (lf 2105593))) (node (node (lf 103914386186381) (lf 5829873768000938803216) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105533) (lf 8043735281518988918842) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 945830695786921992) (lf 17114587343) (lf 17114587343)) (lf 3309867)) (node (node (lf 31338833174565) (lf 8043492070646436053020) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212746) (lf 1157540562082611208) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826572574767) (lf 115458251046926) (lf 69826572574767) (lf 69826572574767)) (lf 3506545))) (node (node (node (lf 112709673787531) (lf 756694358199435294) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025317) (lf 9371873817837565493278) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 141298250924068) (lf 134704738771141) (lf 134704738771141)) (node (lf 1702429936633724986) (lf 84669778198554) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 151738242203676) (lf 837769597188259894) (lf 151738242203676) (lf 151738242203676)) (node (lf 4094009373) (lf 9298086850338686091310) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 137449758998636) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 13154222148) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031887) (lf 7822257235954015617040) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713432342661) (lf 8855401037858544992332) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810593) (lf 738667311950757900) (lf 1810593) (lf 1810593)) (lf 3522881)) (node (node (lf 6789194545579406164104) (lf 7527082315773431414812) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121509793849485) (lf 882794047046451212) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846348531) (lf 9076743918260092289038) (lf 16846348531) (lf 16846348531)) (lf 3244411))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 19998916654) (lf 8043600157037493141532) (lf 19998916654) (lf 19998916654)) (node (lf 990906280989769868) (lf 88520082161676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727597867093) (lf 10334978070) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95118293082253) (lf 837759151492251678) (lf 95118293082253) (lf 95118293082253)) (node (lf 134152768102564) (lf 9298140884738121613342) (lf 134152768102564) (lf 134152768102564)) (node (lf 1098997070630109380) (lf 11140382753) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139105067032763) (lf 7231871364596804927524) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47832447049751) (lf 1080963977066709046) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107357) (lf 9372026949020989390894) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 141304022384750) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 115462277578826) (lf 3293453) (lf 3293453))) (node (node (lf 999903581619609754) (lf 9150666003643397701648) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125907840311429) (lf 9150666036628746534988) (lf 125907840311429) (lf 125907840311429)) (node (lf 1712289) (lf 747674511205515276) (lf 1712289) (lf 1712289)) (lf 3260741))) (node (node (node (lf 1543626759) (lf 783715955024183312) (lf 1543626759) (lf 1543626759)) (node (lf 846773498580074636) (lf 8855355975473992138780) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965261) (lf 141296774529038) (lf 7583965261) (lf 7583965261)) (node (lf 9298276040563618513076) (lf 14093533206) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 43433863553039) (lf 963862690173468712) (lf 43433863553039) (lf 43433863553039)) (node (lf 135252682399910) (lf 7527082324569524437036) (lf 135252682399910) (lf 135252682399910)) (node (lf 5973401685) (lf 13557309514) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245789) (lf 882795694300626980) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 50031738724379) (lf 1144026466477916236) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341879) (lf 9298113875234985246772) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 639585921125171208) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 16509747310) (lf 3408153) (lf 3408153))) (node (node (lf 1315079681447624741) (lf 8043555118842196099096) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14027399365) (lf 9150666042126304673878) (lf 14027399365) (lf 14027399365)) (node (lf 909351) (lf 945832894944395276) (lf 909351) (lf 909351)) (lf 3162451))) (node (node (node (lf 92919001325701) (lf 837759151089598488) (lf 92919001325701) (lf 92919001325701)) (node (lf 1450033) (lf 6862972508620426952734) (lf 1450033) (lf 1450033)) (node (lf 50033618231379) (lf 134151224066070) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672215) (lf 1108000964973576214) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 927837191354310794) (lf 1080958479508570156) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416622745) (lf 9298077842039919706156) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 17249026170) (lf 16711885001) (lf 16711885001)) (node (lf 1153061709118619870) (lf 9224480012531250675748) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 6862900449933387776138) (lf 1117024659922944112) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516145) (lf 9372062982216054931510) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 107761266884616) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 111058057265226) (lf 3178789) (lf 3178789))) (node (node (lf 3154452519) (lf 6198817663272125448220) (lf 3154452519) (lf 3154452519)) (node (lf 181425459003467) (lf 725156514947497992) (lf 181425459003467) (lf 181425459003467)) (node (lf 16779141322) (lf 738668411462385678) (lf 16779141322) (lf 16779141322)) (lf 3178861))) (node (node (node (lf 13624369291) (lf 819744752848519196) (lf 13624369291) (lf 13624369291)) (node (lf 11879686289) (lf 9297996769550045495326) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1157560354500165658) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 111061009776666) (lf 16712130745) (lf 16712130745))) (node (node (lf 7674638256168252850312) (lf 819754099167117364) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126004373065261210) (lf 9371765740242601426990) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357961242) (lf 1157562556744679498) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 909818391442309158) (lf 3227907) (lf 3227907))) (node (node (lf 990895282853224602) (lf 6346391609265000529936) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105521) (lf 9298239979323086733370) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 9395421196) (lf 1056857) (lf 1056857)) (lf 3359023)) (node (node (lf 101716168335525) (lf 6862945485923151052828) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710789) (lf 1125988426656464904) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584177088541343790) (lf 137448483930126) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3342709)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 3020201997) (lf 7822257242551085383708) (lf 3020201997) (lf 3020201997)) (node (lf 12322920488879407095822) (lf 1157560353560641548) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1675407239156768852) (lf 945846087204503574) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 112710479093893) (lf 981874339568369694) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 9298275992726942973982) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 909818394999078950) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372081034555501134010) (lf 9076545771971115532324) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10256777044239291965446) (lf 918836589504331834) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091061) (lf 7527091336166825705524) (lf 16980091061) (lf 16980091061)) (node (lf 9224362949183415074970) (lf 1157562559697469558) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375377) (lf 135253487173706) (lf 3375377) (lf 3375377))) (node (node (lf 270367) (lf 9372080975723843518480) (lf 270367) (lf 270367)) (node (lf 1026937276696404100) (lf 9372062994310682837068) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1876131) (lf 115458116829196) (lf 1876131) (lf 1876131)) (lf 3457353))) (node (node (node (lf 22541666164743) (lf 927831143100301328) (lf 22541666164743) (lf 22541666164743)) (node (lf 7449468967) (lf 8855419025868775440412) (lf 7449468967) (lf 7449468967)) (node (lf 7583965201) (lf 1157562552718147598) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040562678857908) (lf 16509747222) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9961593105863934074886) (lf 1134999476013858856) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3825655833) (lf 9371765739143089799212) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 1319020) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345000124) (lf 909817291930681380) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1270064576834289691) (lf 981901277938794580) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325111) (lf 8043618185729653817398) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 9126985736) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 137455463252086) (lf 3293467) (lf 3293467))) (node (node (lf 160532187676709) (lf 9371765728147973521432) (lf 160532187676709) (lf 160532187676709)) (node (lf 1712329) (lf 9372081014206750490710) (lf 1712329) (lf 1712329)) (node (lf 15369576617) (lf 1125976880844734476) (lf 15369576617) (lf 15369576617)) (lf 3342675))) (node (node (node (lf 110512261177481) (lf 954852741401444376) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703087) (lf 6862999530218191224862) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 10805788698) (lf 120410953392339) (lf 120410953392339)) (node (lf 135805995245751) (lf 7748371185964799000602) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 82208726765350394861289480) (lf 819750800632234030) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622809) (lf 8855392013067104190508) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278219) (lf 107762944950340) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 11140956198) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 1144052854756982908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564857) (lf 8043699252721969889338) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 9127706632) (lf 14967070935) (lf 14967070935)) (node (lf 3326245) (lf 135247849963628) (lf 3326245) (lf 3326245))) (node (node (lf 3691307015) (lf 6715326497336932417564) (lf 3691307015) (lf 3691307015)) (node (lf 113813212455051) (lf 747686057956655112) (lf 113813212455051) (lf 113813212455051)) (node (lf 68726792233005) (lf 7453232281387094294542) (lf 68726792233005) (lf 68726792233005)) (lf 3285391))) (node (node (node (lf 42333143965709) (lf 954852741669879836) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 7822338308443889827870) (lf 16174686353) (lf 16174686353)) (node (lf 64327403610181) (lf 1157532867380150308) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445854497302812229816) (lf 134150754304026) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3557007385) (lf 927840490224205876) (lf 3557007385) (lf 3557007385)) (node (lf 4094124085) (lf 9371783754641110941742) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 1157559258746617938) (lf 121510733439131) (lf 121510733439131)) (node (lf 3318163) (lf 945847188461338662) (lf 3318163) (lf 3318163))) (node (node (lf 34636696870935) (lf 6420241635954756255760) (lf 34636696870935) (lf 34636696870935)) (node (lf 46734412161093) (lf 9372026963314640552008) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 7453178237092054122508) (lf 1827033) (lf 1827033)) (lf 3391803)) (node (node (lf 12416524455) (lf 7600833263271384809500) (lf 12416524455) (lf 12416524455)) (node (lf 59928551661581) (lf 141296639590412) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323012656) (lf 7748542316153569624078) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3424633)))) (node (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307602444) (lf 9150422815860589019164) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 1157516373229092878) (lf 14966972619) (lf 14966972619)) (node (lf 139104933028069) (lf 909818389160312854) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7526974222789667537028) (lf 774711505823563816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123407757334) (lf 9372026945722454507560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 91270270533670) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372076526007534436538) (lf 11006738468) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 84628054252200188107210760) (lf 1135009371618508858) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9298010295745849426076) (lf 9371765743541136310324) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869901) (lf 630578722004631560) (lf 6241869901) (lf 6241869901)) (node (lf 3490065) (lf 134154512400466) (lf 3490065) (lf 3490065))) (node (node (lf 1319071) (lf 7526974227183351070744) (lf 1319071) (lf 1319071)) (node (lf 1687752) (lf 9298239990318203011150) (lf 1687752) (lf 1687752)) (node (lf 133056612303010) (lf 135249326424076) (lf 133056612303010) (lf 133056612303010)) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 1144003925214478352) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524477583) (lf 9372026939125384740892) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448465) (lf 1318934) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 107759522054166) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 113810124972175) (lf 819749701120606252) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825541145) (lf 8855274919476792344620) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 1056878) (lf 8120901657) (lf 8120901657)) (node (lf 69827243729007) (lf 945846089083928612) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102814874558611) (lf 1144030864524427348) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 8855355989767643299894) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 84671522357256) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 9224281871739832057924) (lf 3440925) (lf 3440925))) (node (node (lf 99517413499013) (lf 8855355973274968883224) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646729) (lf 9298276037806919712880) (lf 1646729) (lf 1646729)) (node (lf 16711753897) (lf 945833992576483342) (lf 16711753897) (lf 16711753897)) (lf 3318163))) (node (node (node (lf 900812294115631236) (lf 1116982327987077144) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3288670225) (lf 9371765731446508404766) (lf 3288670225) (lf 3288670225)) (node (lf 133605361377491) (lf 945844442769276954) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117028513516011702) (lf 91269800181786) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 79724190736521) (lf 927837191689322542) (lf 79724190736521) (lf 79724190736521)) (node (lf 8254906427) (lf 8855419034664868462636) (lf 8254906427) (lf 8254906427)) (node (lf 52232909905947) (lf 1157562556342026308) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056881) (lf 137450094542886) (lf 1056881) (lf 1056881))) (node (node (lf 4093878299) (lf 7526956208386795044880) (lf 4093878299) (lf 4093878299)) (node (lf 1548473) (lf 8043708259921224646714) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 882780301137838088) (lf 14967038159) (lf 14967038159)) (lf 3195179)) (node (node (lf 100067236438178) (lf 7600770212876601507868) (lf 100067236438178) (lf 100067236438178)) (node (lf 981897982156300426) (lf 1157532865501102088) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8523751535) (lf 9076545759876487626766) (lf 8523751535) (lf 8523751535)) (lf 3441009))) (node (node (node (lf 1207006484530069517) (lf 1116982328255512604) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 64325524299813) (lf 9298077834343338311710) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510330785989) (lf 90170758889508) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727731871803) (lf 7748515301152875118618) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 151736094523416) (lf 1080962877555081268) (lf 151736094523416) (lf 151736094523416)) (node (lf 4094074925) (lf 8043708253324154880046) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 17247879276) (lf 138003676356819) (lf 138003676356819)) (node (lf 3449251) (lf 91266847965222) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798358) (lf 8855220860888101011472) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 178126521466949) (lf 9298086866831360507980) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810649) (lf 90169349013516) (lf 1810649) (lf 1810649)) (lf 3440961)) (node (node (lf 11342749833) (lf 7527055294175667142684) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082829) (lf 747686058225090572) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577896691) (lf 945833994321805326) (lf 16577896691) (lf 16577896691)) (lf 3539321)))) (node (node (node (node (lf 882795696314450053) (lf 734172510832263184) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103365905588388) (lf 7600977378459460927516) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436465225) (lf 945844441963970574) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461525) (lf 1107976775717404694) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7527046286980976582788) (lf 837761900606865448) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1107989974287311014) (lf 8855220876281263800364) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577650899) (lf 1157560355305472038) (lf 16577650899) (lf 16577650899)) (node (lf 68727329366077) (lf 137449960325156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 972878685320454280) (lf 954875282128011340) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341791) (lf 9298077846437966217268) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 78074452492296) (lf 8389369941) (lf 8389369941)) (node (lf 3326229) (lf 16375513196) (lf 3326229) (lf 3326229))) (node (node (lf 1351843) (lf 6862900447727854010392) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 9298140914424935563348) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 9076680866765797359628) (lf 16443547845) (lf 16443547845)) (lf 3342667))) (node (node (node (lf 9740205152083120300038) (lf 774708756306296856) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 96768768655502) (lf 6862963501421172195358) (lf 96768768655502) (lf 96768768655502)) (node (lf 16174948553) (lf 10805411862) (lf 16174948553) (lf 16174948553)) (node (lf 8523800663) (lf 1098989367538040854) (lf 8523800663) (lf 8523800663))) (node (node (lf 783713206245908618) (lf 927836092177694764) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639145) (lf 7600977387255553949740) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 16510099574) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634616894) (lf 90167336337444) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073885339) (lf 1135024764781297750) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 9371909859828724056118) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 9076536749378697986056) (lf 6376087639) (lf 6376087639)) (node (lf 3408159) (lf 107759522381892) (lf 3408159) (lf 3408159))) (node (node (lf 8412526037914533249156) (lf 9150666008041444212760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270217) (lf 17247862817) (lf 14564270217) (lf 14564270217)) (node (lf 136354744303784) (lf 84671925010446) (lf 136354744303784) (lf 136354744303784)) (lf 3473761))) (node (node (node (lf 10403029131) (lf 756694358065217564) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 7896044219945569435678) (lf 11879702697) (lf 11879702697)) (node (lf 981902380739747986) (lf 88521021702170) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 13872528070710259286072) (lf 747682207921127450) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 114910844559503) (lf 1080959579020197934) (lf 114910844559503) (lf 114910844559503)) (node (lf 138001528610971) (lf 9298276000423524368428) (lf 138001528610971) (lf 138001528610971)) (node (lf 50033349713947) (lf 141300801060938) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105585) (lf 882796793812254758) (lf 2105585) (lf 2105585))) (node (node (lf 121506572230797) (lf 6420169578360718196752) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515697) (lf 8855419042361449857082) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 945830695921139720) (lf 14966972575) (lf 14966972575)) (lf 3326251)) (node (node (lf 22542605918217) (lf 8855148809891132719132) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 88519813726216) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 9530343438) (lf 62129856700463) (lf 62129856700463)) (lf 3539313))) (node (node (node (lf 112711552835723) (lf 774708756708950046) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460773) (lf 8043735266125826129950) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 1157559255659610148) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204713140467) (lf 1098962979259252762) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 17044108140551) (lf 927841589735833654) (lf 17044108140551) (lf 17044108140551)) (node (lf 8389107757) (lf 9371873826633658515502) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 141304022384748) (lf 138003407855819) (lf 138003407855819)) (node (lf 3383707) (lf 13154238532) (lf 3383707) (lf 3383707))) (node (node (lf 122606218076303) (lf 8043618164838932889616) (lf 122606218076303) (lf 122606218076303)) (node (lf 125908377215173) (lf 9150548943038434689100) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777873) (lf 738667312084975628) (lf 1777873) (lf 1777873)) (lf 3547567)) (node (node (lf 3959808045) (lf 8043591149838238384156) (lf 3959808045) (lf 3959808045)) (node (lf 114912724033677) (lf 1157532865769537548) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 78072708431886) (lf 16577880275) (lf 16577880275)) (lf 3309947))))) (node (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 9371765730346996776988) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 141296640294924) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727597867061) (lf 11006148630) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112710479126669) (lf 927831144039825438) (lf 112710479126669) (lf 112710479126669)) (node (lf 134153036538020) (lf 9371927861033094037534) (lf 134153036538020) (lf 134153036538020)) (node (lf 1098999269653364932) (lf 11141390374) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204578791643) (lf 7453232293481722200100) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10256632915856673923078) (lf 1116992774085738550) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16980091067) (lf 9298276001523035996206) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 1157560360539963508) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211535) (lf 13556875338) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104910) (lf 9372026932528314974224) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026937276964864197) (lf 9298239989218691383372) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9445732885817342951584) (lf 747674511339733004) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 810737552788455440) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 9298077833243826683932) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 1157559254183215118) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040563618382004) (lf 884758) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 43433863536647) (lf 981877088682983464) (lf 43433863536647) (lf 43433863536647)) (node (lf 1515577) (lf 7822230229749414133804) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 17248632906) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245757) (lf 9002893903664964468772) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 50031738740763) (lf 1080977171206242382) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 9298239976024551850036) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 639585921259388936) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 16778215534) (lf 3424537) (lf 3424537))) (node (node (lf 1315079681447624741) (lf 7600842268271616311320) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14564270277) (lf 9298239994716249522262) (lf 14564270277) (lf 14564270277)) (node (lf 974887) (lf 9002956940865608237068) (lf 974887) (lf 974887)) (lf 3227987))) (node (node (node (lf 110511187370117) (lf 900809545872900120) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719405) (lf 7600842271570151194654) (lf 3288719405) (lf 3288719405)) (node (lf 185823237144659) (lf 141303619682326) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672183) (lf 135247849963542) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1187857) (lf 1135001675037114412) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 9371864818334892130348) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 1157536168062566468) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099733975230) (lf 107763280150566) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8043492070650799079562) (lf 1144046257687216240) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 499769) (lf 9372080996614564446262) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 111059801817096) (lf 6376054815) (lf 6376054815)) (node (lf 3227941) (lf 115456103776338) (lf 3227941) (lf 3227941))) (node (node (lf 3691323431) (lf 6346391615862070296604) (lf 3691323431) (lf 3691323431)) (node (lf 181425459019851) (lf 1157502079175065608) (lf 181425459019851) (lf 181425459019851)) (node (lf 68727060930637) (lf 738668411596603406) (lf 68727060930637) (lf 68727060930637)) (lf 3244397))) (node (node (node (lf 909811796654784651) (lf 837759151358033948) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16174686381) (lf 9371783745845017919518) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 1157562553523453978) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114393) (lf 115459056353306) (lf 16712114393) (lf 16712114393))) (node (node (lf 7674638256168252833928) (lf 837768497676632116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451571470490) (lf 7600896323561772761134) (lf 137451571470490) (lf 137451571470490)) (node (lf 104576584825608357357895706) (lf 141301337915474) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 909818391576526886) (lf 3252619) (lf 3252619))) (node (node (lf 990895282853224588) (lf 6862900443329807499280) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105505) (lf 9372026955618059157562) (lf 2105505) (lf 2105505)) (node (lf 729121) (lf 76973196099596) (lf 729121) (lf 729121)) (lf 3391797)) (node (node (lf 92919941079177) (lf 8043537106642709839900) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 1157562552315494408) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 7453367389375915655182) (lf 1974385) (lf 1974385)) (lf 3211639)))) (node (node (node (node (lf 89070240874628) (lf 3359103) (lf 89070240874628) (lf 89070240874628)) (node (lf 7315234853) (lf 7896044218846057807900) (lf 7315234853) (lf 7315234853)) (node (lf 14027448523) (lf 1157562552583929868) (lf 14027448523) (lf 14027448523)) (node (lf 1675405039931916340) (lf 90167335747606) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 112711552835717) (lf 1116982328389730334) (lf 112711552835717) (lf 112711552835717)) (node (lf 65425170161703) (lf 9372080983420424912926) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426781003799) (lf 945847192018108454) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034555501002938) (lf 107763145932836) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1253401) (lf 954865386523361338) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 7822239241346715402292) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956382669815962) (lf 6124949611188743929864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408145) (lf 137452510462026) (lf 3408145) (lf 3408145))) (node (node (lf 270365) (lf 5829873772398985314328) (lf 270365) (lf 270365)) (node (lf 1026937276964839556) (lf 9372081008709192351820) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990891) (lf 9396125708) (lf 1990891) (lf 1990891)) (lf 3490121))) (node (node (node (lf 40134925950983) (lf 954852740864573456) (lf 40134925950983) (lf 40134925950983)) (node (lf 7449468943) (lf 9150566931048665137180) (lf 7449468943) (lf 7449468943)) (node (lf 14027448525) (lf 88521021014038) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 16778215446) (lf 2023543) (lf 2023543))) (node (node (lf 9961593105864873598982) (lf 1144006675268616232) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3825639465) (lf 7527109346167288709164) (lf 3825639465) (lf 3825639465)) (node (lf 5973385241) (lf 2105452) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606779068) (lf 909817292064899108) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 87421711769747) (lf 1080980469741125716) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 9371846809433940754486) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 909801896485765128) (lf 16980353237) (lf 16980353237)) (node (lf 3326235) (lf 7748542345840383574084) (lf 3326235) (lf 3326235))) (node (node (lf 99517413531813) (lf 8043618169236979400728) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399305) (lf 9298239996915272777818) (lf 14027399305) (lf 14027399305)) (node (lf 16712081609) (lf 747675606019391502) (lf 16712081609) (lf 16712081609)) (lf 3359063))) (node (node (node (lf 110512261243017) (lf 963859940656201752) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703017) (lf 8043591150937750011934) (lf 3288703017) (lf 3288703017)) (node (lf 133605092925651) (lf 10335821850) (lf 133605092925651) (lf 133605092925651)) (node (lf 140204310192311) (lf 738675008532152346) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 82209907429036952849072140) (lf 837765199141748782) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 9150539918246993887276) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 141300398407748) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056895) (lf 11140972582) (lf 1056895) (lf 1056895))) (node (node (lf 8043618172539877081226) (lf 5829855753602429288464) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564849) (lf 8855355991966666555450) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 134149546344456) (lf 14967070927) (lf 14967070927)) (lf 3424553)) (node (node (lf 100617059377319) (lf 6862900449926877265948) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314784459) (lf 9127075848) (lf 129207314784459) (lf 129207314784459)) (node (lf 1639378441600868396) (lf 7748380186566983991310) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3309935))) (node (node (node (lf 42334217707533) (lf 963859940924637212) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 8043699237328807100446) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 909817295487451172) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 135250265948186) (lf 2056315) (lf 2056315))) (node (node (lf 5704491033) (lf 954862087988478004) (lf 5704491033) (lf 5704491033)) (node (lf 4094124077) (lf 8043699246124900122670) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 1157560358258262098) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326211) (lf 945847188595556390) (lf 3326211) (lf 3326211))) (node (node (lf 34636696870927) (lf 7527046280379342618640) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463857270853) (lf 9372081006510169096264) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827025) (lf 7748326142271943819276) (lf 1827025) (lf 1827025)) (lf 3350935)) (node (node (lf 11342766217) (lf 8043555121041219354652) (lf 11342766217) (lf 11342766217)) (node (lf 100344237589254090412032012) (lf 725164211797442572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577380161132188794928) (lf 909805197302775822) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3449251)))) (node (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 9297996768450533867548) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197967) (lf 10805690382) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028053) (lf 945847186716147734) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7527046280383705464964) (lf 783718705078321192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 9372080988917983051816) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577667287) (lf 91268123050022) (lf 16577667287) (lf 16577667287)) (node (lf 2072701) (lf 11006754852) (lf 2072701) (lf 2072701))) (node (node (lf 101165808427144) (lf 1144016570873266234) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564735) (lf 8043618184630142189620) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 639585915353808904) (lf 8389369947) (lf 8389369947)) (node (lf 3522833) (lf 135254024044626) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 8043483061248158040088) (lf 1319069) (lf 1319069)) (node (lf 1753288) (lf 9372026966613175435342) (lf 1753288) (lf 1753288)) (node (lf 2007269) (lf 137448349712396) (lf 2007269) (lf 2007269)) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 734172511369134104) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105872015) (lf 9372080982320913285148) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 1056790) (lf 14027432137) (lf 14027432137)) (node (lf 8121147479) (lf 1098986069003108374) (lf 8121147479) (lf 8121147479))) (node (node (lf 113811198713999) (lf 837764099630121004) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639529) (lf 9150422824656682041388) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 2105454) (lf 14564384981) (lf 14564384981)) (node (lf 69827243663455) (lf 9002956954059747770404) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 120407060603027) (lf 981902377450422358) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 9298077847537477845046) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 90169080578056) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 945863681135755332) (lf 3473693) (lf 3473693))) (node (node (lf 125906229502117) (lf 9150503878454858579992) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 9372063014101892137072) (lf 14027399365) (lf 14027399365)) (node (lf 136355549839560) (lf 78072707727374) (lf 136355549839560) (lf 136355549839560)) (lf 3375457))) (node (node (node (lf 900812294652502148) (lf 1134996726496591896) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7583703081) (lf 7379535385880762466334) (lf 7583703081) (lf 7583703081)) (node (lf 120410953375891) (lf 1157540563290570778) (lf 120410953375891) (lf 120410953375891)) (node (lf 1144050111280234678) (lf 7453232287984164061210) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 97316511015053) (lf 954858789453594670) (lf 97316511015053) (lf 97316511015053)) (node (lf 8254873627) (lf 9298140892434703007788) (lf 8254873627) (lf 8254873627)) (node (lf 67626341195851) (lf 945866983227408458) (lf 67626341195851) (lf 67626341195851)) (node (lf 2105599) (lf 7453367402570055188518) (lf 2105599) (lf 2105599))) (node (node (lf 6241361947) (lf 7600743184681767469072) (lf 6241361947) (lf 6241361947)) (node (lf 1548465) (lf 8855364999165921312826) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 9076680864566774104072) (lf 17114587351) (lf 17114587351)) (lf 3244331)) (node (node (lf 1384489) (lf 7822131141761518780444) (lf 1384489) (lf 1384489)) (node (lf 1053955576194228362) (lf 909815644542287880) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7584210991) (lf 107761669537806) (lf 7584210991) (lf 7584210991)) (lf 3457393))) (node (node (node (lf 1207006484530167821) (lf 1134996726765027356) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7852171301) (lf 9371864810638310735902) (lf 7852171301) (lf 7852171301)) (node (lf 134705007206611) (lf 141298250907684) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827243499579) (lf 882790196608270362) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 151738242007064) (lf 1116991674574110772) (lf 151738242007064) (lf 151738242007064)) (node (lf 4094074909) (lf 8855364992568851546158) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 141303619682412) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 111063828348996) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798350) (lf 7822230214356251344912) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111747322053) (lf 7896161338824648720460) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 7231862344203410636812) (lf 1810641) (lf 1810641)) (lf 3473729)) (node (node (lf 11879653513) (lf 7600842270470639566876) (lf 11879653513) (lf 11879653513)) (node (lf 121509793849541) (lf 1157516373094875148) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846332147) (lf 945833994456023054) (lf 16846332147) (lf 16846332147)) (lf 3187075)))) (node (node (node (node (lf 1006706695) (lf 734173610343907344) (lf 1006706695) (lf 1006706695)) (node (lf 96768634421388) (lf 7822338307344378200092) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965263) (lf 88520216379406) (lf 7583965263) (lf 7583965263)) (node (lf 139104664461493) (lf 1125991174495322134) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 900812295390167080) (lf 1171471) (lf 1171471)) (node (lf 135252682408119) (lf 9297942734051098345516) (lf 135252682408119) (lf 135252682408119)) (node (lf 16577716439) (lf 1157562554328760358) (lf 16577716439) (lf 16577716439)) (node (lf 114852675792889672658288700) (lf 7453367401470543560740) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 981896879892283468) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 9371864822732938641460) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 7231763262812585050120) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 16509747308) (lf 3211543) (lf 3211543))) (node (node (lf 1368227) (lf 7600770210677578252312) (lf 1368227) (lf 1368227)) (node (lf 1477229061188648968) (lf 9298239993616737894484) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16443547813) (lf 909804097791148044) (lf 16443547813) (lf 16443547813)) (lf 3391821))) (node (node (node (lf 9740205152083657170950) (lf 783715955561054232) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 104465417232526) (lf 7527046288075924013086) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027399313) (lf 17247862806) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 1107996566926999574) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 927828394321764490) (lf 954857689941966892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639129) (lf 8043699245025388494892) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 17248993398) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186097745982) (lf 1107975676206350372) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 102815008776339) (lf 1144031964036055126) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325151) (lf 9150666024534118629430) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 91268592222216) (lf 6376087631) (lf 6376087631)) (node (lf 3440927) (lf 1098986069003436100) (lf 3440927) (lf 3440927))) (node (node (lf 8412526040113556504708) (lf 9372026936926361485336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 141303753916449) (lf 1663051) (lf 1663051)) (node (lf 136355549610152) (lf 6125057700878335901710) (lf 136355549610152) (lf 136355549610152)) (lf 3490145))) (node (node (node (lf 13624254603) (lf 774708756574732316) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 8043618172535514284062) (lf 11879702673) (lf 11879702673)) (node (lf 1089988771796639890) (lf 141297579835418) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13872528070710125068344) (lf 9076545766473557393434) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 114908697043081) (lf 1116988376039227438) (lf 114908697043081) (lf 114908697043081)) (node (lf 104466222637210) (lf 9372062976718496792620) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626072694811) (lf 1157559258209747018) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162371) (lf 9002893904764476096550) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730843) (lf 6862891436130552741904) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515681) (lf 9150566947541339553850) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 6051171644292049518604) (lf 17114587295) (lf 17114587295)) (lf 3391789)) (node (node (lf 10920724719606218145800) (lf 9150296715071022415900) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535388921925) (lf 141296371859464) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735119) (lf 9530359822) (lf 8523735119) (lf 8523735119)) (lf 3178869))) (node (node (node (lf 86321394720901) (lf 783715955963707422) (lf 86321394720901) (lf 86321394720901)) (node (lf 103366442524836) (lf 8043744273325080887326) (lf 103366442524836) (lf 103366442524836)) (node (lf 9003002018649834406084) (lf 1157560355171254308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204713140459) (lf 1125984577426128922) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 30238650343447) (lf 954863187500105782) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107741) (lf 9298140893534214635566) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 141303619682414) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 134153572876356) (lf 3211529) (lf 3211529))) (node (node (lf 122608365592731) (lf 7600977371862391160848) (lf 122608365592731) (lf 122608365592731)) (node (lf 117111478853765) (lf 9298122895628379537484) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105561) (lf 91268860657676) (lf 2105561) (lf 2105561)) (lf 3178821)) (node (node (lf 163831125229612) (lf 8855247889082935050268) (lf 163831125229612) (lf 163831125229612)) (node (lf 121509793800333) (lf 909815644810723340) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315731) (lf 1107963581578461198) (lf 16846315731) (lf 16846315731)) (lf 3342715))))))
set_option maxRecDepth 524288 in
private def p30816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d145488b2f096210a436682b90cbe1fb437a8a5503221c44503808512f209640694a5580d21b5c36e8b410db62d145488b2f09621b645a386cd206a29542e3897901122ce259dc6d70db62d1454886d9168e2cec3028cbb208b1b7436d90418b2e16da59ec6db0db20d841ad859d0c5a0e3c00d827e95232cf4015857f0dae1b745a086d9168e2a4459c85c72081410e2cb848895232a4459e802b0dae15fc820c36706c204744d6903d822230fa81bc05f001d2a4659e802b0dae1b745a086d9168e160c2bf85790b922a44556902f12f240dc20380690122281c81e8b3b2082412452a5041967a00ac36b86db168a15fc1b38361096a414252ac6d90dae2d1c17f85230dba2d04216825903261b6c5a286cd06ce295281ec6d90dae2d1c17f85230dba2d04216825903261b6c5a286cd06ce18142568a558cbe1fac3f686f30dea1ccc38887bb02b2033c2b4811f02e2027c8038a54a06f1b5c36e8b410db22d1c2e48aad167a00ac2bf857906ce0d841ad8377167604744d680ef206d3e86032800e967b1b5c36d8b450dba2d0436c8b471216160c2bf8579209a17242e38aad16722a4482390430802101c02f8069011202444bc8a070326096429182ff207a1c3c379873302b2410424084a7096a2cf44d684511f424112548c6d70db62d142bf836706c20ae45489051823a26b2823c6d70db62d1459d84ad0db22d1c30286dd168241342e38b390b922ab4366836506b6197c3f686f50e22411c8178be312f2165c12c862d207a413e8118224a08f1b5c36d8b45167612b436c8b470c0a1b3432f87ed0dea1c4436e8b41209a171c59c85c9155a160c2bc9047207a0eec203503d80d202244bc8193207941361da8bde95230adc15c8a91009e26b2825c65f2093180c244504784ae0964548804d12f141162bf836706c20472821c6d70dba2d0436c8b4706ee2ce42e383bb17bd410608f86d70db62d1436e8b410db22d1c36685830afe15e41b3835b091205943018a070cbe40d40a987ed0b92171c37a8aad16721c44203808912f240fe12c903d885a034a81dc259085a17ba81cc2f90d4540de503809102cd40d617f85230cbe1a8c819c7eb20632014401502f8b060d9c1b2808901cd40b68148374a0571b6c36e85b8a0531e243a681aca04f1d2c3c3c7b50f0d40962fc8594a04706bc2dc50218c0e32ea80fcfb50fd54076603820d18ed406e2bc836706b6059a80cc061029d405e170814ea02b112c3d4c0010f521f343745013840a40467ac87a6a01f03a4030800ea01b09dc0d6500b8dae156c2c3500984c606bc0fd500786a615c40c35005832e0592801c139026a003a800c59b03753ffe02e80969fef15a47fb87ba9ffb15a435e880f0f6d3fee0cb813702c93fbe0cb852b1fdd3fe61a487751fef1bd43f6865c9fbb0cd47ee4f5186ba0d347a84ff58b3606f24cdc0a50146266a7f9c25b04413fc602e800e9fdf153c2c3414b897e120a0a4c14b001205227f3c54f1fd63f9a5fecbfb17fa0da27f6c5fb053d3fae2928527071d267e4cf80a1134d3fa63b983489fcf10c41d385869fcb06740cf81fa9fc717d43294fe18bf619427efc6fb0f853f760e7829a8f7f1bd43f646f98df21efc2b447638a42173410a83f10ec61e863e087a0901f2044407471f8ff21c7a75dc1fb03ab067c0ea4eb39d7613747594fdb8f4e1ca63f487289fb316641c64fd784c60c240d78bf197e62fc41b44c819902320c1b44fd583323efc2bf83689fa717ec2ca4fd1835e0c241404fcf8612098c1b441178332045a0c0c19503013f3639c83490df21de27e5c22f1d9d3f2619682de9f8f0f2c2ca47598e561f343ac4fc59d62168c7574fc387ba0f0a7e0c3c31ee73dcc101411b8332131c08d4fbf8332046a7dec3c51f771e5c3d34fb98fd21c223b5c8110ed53ede36e843904ce17ca360c6cf0d813ed640287329f671b542f6877786921f5c3ec87769f631b4436a85ce9f5f20143e947fb8f4e1fa43fd4fad8ad21ec440887b69f57167c2ca47af90221eba7d4c7d10f4720443d147c58fee1f12390c7cd0e413e9e36c8a9f15e53e962b8836706a605040c24fa386ca0d4c11d4fa18b0615e400780151f3f00442034f9d86ca0d6c00d801904493de67bc83c69f371bb410246e58dca00027ccc22b04093e5e02d8b128ebb05a409646f18de21d72376c75b0dd7000437686ea9f2b0f1c7c9cf7304091c1e3fc87069f23005400747978fd21e5a3abc59719fd1b9e3ab81a90dce1d1a3a6c6f10e993e3e00c83f9071d3e363a287529f173dbc3d24f6180023d840d647198fee1c627c4c15302551eae3da87aa9f0f1f343d44f85875216da7c1cd0708ce334a7c0c5a5196d2c4e00c800e9623054c07d4b0d8dba1b645868b110b8e2c4a7bfc57f0af2006c24447458fee1d127bec6db0db20d841ad827f0c491c063fb87009ef70f147bcc0010f2e3dde3f486e49ecf016c0604a9f8dba1b647b38a9e9eeb3dc41b84f738eb61e6e3da879a9ee31e4c7b7c7f70efd3db636d86d7093a19427b5c05b01aa03027b4c37708013d9e36e86d90b9617345814a9f953e171c54e4f6583563d8e0008f618e8a1fdc36f4f5f80b6003a7aec35b06a60b7a7adc75b04093d663f487569eaf172c2e68bae9eab08b46214f53845a08127a8c19f04713d3e21482570bd9) (ReplayFast.packedGroup 6 0x2ce413f4fe38db61b5c7f150398db61b6423c85f90c4540be1a481150eea1c9e3f78726a03f1b5c36e9035137e0d841ad80170032407c2cb902784fe1d7a80fc6d70dba15fc2bc836106b64102227c36106a6113c14f8ac70dae1b7481a89bf128e15c41b3836106b60d4c0c4901f001e3e5c00b827f0c4e3db62fe8f6c8c4f1b6c36c857f0af22c7c2408626a03f1b5c36e83530ae20d9c0c2811f0c5e1b6c5db9035137e0ae425a819100d21b645dc86cd160a03a451a8b1f0a460bfc3018159203e196a227c6d70dba40d44df86db089e194c2fa85fd163f1b5c36e857f0af20d841ad8283090640f2227c5c1158e1b5c36e9035137e251c2bc836706c20d6c58f800f002e09fc594844f204d3fd63ba8348889f1b7436b86db176e2b1c4a38b1f001e32fc31d8ba906b60d8400b827f1652006481a89bf0db22ee42bf857901da03c451a8ba10116023409881330902113c0d88b6717621a3c49286751e412c7e36b86db0dba2edc2bf857106ce0d4c58f863b175212840748184958f0d9c02d8ac6963f1b5c36e9035137e15fc2b88b1f01d23124250904c963f15c41b3835303092c162bc836706b604bc0b24979a08e1b5c36e9035137e251c1b0835b160a40bc81c800f163e414414186dd0db61b6436b857f0ae20d841a9859f1fea0a6c31185c102062ea422889790941414636e86db0db21b5c59490510b3e3fd431250518db21b5c36e8bb90db640845db4b1f8dae1b7436c8bb90db62edc3b98b290c0e32ec81a8b050dae1b744df87730db61b6458f8ff58dba1b5c2bf857106c20d4c2fa85f9054612847fa504d82062ea2824c36106b60a22823c6d70dba40d44df86db0afe15e41b2836106b6005c008801903f616e42cb904189120a2481ecba101e22ca281cc05b1f023052817cb050dae1b7481a89bf0ae20d9c1b08353013e062454580ff05361702813c1651eab03b451a4c318b3216da582cc310dba1b5c7d18f551609400639387ef0e213fd65d481030b813ebe2cd85b6971f0b945b3476990221da25c6c6030c0e0a0c5944b898afe0d9c1b0801102392dae12685ee96a7018c0074b458c0e40e2389c2b30cbd1bde37b87129683204439d47e78ff21f9a58fc5970c492b1e02e900693770d841a9829a924b1b7436c86d7124a26ec5dc41a5834a409c1b94a77833a167c0de4a5599a60f946714a298db61b6436b8bbb0c762eb24ddc5cb15c1249636e86d71249260636e86db0b7d24962e385cd15b506c60d886d70dba2e2436c8b8f195e17245488ac68ee70d841ad827e8ecf0eec1c5470f86ea18e681381aa84f31bec38b41b786ca06c436b86d9171e1b745c4835b044a2b1c2e4901c83631b5c4928639002e06c4800827903621b6c36e81b684f31b5c0d88639002e24947fa41b18c7201a40d086d70db61b645c786dd17121b3413c8b6b08521c3c56381b10b6d1d7e36d86d90afe15e431286270bf21202387c2530b920bf410a85ef1f5e1d7a13cc63900d2068436b86d9171e1b745c48767005601344c0819304b210b4069870f0de61d7c13c8b1f035e2b1c2e482fd042909e636b8767009e26ec02689810db62e3436c8b8f0c0e09e23b3c6d70db62e3436c8b8f06c20d6c3b386030c0e0a0c58f47678c72005c36b85830afe0d9c1b283610ece2604072805b0ee628a404d81af163e03b452a477386ce18e436b86d9171e1b745c4857f06c2021456385c917be047481e89ba8ecf18e400b857906ce0d6c0638767035e027404b805d02c91d9e36b857f06ce0d8458f8a5504f31b6c36b8b8d05661b645c782f90c72005c0d0857906ce0d6c0768a2902ca01743b986f30ece09e23b9c6db0dae2e3415986d9171e0be436e8b8904b2064c49286cd0ee60d24801800f16a604bc18e8a769677160c1b38365009a039a31cc6d70b361b6c36e857906ce0d6c0b38a290c7216e252ac11d137518e636b8639163e1b645c786dd1712160c1b38365035e06cc0fa8ac701ce29544c04b398b361b7436d81e90b7118e636d86d7171a1b64137859b0dba0d841a98b390c4a17d42dc81e9053a170431c8cbe96731b5c36c8b8f0db62e34303859b0dba1b6c2dc81e91936169467f41b7836e16e2597c371204e06a23ebc6f70fad2ab61b2835b155a06d458ac01104492ab61b2835b001e2a440d7805500f20882548c36506b6087252ac151040e1724035809d180d26b636e86db0b72013c2db49798db61b5c329478d81d2003a316c7f10fb21e32313c62d0b16189a37ac011001d170636e86db0db21b5c366857f0af22d1c5a08b4515222cbc21484b1167629542e08aad04a617242f787d50dea1e2c4bc8b39074525e658a80690dae40d44d68a91165e160c1b38365005600cc0738978962b1b5c36e8b4115222cbc21486db168a1b645a385c1155a172436682530bde1f4c379875f14aa33dc3038b1505fa0d841ad8215140f068414445c18dae295436d8b4515221b645a3836106b6281c3038b1505121b7436d81b7035e170259cc36b09111d4637d8750940f1b5c36d8b45206a26b415c8a550dba2d045488b2f096210a436c8b470d9a160c2bc8cf70cbe171c3f88b390dee1e3481783a3140e0dac203502f8dae40d44d68a91165e00ac019902f12f140d62bf836706c2046252ac6dd0db62a448204a0780d21b5c36e8b410db6)) (q (ReplayFast.packedGroup 6 0x2eec0db86cd03220ae425a865f0fda1fbc3888045207e2632022c6db0e6641142cb86dd009a16e2020c7330056165c30186d90dae1b6c5dd894d036e1b7436683670af20d6c002801500221d7c0b38a37031e011c5b785bf085212c402280411386263415c82590cbe1fb43f7871101a601ac5568ae0808f1b6436b835b0af20d9c0088167146e063c009802b0c061b6c5dd81b70d9a0d9402380431386263415c84b504b210b432f87ed0fde1c444c3c0d300d60894570497986f60dfc59e4733a08a1b6436b86db1776180c1b383610afe04744e182b90d9a12d432f87ed0fde1f542cb83a920561ccc1c88b9b036e107c2cb875f0db21b5c366836106b609fc0f481af15c2094c2f685dd1f462c2a399c6d70db20d9c1b0857f023a270c36d87330bea1942399c6d90dae0d841a9829f0e651e3602e878c924b17e47be47338e662d1a401c5f50eff165c2ca4427884e06c23bbc0150ecd1dce2ce90388e671b6436b8a290e662eb23b1c80b0e731f0439c4743836a006c3af473382063122392c59d0b2917062e08a331432049c4f145c18b82299c0918b628df70ddc20346f398a20b5c66246e1824e319a326c6fb0e85189e3bb85ee8b8304940908a86889f0b5c10141b78dba1b5c2bc836706b6113c0db81671469139e1d58052884f249460341b7884e113c2c1857909ce10140db44e7831e1b6436b86dd1772148c17f84e7174217043138159089e2fda313c6d70dba40d44df80ed16520d841ad89790e661bcc3f586d70dba40d44df86db176e12d415c86268b83109c36e86d70afe15e42b8836706c20d4c08f8185151604840918b671762142c3448ada89cf1b5c36e8bf0884f1b5c36e857f06ce0d842138ba101de2a52213c6e10e4a1b7436b84e7176213fc03284270afe15e42e084810dba1b5c4a38f908b8313fc36e86d7128e15fc2bc836706c20d4c0028fa5023212042418a8b137e167407f81010b822ea414f864d0b2a0eac1e7838a8dc31c9436e86d709ce2ec427f8065084e113c4a385830afe15e41b3836506c20d6c1a980e71faa261c4df876317421b847d28b1f09022a2c2ce80ff020217045d4829f0c9a16541e883cf04422e5c05f81b1124a028c61046e18dba1b5c3b18ba10dae1b743928065128e003c23286d70dba0d941a9835b06c23f544df858306ce113c07389870e4a139c5d884ff0ee62db40198bc717b601b422481b70f4a200c3708bd50efe0dd23b9c57f0af20dfc24044e78dba1b5c27385710a7e2e5c1a983670a862a2c20b818889cf1b6436b86dd17721dcc5b3867509cd1dce3b986fd86b60d4c17044e78e4a047c1df86d90dae1b745dc82ff0a461b6c5db86cd06c20d6c27387b10dfa20045c6869e8ee7132c21386d90dae1b742bf857106ce0d841a985c30d1617ec2ff829f094217045d4810315291c9621386dd0db21b5c2b8836706c20d4c0c28a8b0e4a2ec40919035137e03fc2e0877318ce170c7f6868a8ee71b6436b86dd17720d6c1a9866f0cea2e3a392c6d70dba15fc1b38361152a1b5c36e83530ae2109c1b3818515161b642bf8579020203fc5d485c10e4a03bc5d0844d0a1212842e1864d0d191c9636b86dd0e4a1dcc0778ba097e340d407789be95b71dcc54ac119137d1dce36b86dd06a615c42138367030a2a2c4a386d917721b6c5db86cd0afe15e425a82b9020203fc5d485c1089a1284284862f0c9a19bc2ca8a950c06181c23f8b290b421dca54ac2ff0a461a7c819865a90071b7436b801507061d8c5d0472586b60d4c2e182e4884f1c9422786dd0dae0d941b0835b06a6089456d84271006083c5f84803884e1b5c36e844f06b60d94392822504222b6a213c6d70dba1c9421386f310061b645dc82ff0a461b6c5db86cd168a1a8c5948603209125e630182828e4b25e439280130dae1b7422789470b0615e41b2835b152a101c1bb85a1174203bc4df804f044206ea54ac1b11eaa06c4227836506b62a546034f55889e1b7436b8bf786ca0d6c038822115b52a561108924930316841c649798e4a07d44c047258dba1b5c3b18ba10e4a1b5c36e836706c215fc08e89bf01da2ca42c18365089e039c4c38b6d130225e40d7806b15b51d8e36e86d70afe0d9c1b080ef0ec525e636b86dd0b060d941b3844f01ce261c2bf8361178e00cc3b1c11d137d1c9659c86d70dba160c1b28367089e039c4c3872506ee06c40368f8117ed1c9636b86dd0b060d941b3844f01ce261c2bc8bed00da101c0db44278db21b5c36e8bb905fe063c22786db176e1b342c1857f0af20d9c1b287250fd625e45949035137e12d415c8115005603bc0738ba1130e00c40198a9516da3d540d081af15b601ac825825106d60ddc0d884270ec53d56366836106b60a24301865e92f31b5c36e80ed206a26fa313c6cd0cbd113e36b86dd206a26fc4bc8b291eaa189c80f86d70dba113c5459035137e06444a3857906ce0d6c0b2811f00ba400c820800f16ce200409b831d0dfa2ec439d854302e9410636c86d70dba2ee436d8bb712f22ca430382f9203e251c366805d2006003c5b381371762145c33a869e8c4f1b6436b86dd0db625e4594901f089e2a2c81a89bf128e0d841a9810101fe2ea42e0829f0c9a03b451a904100ba003c0748b1f0c4e167431250418af20d9c1ad816492f325e481ec36106b6) (ReplayFast.packedGroup 6 0x5660c781588d7b1b3c35e46bf8d9e1afa066c1930199196e369865a81a7064c06940cf8326033a2f7c6d50bdd04560c881148d3f1b4434f46a38da21a8a350c6d10d411dbe3e0878e8ddf1dbc377472f8ede1cba38ec76f0e391cb63da872c8e0b1ed438247618fb21d823c5c7ef0f151e7e402879e8edb20143b647b190221ec23e1c7cd0fc11cae3e6872a8e371f3438d47bd8fd21f1a381c7e90e051bfe3fc86fe8f771fdc3ef45698f8615a23dcc7bd0ad11ede3dd85688ef31ee42b446df8f6e15a21a4c7790691000636f80008ddf1bbc00046e38dc60002271c6d10a8219c428b84e282eb06340ba4177831a05da068c19301a105e60c68178963f170c58f473b8ab21cea4c3c6d9130d26fe0cd89be8e67066c399471780321c5a08ec1990239260600d8980808b064c0224b678daa40ea5acc2c320112d561618fd081cf066c07340e183360382072c19b01c9038e0cd80e282c7065c0b14189832a06220c2c195030917ce36e85f2968f1b547a74119833204620e8c19f03a11ac636c86b083a7067c0e946cb8dae1b2a336c6db0cd906ee0ce81ba837b06740de41b9833a06e20dfc19d037d060e0ca8182830f06540c346c98dae1b22363c6d70d8d1b1636b86c48d5f1b6435746ad8db21ab2355c6d90d5526360cd898c82cb06640b2477583be0d243ba874f8fde1d3a3bdc3490ad23f7c3bd477188ca111a3b5c34905b21dac3b84b3d8ee20d223bec3490efa1dea121c05b01aa025a11ec23d069e090a3b2c8110ec92cee0e785b88dd31ba400047ed8db21b5c3f64b2b836e1b7436c8b570ce62e52594c0c901592c7e36c86d70a0617ec345470b8f6a1c2a585c3670b060d94072801101c52c1627f83da95fb1b6436b84fd0d152be6281868a95eb1b7436c8af70b922bea3d9c6dd0db206dc5d7867316b9138e27186bd0f661f0440b4ae18b8e06c256dcb8920352ab65cc8af90bb62e4a54ec4810c452a5e54b8c8a8ff719ec3fd844a953728d436e86d716ae176c5ac4a97997e0a4461c4a9595d619cc5814a8f8ce619c47ca4a4b8cee19d402049758bb225d40518a4a94672a742ec8a9a94331b5c5658583077e15e420286dd157a2b2454d85db14f51b861b2809f06a608fc1df85790ae20d6c172850b0dc228645738b55045e28ca50cc3bf0af215c42858367013e401c2058a3314be02a457446e1877e15e42b8850b06ce027c80386d90dae28a4117840b14322bf457d8af50ce61b82545c67115712a1e605821119e929ee60583eb19e929e6559867315ad28de60783eb19f928d62f185dd036d28ce62f84e11a0928a662f82d71a0925ce4b9897f015225a250cc6dd0dae29ec53c85db148d278e5c18b810b922afa4c1c5d9157a17245ba407b958e1b7436c8af714f22e54050898300f601e45b885cd1591270e0b580250e1302bc0008f770e11184e309861d0b2926fe13280e2935b053c231855903112636220826d01c9261e18986ae8ecf10dc29385868bdb1b542f6473b83320622399c43f01c517ae12685ea8e2b1b6416386190cd9059e0cb81668e1b0bfc3504427802a16643b34165857e04720a5c4b90aaa10c42c3413780be0f5208ec4bd023101064c384270296016c04f86d90dae25340db83670af20d6c020802b01aa003c4c687330326096421680d1146e1c340b29003160a04dc408811f16d22a3c5d9873b063a150c0bb404180820d841ad86d70db215fc1d1857909122e8c36d8bbb023a182438a411d8dae1b641b383610afe04744e1804117c6044462344278746004400b8426930f1b6436b901b0e6628da3f6c5fb0d191cce1d180410db21b5c2bf857906c20d6c2448ba301e61c561418b2a8e2708a47d9414b82960e8e36e86db075230c20a5c0410746309c0a587328747052c1d183b50752109e02086d90dae0d9c2bf857906c20d6c144811d09122cac4e180f117450e8e1d181b70db21b5c5b784290db62eec25883a10f1e1f043f9814b00821b74366836106b616dc2cc82890e661c4c59543a38db21b5c5b783670b060d9401580e5131a03241d142b7856e07820a5c6d90dae1b6c36e83670b060d940a5898d01ca0ed47d7414b82960ed40a58013018e07d402a414b884e005c36c86d700d20e8c5b7836706c215fc08e89c3008215e40a58a3701de2e8c1d4848887471b5c36c836706c215fc08e89c300821b6c5dd81b700660e8c38a8be2884f1b5c36c836706c215fc08e89c3034201042bc835b02ce28dc07780ed17462cac24485a1084e01ac57081af2055109e1b586d90dae1b6c5dd81b706c20d4c5e383a300622dbc54b83771fae109a38bc3f900be02521d1c4b5085a09640c9803301a60e8c38b877d0f21052e02086d90dae25341b3857f0af20d841ad811d02ca270c02e800f01d2052c1418ba301e22caa38ac0410db21b5c2bf857906d611c438a473380821b6436b86db177615fc2bc836106b60a242448b2b0c122e8a38ac489174501363ed80478f821c52022c259085a033a020c5970c061b6436b86db17761b7436683670af20d6c3998041208a01140b38a37008e270c15c84b50cbe1fb43f78711009a2cec2dc404d831e00ac0db86d90dae0d941ad898d00a2096421681f5130d011e39985971359011639985970db21b5c02289ad1385011603487330056180c36c86d70db6))) (q (q (ReplayFast.packedGroup 6 0x29c66680130f3208043ad879b1eaa40ac823c3e520b540ae76e8d5503a60a2c8354ccd8f3233340f49046999b1e642cd902b037606f410382010eb61e1c5d98c478612333476e907703a6096c15d8c46a1271bb4100509188ce18427eec3eb07ca36226c0c3eb07ca36021b7c36f0f061e5c1e184091fba0e62847d05b040142360008f6f1711422e2618118a113099c2f950878f7e197a7d6cfad09c9421634e85170ef53f462cd801b0d223f541d48413083226041c58fd10a5a1012804c43307293f0e01186ee8f33006c7ea8fc30752122c3cc9009130141e63cb83c49f230a440854a779f222eca13dc1f304f629da828c227014e41dc2d38eef20f2169c8288edd07ca0f0c20483992107122c4025081802e3d7a828c7931ede2ecc828436f86de0e6c1cb8fdd89163f7283fc21100e941f62cd81f5076a16ea83dc4470736122c1cb5079814e006c2d085a707461a447ea8fc30752122c2aa879913020e2c7c38465096e14b42178447191e161a83bc1e903a141d6217841aa07f40fc3ce40a78b46029a803c3bb200d029e0538e96a0e716ec838c2610fcd41be01286eea0db00843724b8987ca0dd25b4c0210c831b943b887971711027604e80030131069e2ff846108be124c27a40a78c82029c31785ff034e2da2835c10b1c6940d619a823e96d3083c373828b1dfa38a45b48409072a0e641da848b021635320d3c20f0b323f541d4848b09260e5420481a707ba0fac81a838b00321b9c6b3828b021541a634a868b060e1ac2833c1cf0b7d4196160866c9d173a2c04a5063875a0e52320c6411e253f0e2cc83a91f860e52830c74720bf3d64101505da01a00847b142a587560e5a150c2a5069a0a82829c09504b63a2e187821c814f169c0534c978bfe0eb41d884f518f2118424c84770b0d324e1d4838a814f029c74544299f220dd2053d0530b4e0f9405390590e95029e1f2905b041e06a4100824904060c6c0d682ed055e0f946498c97167a10a43b2879304660f0c0538000a0b71d6c82cc7870f360dc45c4cb89078513d627584f50b0d414e829820f0c82415c2ff849320a218bc2cc83a9072a10240d385a71b0d069e2cc83c30f261d143e285d30ba21a5c2f385bb0b6e075c16581a70cda09bc23c862aa0af169c7774fc388123f0c1c550558d261ac41a586caa0a73f54828c5a71db9413623c904b88be3826002838e98f317fc23146419c1231e44028640a0733dbc1b84fdd888e1e9c3d287971ede0f0c5c4836e9f573ef422547719f220dc2320c5a30c821dc47524fa580421ba2704cc790c821dc4245839908120f0c3c98f6f072e0e6c2478bb91c1131e62d187710c820f9475246418b4619025d0c4390be51f9e21985f28f2b0f1c7dd84488c83190431787710422110c1d483a31faa0e542aa8c791afa3f442be84a08c833f747d2877107520e542048ba107863f043ca87930f321e7416787e70f8a3e1c3788201044e075414585990ba2174c2f386970b6e196432086b31f561a3a5d0c3a90b3240e23b8c5a30ee12c160f581d08ee33e943b8820f20962c141e18409072a0e6c5d08efca0971dc41f28efca093051c0cb815d0b0d2d1623584468eff17dc3bf470b8e161d6a3b8cfa50ee2083c1d4839508122d123b8cfa51fba1dc25cdc7a9088d1dc61ee8599041e0ea41c38b9b0ee13e962d38fa50b46411e76e904587ca4106820880488530c6c3a28f6f0f8a06b40d483710ba20bb4157824908523eca820c48b1eeb0e641cb840907363dd41e14fa58b4e3e9281fc6f1040140ee1d283948d230ea41ca468f8d22163c347503987ba0fac1c580191af940d62cc83dd07d6109c1c580191a29407e0ee81a8a03708bc100500988ca3e1c2235007802a3f627f6c405070d3e967d285a31d153f7e1e185dd0ba13e967ee820f0b4616641d4839508123e943a587c91b0e17442f38bb10b75361e1ee83eb071600646c34fdd89163f527ebc7bf10253f561d483969fa3166400c8fd9071612dc29685869f9f16ec2db82cb1f5f12ec3364fab8996112a7d2c79b0f560f0c1ee8771070d3e8e2cc85949f233dbc0004f7d845608027bbc0d500a93d56245848f073210241e183e51c693d3e0eb81d29917007c3774c518eb60802623c33506d1042e088802102161c843744c31803e1baa5fbc6ef0f3a0f0a5f8c2bd053d0b7616d82dc97c710ec07242dd85ba0da25edc2cf04051fae3f590310d3d2eee1ff838e97730f941b84bb7819201d25d9c3e508d20dd25d8c1d703512ebe14581d4975b0f1c5d4c48b08120e625d1c4dd072a0e5c204848b078e3eec3f74ba186e21e0c3c48f590e9a26b25cdc7a70f4a3d643a289ac972f00843754b8f872a0e6c1b846e783aa074c11381d70dcd2e36113820097130e6c5c1c40907291b9e373820096df17dc3528692900b11a44024b6d8dd62dae3a5875b13592da610783e5168b2c141e14b138f061ef42e94b058f261e743a286f1135b06a44cfc2011337075c11381d092eb017458947258bee1c92408c467088d20162238f8b06e91fe60ce85f71f551fde1f583c28fdf137422547e98f360f1a3f0c0e913591f7e2f189748fb30af47ee47cd9336267a3e3c065160917ae36a85ea8e87167c3a1470d8da21c323e0c6d316891ed636a8b6a8f1f0b0c7e7465f8da6197a32ec6d30cb9) (ReplayFast.packedGroup 6 0x175456646798dae1b642c585890d162bfa26bc3670b16162436c86d70af215c41ad835309ae142416f868c89af19e426b90bc8cf319e466246f380c6031233cc5890fd9135e2c585890db21b5c57c43678b121b5c2b8835b06a62bf426b83670de630fc67e8a29030a0b9462d82d71eda105c67c86790d6a05ac53346f38b12162c2bf85790de613fc07487e108c20e0482146f39536162457e835306b60b94379836709ae1b5c1b28f6d082e08fc33c822f0baa2bb2396c74503591bce396816909ae162457e835b06a61ff4172875707921bcc5214a9b8b122bf43794a438dba1b641b2835b16ca2d3c2e68a9b15691d5e2c48afd06a60d6c0b487fd05ca06dc36e86d90af21bcc8028b6516ba284c338812318cd1cb6396858915fa1b641b2835b0eae28a463385970b36318410e8c4b0d32083c5214a298eae1ff62c48afd06b60d4c03284ff01d2405a3abc58d0b1616242bf85790ae20d4c0c4818509fe03a43f0900f08c20e14821472d8b122bf41a9835b023e0b942b8818506ce135c1b28f6d082e08fc33c822f148a0b5c85e4679984230b461586b500821a642cb8c2686cf135c1b3841718490d9e5148ab1099616241b387e115fa33d46218d0518be05ac096872d0ffa19e434c8756945316241b387e115fa28a2558c58906ce1f8457e835b06a60f6403182e50ae20d4c0c28c4318be30940b58ab08fc3019427f83d886cf135c55b84170b0615e42c584d7079203a42308381080e0f342c683670ae20d4c0c487e1028e0234801470b8e1602ba55cc20f165d294652e8a510206267255bc57106a6061426b83c90b122bf41ad84171886317c612816b05c62ac668286d90dae28a452f8a650ce2299a551c36506b62a6e2cd821c89af162457e835b06a61f1c17185890f8e2bf426b85890f8e2bf43798a9a8107020c0734a9b8ae20d4c2c487c7030a16342c1857906ca2a8c54d823f00c602fc1ed83d7080e020c558800e9547110c5f6859b15452ac622b8398954733d463d820f0db61b5c1b2835b043a2aec3188ab695372a6c57344d78b4216746058bf306b60d9410e835305ca1b7436d86d90dae0d84379828115622aec55a8ab715722a8c2ec84d69817017c1fc83d696a3172c2e48b5095eb178457a4a1986ca0d6c1108a1915ea08441178c0a950f0d941ad822108162a1c4b780a515312fb66808f6d19d52f1e5f6810b178d43760cf8594a03b0f743bb8ce499030d941b0835b06a633f41078c8097e74074107821117e5435600990d4a1b7059c0a24fc98db21b5c2bc857106b6141c7e4868e99cb33941f28cd4a1b319342b450d78db21b5c86b4f939f260f0a86bc68b0d1a132c1678f94a1ab079c0dd50d384ee06aa868c3711ede1d4a867c47108d6332281fc5790ae211342824b1fa07e0f0a3f6c35b06a61fb458f82de95fb17fc57e5029a0520dc2866c29f03a5432e20b823ea193175457b4c9f91c6176446e4aff8b4a2ce464f4ae983521d2c8648746952b1b7436c8a948f671b643d985db15fe2ba2585c58306ca038c5858ff096cf40c43bc404d96ce01340224aff8bb62bfa3f4c7e90eb52b2659c829a955b2b2436e86db0dae2ab2864c79b1eb20f1c52582028bc317842eb81b6a18f168c68350c58b4a327257fc67315fd430e1e4850495d711c42348cec95cf2b9c36e86d715d62bb2860c6dd0db60d941b08ebb076a16da85fccef0d6a33c285ec5a31a192bae2ec8aeaa04f0d841ad9026a17734042d38c98a1731b6c580c3910b6d2bc6106874503511b863708c2c94671b7436b8a32902b1f5c40a4acb83ce0742564ca350dba1b6c36b8b010bb22c22550c5d915e128ce2908a331541148651a86dd0dae2b242ed8aca89af181c67f43f18a421b3433884d7036e10941f886f9096212b41b950b78006038c070826900ad42d6292850aa167006c1c550b18b120ec41cb84bb0b6d42be0f681d2a15b09842f950ab94ea048451350a9847a08fc12e81d2a14f013c1648fbea14b12fc25b8392a14717fc28080e908c1428606280bf213f097c0734baf844e2eba84ec10f00ad426e0f4907703a606f415d8335053d42661cd8396a11f05ec11b80c49c6b168c3cc4d418d3e2da68188fe88f33029c3cc801b0026005c2d38e3507ca416c84782110402089c83b8d4116d2386a71acd9b1aaa3b741089077044e38d4100909780421bb284ac3e506ea0f1423284cb08c1423e68a8b691acd41ae37682029b0f07a40e94c478e061b923ccc799014e169c4c08d87188e38a45b48d4c9303166c0fa83b520fa06ec1ca82670fcd1e660538799077e2602623c59b199e3b740f481bb188e06f24c0c59b033a1a447ea83a90aaa26041c5845108ea10bc20290579f2e106a6c3c59b07ba0f946c381e9167206ec0de8c93188d361e1f28edd0752361a828c33105bd40ae232845a9fa314040748c789eab0c0416f4da7804a1902094c6e90e5604a2666c18501891e6605390510f32333482b4ce98612096c1b44ccd8b3607a47aa8ceb19d20efc6668da71e713d5610382110376005c6d24da787ca423a666d07703d2074c19a859b00363f440dd825b047d315e2388da69807300c600836898ab315c62a83688f3341442d380a70f32333400b8f5504220804815875b03d21e1c5d98edc9eab366c1f28bb3100a1e0c3cb8f54a057)) (q (ReplayFast.packedGroup 6 0xe1201ec5830af20e8c20081ff0dba1b6c2db839b0b72075c3378ca70ae233d401e87810fe20f9463d8bed165e110c26d82070a0a0e123f8c3a3199d1e061d18ccf0db633d42c185790746100465386d907ca06c451485830af20e8c2008ca719ea0f940d886db0dba07fc2dc85b7007a0e6c0eb8c7b165e17243188b84807b329c1d181ff0dba1b6c2db83b50b72075c1cd85830af2100467a8b39137600f201fc2b9096a1fc201ec6dd0db61b6467f8ccf17c2326434c83e500462ee45c38b8b0f021bfc01f803d0b4e0ae425a842d04b21fc632e85ed0fae1fc24ddcb3913763f8c85d4a8b86ce2cd459b85c91555292e67383e5199128a63188b8a93c70b5c102498b822226ba408c20f0351148629082008ffb1b7436c8afb163e171c57b47a18f0e0dca046c5830af20234202472d96c20484518467989c20b5c7ca45ad99ca33f21f8c5c9154d0e1636e86d913c50e061088b1e86cf0d941b0835b06a60e041f58bfd07ca0e020ffc3670b5a07fa1c0cccb07ce301a0ffc59b03fd090e2c1857106ca0d4c20d823f14650826008824283ff07fc1048cdb18e2083c66e836703ae16642cb8cc719be06a43a587ab072e122c2d18ce31eda2044655420986ce075c0ff85830af216642cb859b080208241c0835b06ca087436d86d919fe31ec66783e5041e2b143fe8ac28703166c104859706ce075c1f883e5072a10241c28c7d070206a41e1879b0e950e161f2859b06b60d9410e858303fe15e42cc84010e5a160c0ff8571083615e42cc84010362166c1ad8365043a0d9c2c586db0db21b5c1a98bf300b60e142ed863d0b923e9c11d80bb016e073c53a809d012e194c59b8adb0c6a26e407f8c4887e3166465143858b0607fc2bc85990802166c2cb836106b60a242e742098b360d941ad821d170633d42cb8599041201046658cf703fe1b642bf85790ae20e1467e86b519f23db423f8ce70a0a119c26d8b9c841307fc67a836703ae166c2c185790b3210042cb8cf7199619e45458c77149601a42f08cf514520f7c5de836703ae162c2c490d719fa2ba410485ef0fb6011c3d0898b0c0e06ac3a587870f360fc41e3498b8db61b5c1b2835316122e6411f809f016e01144c54a298b1616242ed85d9151e28a2545ccf5036e177c2f08385151e33f2525c6dd0db61b640d885d5170e1ff45c24a29a1ae33f23fec6070c0a1c3a396c1b10dba1754560467998ee1b6c36c8bf3180e06a41f3874b158a2b0c3c3860506e918f636d86d91716172456145cf8dba1b6c36c8b87170a181c58d4381841e33da1bcc4dd08910d9e2e7863d0082175431e83810b161b7436d86d90dae2e541bc83670ca10de636c86dd0c7a0e045ca8caf0dba1b641bc8b870b321b6436d86dd176a01040ff8a550b7e18cc1c88ba686f307fc2c1857906f118f61c08caf0b9e07fc2c586dd0db6160c2bc8599080218f42cb85bf0cf206dc39687fd170a2dc41c88b7b0c66341c34c83851a191ff60ff85a314a91cb636e86db0dae15fc2bc86511eda0e4423f8b9316e22e441f2860519a119e62c181ff0af210042e385d5036118f60ff8ca6870b16242c585e121ad0e062cc858303fe15e42008caf0b9e18f41c283808c7b177c02043858bb22b821c0c5df036d0de6200838506f20e047ec46379ee60f122e7c599199e1b7436d85bf073607fc66e8cf507ca0dc43c28f870b2e33fc2c185790802162c2e7848b0c6e18bc4088bec8c6f166436e86db0b0607fc2bc840119ba33d466783e50362166c36c836506b634043188b8b170a172410e8ac28b9f06c436d86d70ca23404318863d16f90d9e1c885be83ff2a8c31b86790b9e07fc1b386db0afe15e42cc8597199e11fc67f8467159d18de2e781ff0c6e19e41b386d90afe15e42cc85970b36333c23f8cff18f6119c2238ad10f4a181c396467983fe19e467a463783fe33d431b8679841e166c63d463783fe122c2c586d70db619446808637091607fc2c586d70db61944680863d15bd135e67c820f18fd07fe1b38caf09ae19e43fe80410baa19e41b3859719da07fc65786dd0db215fc2bc820f18e6168423f8cc908e22e7a33cc4d703fe32bc2c586db0dae16642cb86790b921a642e681b719a21ad468390830ca119e62bc85970afe0d9c2cc847f0b36135c2c586dd0db61b6436b80410d6a16942f085d50bbe2c0c5cf8b951f061944329867914520e4483346798db21b6c36e8bb506c20d6c3048281164d07fe26b8367195e07fc020869914961d5c2c586d70db619e4328848b0b32165c533c80519a1292e2cb8cec83ff07fc2e747fd8b2e1a6467645cf86ce32aa0ffc67909ae32bc2e787fd149619c42e987cb0de217840ff4a438f7a1742514c59719351ff62c586d70db61944245844b0f4e1ef451485d28b9f135c2c586d70db619e4328848b195e16241ee87fd0996112c3d387bd145217542e74a298d32165c65d47fd8cde1b641b2835b06a60f64032805f05ca088453c8a4b151519e626b8caf06ce19bc33c8757217e1ad436e86d90afe15e42cb8d070d321664669847f08ce17545cf4757836e171c02046798b4633bc33c85971a0d19e634c85d30f921e1c2cc8cd308ce0dd226bc4d706ca0d6c33c8599043a1b5c36c858b0b12135c34583670cf232042cb8cd519e21b7436b857f0af2342423f846715a6) (ReplayFast.packedGroup 6 0x4d23cccca70d6e090209cc6d90dae15e41ad868f0272401235bc79917d904d636e8a35154102663af86d90dae026434786b7026a003a35bc6d90dae16442c9868a826b15e41ad8135200904be3188c64813315e41ad80991ff6003a04cc6d90dae0d6c1a985910b261a3409e82de811b090401e8ca70b0615e41b2835b00ba0184110840501c628dc6078c2d042228fc4b780a301422c7a045c03d0db21b5c2b8835303120614030808b013204bc09881330d1e023400786b7033a3204463408d807a1b642bc835b011a2b6c3c085ad1372059c088801117cd1e062bc835b0032059a04cc3a301311ae62c885930d16050c34645e981aa014a04cc099011615c41a981850312018401e86d90b0615fc2bc8361080217a435c80e90dfa046424085ad137203bc5bc46b98db2003c35b819d118e026c5f945e98afe0d8408c85830af2100404581ff0dba1b6c36c84e5137217a40768781163917a636c836106b603b413f8b1c89cb090465381b587ca328a04cc08b0ae20d4c0c2818900c2090401e8ca70db2160c2bf857906c221dc1d18401144e16b41f283670dfa003c08c8011133204445ea408b8ae20d4c0c2818900c2090401e86dd01320be417e82ff0bd21ae42a4808b000e26a40da8f9d13d6171c4f841b5807a329c0ff84e50b5a27ac4fd81b5204d13960ff86db0db20d841ad85f70c4a09fc00b874306ce27aa04cc57106a606140c48061099e00f465381ff0db61b642bf857906c20d6c04c85e90a92001c4d486b9011613942fb86250c460e8c2408f6d053e09fc00b81b306ce074c54b8a0289cb180c3d383a3023e00f42bf85790b5a335451185410a2e1a7c40087b109ca110c2408469143d1e9e01e81ff0db61b642bc85710a0a3db43b985f91a1a16b43118633207e2882045c57106a606240c280610a92001c4d48241007a1b7436c86d70af20d6c56d81310266059c3478f970022022c2d68be7022226d42e489a28d7315c41a981850db21b5c3af86b9026204cc34746b98ebe15c41a98189007a17a40c280610a92001c4d4836106b61e9c232860521462bac668801b05121ae23d3d0210f4d26a62c18579080a3e5c20047a78482329c36e836106b61e9c14489ff0b8e27ea3d3c01700363dfc1b38a1e8f4718c4686475f807a33122f4c57106a61e8c0c2454984821b7436d86d706c20d4c00786b7033e164c14d8653152e22d42e48904813315fc1b081190a4615c41a98185023e090401e8ca703fe1b7436d85830af20d941ad8099080a1524302869f10161ce40ac80ef01e60fac4da89a90b92413c4d145498ae20d4c0c281890132160c2bc8405194e07fc2bf85490f4e17a400d875f06ce122458c87f181da26ca2f4c19d0b0615e42028061007a329c0ff800f201e1bf451b85e90afe15e468484830f67181c58c47a78a9207fc36e86db0f0206742b88353030a0624030803d001e1e8e37e8cc48f0306cc2dc46fd8db21b5c0a0813f0d1d152604c85830af21014120836506c20d6c112854904fe1ae60ff8cbb0bd30e8c3af45498dba0d841ad86030c0e0a242a48aa90b9a2c6a2a4c5c70b922a9204cc52302a215c41a98185023e133c01e806902b21cc439b87390f461bdc405869f0c061814303857106a606140c4806104821b742c1857906c20d6c2f480990802006404980b5072a0ddc14183f187e22c8a04cc09f0dba15fc2bc836106b6026c04c8019002e02d4244828916422c8c2a4841f0bb210322f4c57106a606140c48061048200f436e857f0af20d841ad85e90d721adc00c801709120a2458c85c716451ade35b800e8d7315c41a981850312018436c86d70afe15e41b0835b000a050409f80e9012a1a3c141848301aa26ac0888be68bd301a404f86dd0afe15e41b0835b01121ae407485e90506120c0228b228d73160c2bc84011f2e1ade0ce8a908bd315fc2bc836106b603a4141848312ed14860ac80450dee1cda267c5830af209040d884a787461002120c24119f2168c67a4241807a33f436d86d706c20d4c2fd865315921b5c36c803d19fa17ec1208f6d0d1e132c1ad8365043a339c61f8ca70db6194c1458651091633d42258fab0f4e0f747ac8797078e1024205852118422fcc104810b17bd09067b68ce7007a33f42fd86db0dae19442458cf504820e8c6654241859e090422385e1202509060ff86db0db21194233862319ed00f6657803d0b0615e41d1840106ca19bc653857106a606c435a8781048229547b685051496136c11d86fd0f6509063c0803d0b0615e41d1840103621ad4337857104821fc42828f6d218909063c0803d0b0615e41d1840103621ae435b81ff0dba1b6c2db8ca70db21b341b28353099e13843388b871716176c2f485d915e62dd412080bb0722027c53a8b7f031a05dc25390d88fe306c436e836506a62e042ed823b15dd1e0601e85830af20e8c20081b10d6a1b743378ca70ae22ce43c08c7f18da3db41f2850518e6136c2ea8b8083631d5c0d847819672160c2bc83a3080207fc36e86db0b6e0e6c2dc81d70cde15c41b2835b0f0208741c285051eda295455c8cd2870b1b7436c8385157e2b5c2e38ad48f0300f42c185790746100436e8ca70db2136c3f88f6d14961e023f8c03d0b0615e41d184010dba1b6452a8781836219c42ea8b86870b081c36e86d91eae)))) (q (q (q (ReplayFast.packedGroup 6 0xed46828aff06ca0d840eb81fb03fe1b7436d85b707462ce41cd8cd5190632040d4874b0f0e0dcc03d90271a1101ee1d1847119a901e61088200807b30e4120803d194e1b7436d86d90d9a15fc2b8836506c20d6c03d808b0eae0f841f482e5091a06c45d58bb51292172c56e8221043a005c1218a8d031a01e409a80990f1a128408c862f06fe044c253407980f606c436d86d904862a341b2835b0482022c36e8bb50b962b74110835300b601e40da823f131230940508b068487123436c86db00f606c41b2835b0482022c36e8bb50b962b74110821d002e15c41a98185158e1bf409a41b18482022c03d86dd0db60d941ad85c70b9a2b6410e907d091a1b6c03d82e50dba022c12085c7174a0d941ad85cd15b2088410e81ff128a329c1f283dd0afe0d841a98fbf06fe04445ea8be1216606c40da83911512016c55680ff0476090c59f44a78a960cac7fe448d811601ec120803d03fe15fc1b0901d1f7e2f9c088837f8dba1b6c36c89bd0b8e27021b3c32b0d7d0b96120808b0eae0b9431f862f00f61b6c36c836106a60d9c2e3829f16850d9e120808b0eae0b9431f862f00f61b7436d86d906ca0d841ad8353176a2cfc2e682a315b22ce410e42e58916022c120803d06ce12341728f6d07462952172ccf105ca33ba1b3c03d09160d9c1cc824101161d5c2a28ca707d20fac1f0807b0db61b6436685830ae21be43dc88170dee1af41a2832b0652106c04f80cf06fe171c58380b713110dfe36e86db151202d44c2436797822efc172c6db0dae3f82045c5830af2129c04540998db21b5c2bc857106b60d4c3d38457013106d603d85830ae20d941a9841b047e2ab20d8c57106a606240c286fd1f2d022e03d82410dba1b6c0d88b8501162dcc2ec86db00f615fc1b081ff06ce1ddc7df89b702222f82045c6db00f615fc1b081ff06ce1ddc7df89b7011642cc12086dd170a18f41b2835b05ca08840ce857106a606d41c88b7d020229cc37e818486cf01ec36e86db170a09040d883670baa333a1b3c07b0dba1b6c17281ff0b6e090436e86db170a1b645c585c90736329c36c86d720b60dc43c18797078a132c5ed868e85cb01ec120803d0dba1b6c2c18579074610040d88b850baa3412045c5830af2129c04541b58b0615c482b408b80f6090436e86db06ca0d6c5c2821d0c7901ee03d84cf007a160c2bf85790ae20d841a982e5011606d4200837f0bea17dc250829f1a1a16b41b3437f83fe1b6c36c857f0af22a720dac1ff0db61b642bf857106c20d6c00d897904fe0e5c31285f50941022e1bf807b05ca139400380050006022c0ff86db0dae17ec32985951f9206d43c081470d1205120dac241194e06d417284e50bf61b5c36d8651091615245338cec8a9315e42bf847f0b06100436c836106b60a0c86787b316f1139601e86d90b0615fc2bc836106b6342467883a3080211fc66a85ad08ce2de4303828316310dfe1d1835306c20a7c172808b099e09042c1857908020dfc3188a5486ff15e42bf847f0ae212841b38cef1f0629b45bb810516610d9e319863516650b96267803d1eda0b942ff87a285cb0d4c1b08f6d053e01ec1208ca703fe1b7436c85830af20b9454b83670ee6249420080170e862a2a1b3cf6d05ca2a5c1a98361053e01ec1208ca70b0615e41ad828306fe005c00d8f7f080a059c1b38b31161a03cc501437f9eda0b941a98361053e07fc36e86db06ca0d4c11d90c10b710b961a983611eda0a7c03d81d305ca07fc36d86d90c4a06cc49242e580f60d841d181ff007a1b7436d835b05060b942db8b390722331403d80050afe15e424484610b0610040ff80070b2a110c04584cf04821b641b2835b21461a243cc821d200a13944c186b70b9e3182172c0050afe15e41cb845f06fe122209ac6db0db21b5c1b083530a92003c0cf8593053624243298a9680f7133c045807b0ebe329c12086dd0db61b5c1b2836106a638d465f85fb0ca6194414d8cb7026a090c11f8c19081608bc864424383fe1b7436d8b3b018904d60ff86dd217104be5118a6f02422d3204cc6d90dae0d6c1a986e0811b03a4280814680f7002c00484cf0116026403d808d025e0184585813506ca0d6c11082410b0615c41a9841b047e0b945f58c250422090a172c5830af210141208ca7150e286209ac36506b608842c18579080a0904653857106a60fac5f5841b047e286409a8a7a825f0d941ad82210b0615e42028241194e1b6436b85711eba1a3c2838f6d025e1adc1f58c0d0c660b9235bc6dd0db20e1435b8b51169d1ade36e86d921561724538812114490e1655789eb024228fa097cf6d025d0b962c18579080a090465381ff07d60d9c60687770c6a2f1a046c08d007a303c6538a370af215c42858c670b061014120836506b60d4c11082e5070a084409d8127155d04ee4e38a41024a28f203dc05b00ba329c120813b0f6201ec35b47b1827615c436c86d70af20d6c1a984430f4f141c370c2df0d1d04ee2c18571083600f43708ca680f73e0403d4139889a141a03dc05b06ca0d4c11f85830ae2106c2678241194e04e41038a910bbe04ec03d85db0ff904ee59c8c1482730d941a9823f0b0615c420d82410af228cc09c84a7026904e61b28353047e160c2b8841b15ea090204cc57906b61d7c04c81390276401209aca35153e) (ReplayFast.packedGroup 6 0xbbc17689ef031a27f2149c57306a219fc40186ca825f06540cb89db063a066c4b189a10b0a0bcc0978a2f057212d434d82930d2e1a3c25a82b90da215cc0c583510efa1fd432e862f0d951a6e0cb8195036215cc1a88cfb13ce1b1c2e08195032e276c2a586d10336258c0c58a05145a0964216877d0ef61fd434d865e940b16141b185f293cf1b440cb819b12c6062c2c2862f0cba1fd43be829384a209644f79089145904be34b89a105261a3c0d88cfb032e066c4b18195140a28b42e385c9025e27bc5318be5006600c450d85b513cd298e0cd85850af6066453185b507763e7c0284a6383360d641b1819900b2014c0fa8b14940b065c0cd8963033216c42d789e700b200c45f242938ae60d4436582f30da206540cb89db063a066c4b189a1031616141b1862f0c8e281407f82ad0be628b412c8b3d0ed20a4a0d8c57306a219bc36481b0942b066c0ca896704b229824cec195032e298c0918a14834b06540cb81a4932706540cb81991326048c4ce4ab582a6011253cc1210a462a124d0c195032e06644d08121132d18c636982b9096a3fda0d8c57b06b219bc357819b032a065c2c285c103622ad44be8ab70c62094412c8a7921122d72318c197142215ec1ac866f0d5e2d8429182ff032a297c2a5832b033226bc0cd897d0d9e062c55c877d10321b0455d8b5d0c622d7c2d78b49085612cc3bd4abb83161df43ee819b133225f255cc19514be152c0cc89af033625f4367818b056a0ae45498b5f0b622d7421685b50bda2d243ed84b30df12ade0ca81970b8215ec1ac866f0d5e06c455a858506c617cc2ea8b5c836306540cb86770ce606c255ac195032e19c40d2c1a514c92ac61fc801918160f640ff838a955f0014556c1ef03a6015c2de82bf06d12aae00485c309fa159c22d852d155325bc0894aa781e60dd2552c52716dd2a8e1ca839915430e6c2458800953f11ac2348ea6953b08340d44a9b831e064c0394a978ab20612048c0910e8511ee23d847d02252a561cb843107311c2e385820495230f6421783da951f08441f58636951b007c2058f789517087c45d4a8986e62a1e3c28f8714e129ee2af86c68f8f03a43e384ff0b1e118a53ac019177529ce1fc83d48af310bc2ff83530bfe31e42bc846094e311a42244a6f893a0e623a4c20d162206b438d874894cf00447af4a55875216642dd4a4b83d216ea51bc19b032e0d642c2857b06c6100404e8a37043929060028094947b08ec05e4a378336065c00b8094946b066c0ca80be9467066c0ca8a29882e02fa513c1d700a115fe074808d0afd2896330862494470d7c1ac836306a2300c2348bfa9443056484387349433075c2de4a038a960cac0bb49ff85fe1a7a4fdc35906a20b824f8c5970cc216f24e0c0ef01da022a4dec0bd17d126ee07784468f1f10d43c749b985860aec0e941398a4a153409c49b7828a14ac0b349b5876a0e52111cc8d052230ea10fc21f06ae088a4d4c05700a212e421f81129333096421685ec81a30ae425a8115200203424c4c3df07c61eda4c2c2b90cb5260e2af818892f3137c224496f897e12dc1cb494589320e62492c56b0aee106a10bc21704320262400c4471f160dca3fec05b046e02f419b81d48fdb018c20b83d68f67170c7e947b18e3a1e223d3c1e70026166c83b81bd21aa00f60e98335057600f23d1c2bf03a51e6619f855f030d06ce0d981d08f1f097c05b80e28f031a3c34a85f70d611dce1ca839904831534120476789b61e523afcb670d3d1d5e00989808e8714d40b346fd8a5a044a370c1bb061206f236ec55b0d911b6e05080388db3136c22546d78a9e155423146cd89fa31e235bc1ef03a1090625c82408d13102c1e3444b878e3eec225464f860a04f4802463d87ee0e9c0894639866e15640c445e184c60c0c04c45cf88e20dca2d6c1e90b79161e0cd81990026079c02845839f1611222bfc2e10289060e2ac81828af312dc2b8c5550225159e27e83d88a930f941e144f580b603540088209012a0c3c80244e58c92419226bc4b7089a1282267c5630aca159c339831f1a81123618c82a91fd10fa629180710b9a05643b186a087c30acc303865a8747155c19c864f0d8d0dfe26482cd1f7d0da6264811886cb1dfc35843618b3606e21adc58d0b710d4e293852d08c10ba604d809504ca0392173c0250e0e1c7c0578ba902190b960f6829703a500f601e8ce885bb00f464b4287807a41220d3c03d034d0a1601e84f4848700f416e4241807a1d9a0a5c03d029507fe01e8fe6836f00f47f741b5807a1e3a089c03d0b0d026601e836880f70b9c1a582e880830a1c1aa8284807b01ec01e80410b861fb465f407b8b4632da020ccb7013201042fa85a3197d010665d807b0226010434c8cae822732dc1ad835305c201ec01e8365036a17842ef811321962caa0dac5d5196d06c63968a84834b048c50b4099995e026465b418da046087209ac8150bd9026603d80990d32010435a835b06a60b8436d86d7197e19440ff86dd0db617542ef8b01165502660ff86db0db2026486386230c4a119413781ff0dba1b6c2d285a3193a16e42db83a31672075c1cd8cd318fe135c0d2409999761b6c36b865306a60d8404c829a82272a540db40998db607fc36c903d0c49022e31c837280f707fc36e86db0b7207fc36e86db0b6e)) (q (ReplayFast.packedGroup 6 0x14f426c84d514ba06544428197139e15cc1ac857b06a21b2c364864b02da170c34985950d62187c0b9416d893a335a0aac18d032a0344097819702da05bc0aa853d0a82297434d85c0831b065406888850362065c1ac857b0d9e1b445e185c1143629920b7c19501a2065c0978993095e12a42598a5b14ba295c34d85c102de16bc50a819514c205b40cd896706c60d442da8a3900620ad40698711008e1d3c3ed81df0bda07042ed823b148905be0ca819b12ce065c4e785850af601a403686fb14b105b60ca819b12ce10b42158a610b5e295a0aac12f032a065c06889cf0a32066c4b3899303161be42b4880b04f2055453085b10b5e28e452b825513b505560978195032e03444e785190336259c4c981b106b215ec2f3825902aa180c35881a50e1a171c2e48a59027605b452d816f02e703b4526416f832a066c4b3835f06b205bc03480d300620a240d78a3882df0d642c2857b06c60894203859b035e0ddc2dd416d832a065c07789ce82ab06540cb89cf06b215ec4ff8a650d62185c0778a5a81a304bc4c9819706b215ec09180d10d6205544ce86170c32283407889f882ab065c0978123140a150c0ca81550b821b3c2bd835901a21ac430186af0f02170c4c982b9096a162432c819b032e257c509842d031616142bd85b70cbe1fcc37c85150a26282c7b48a0c81a3066c0cb812f0246257c5028a13085a09640ca81550b821b3c0688543132606c40c581a50d1e145c67d85c90b8e27a4505816d133a0ae425a877b0df21a743f9865e82db066c0cb895f14c62f940198031141216d44f24155832e04bc091858506c605542f98a1282ab034409781230ae6065c1a886cb0d9218bc0b6899d02de145c50b867f02a905be09789930336065c091895f085a150c0c5863082db15cc1a886cb0336065c091895f085a096436a85431326062c1ac857b145a1a6c5008a0f01fe0ab461e84a90cc21ac46229085034905560cb886706b215ec28b8513142e283430986b081a3066c0cb812f0246257c4c98195068a0cac0b7816d064e0c8c2e089f3140228145168a13133a10b4068803114562792097c12f0b0a0d8c0aa85f316b905c62a5836682af1fac32f4155833204bc4d7818d16be12d415c82b7032e28440cd897d032a297c0c583590af605cc39686af0d6205c40aa815682e3244c0ca8a5f032e0cac14985c082af05c4216825902ae1dea0b8c25902e105ce12c82b905fe0d940b8c17302e20d240238ab486cb0bfc291842d04b212d415c877b0ad205bc13c8ab4831b0adc0978199135e065c508819b12fa065452f81b10b020d7c0c583590af615940c682b5055a0ac45498b2d162e16c45168b5d0b8210b42a583650d6219b42da872d0c5e2d2429184b3094d0d960cc89af032e28440ca8a5f0316180c30d861916b61cb428f84af0ebd0ade0978913032a297c0d8819706b215ec36786d117861704396867f06c9063609786bb0aca06340cc89af032e28440cd897d032a297c0d8818b06b215ec1b183491fd23fd4023856120621d3c5a48563152600c40778b5b056e1ac439685af0a461c340f08b5d034210b42e480d3156601a41124563825e1aec2b2818d0ac51aee0ca8a5f032e0cac19185c1145a2cb22b2c197025e28440ca8a5f06b215ec17b82ff162e1c543964563833226bc0cb8a11033625f40c583490ac216d45a44561808e276a15bc6030c2e1cb4291869e831b066c4be825504b22a4c2d88b5c825f06c40cd81950316065c4d0812f02420bc44b5818d0ac215942b184af095212cc25a8a7d14fe29a454182b70d36170435d88170efa095412c8a3b0b662a0240bc195056a16d451d46bb8b020d7c0ca8819101a1af4317866d0c06185c4f7469b8ae60d441a1c6450d950ade0ca819706320c7c5298a2d0b8106360ca812f0242066c4b582f113420d7c0c5819706b20d0c51d803104aa0ad40c685c1140a2a0436a842d0d360c645298a2d1506054c06980ed0e22293c3df874f0cbe0adc3018a068d370ad412a80310692011c4b1418d93420ad40cd8195024225ac12a803105e2062c2c283630d9e0c7c1a48153008e034c216818c868706540978121033625ac4d081b10316065c1ac857b0d36279c1a182ad05720ac45298a83149e16c4540842d145a170435d862f0c9229fc2a286bd102e1be453c87158c321ac235dc195032e048451685c1033625ac21682f10b02062c38a906514f22a1434786031a161a7c404880b0fae1be435d8998945b15cc1a886470d95279e0978121032a279c18d83191492294c515c1cf06c60d4411d4a1b85261ac24f3c12f0242066c0ca896b0b0a0d8c4f382590319279e09781210d36066c0ca896b05e226840c58349008e276c53489e70b6a2a0a4f7c69f1509279e0978121032a27bc52789a1033625ac0c5869b05e20d2402389db14d216cc540877d101a0d642bd89e70d6218840778a7c93df04bc07689a093cf04bc1788121036206540cb8a79150a1c3434f86070b92180c5278b550275276e019842b12c7054c069469b832a1b543698a810b622a0a0c6c5f3150104be4d0819706b215ec0978a310d62063430c861713fa03c4515418d832e04bc51889a1145e0ae425a8197145e1b4c2bd83590d62180c0ca89db063a066c4b1818b0b0a0d8c2cb865f0be61fd451682590efa) (ReplayFast.packedGroup 6 0xe5a318c3052009187e249896f08bd16fe36e86528ae30f6c54885708b5715ac2b684888a1b1e241b941b788be1e9c23141ab87221d7c2df404d8dea187c1b5858b1b82143431887890e9a1dec2d581ab03ae07440e987a9035a081c02681b7152a1004296852708b506de3bd9065066a0a7c1ae85bf072a26d41d6878101ca0d4c29a8009000a024a026c2070f5207443bd850d0b1601341cc864b152a06dc04e825f01c906de0db845b0a621222026c2070ef6074c83281d1066a0a7c1ae85bf072a26d42d483ad0f02039404e85310a6e2c9458c8b2312ee173402645bf87221f9c2df41ab83561ea613b8de08f4f149424445ab86d6162c2c485ab07ea0fec244878107320f2422d47818932305c08945ab80be0f5c20a85aa8ef7124c3b9c3b1072d18c61b5850d0b120dd41b983dd07360e5c1ca8499092618c42d5c16f081e13a40898c290b46308a286c58b093a0e5c1cc8a950b560ec432a86510532156c36e841b00be14341fd84fd0912116a3b4c33d0d911d7e13085be8e5b19343fa46ab8a521aaa31ec20f2019187e37a863d1b8237e41b5848504ee1cb46f68df517121e243a6861f20191cb66fb85a31bf60b943868db51a46045c08889aa8c7b37846e0836b090a36c413b863d0f121e143a68f870f8606b42238611040e122c1cb85a907e2377231ec27706ea0dcc1cd83970916111c3d287190c7a03e400881ef21391c56088827701f118f638c827701f218f40888d248e2313741e2470d8c960ed44da81ef081e07440e990ad06ce16fa37dc1ef00ad16b62d683748df300a437746f59b921b7e2d28dde8d9f16946e346bb8a4a14b41ec469d9ede18f41ba469b8b1a1bd22bcc4fd0a1a15e41ed467d8a4a044a243c789090d196682d81cb0401192e1da83968c8713747bd4487a1320dca242c4870aea121231ec2770e8a1eec80685cd212118c66ec83e51bb9189e1fd81128c431424022461f841e37d230ec261047118563a5900c8b5b132c2d645e987ae179e3b983da8b5b0f741ec456981f640340a8820701350aae3d48448844b0644112418d83260632023c191008d0a1e02e828684ab0aac12a456780be2ac2246c2ed09190ab61d2863c84f310bc156424d849a09e22b2c19d15150fa617e83e88ac700442f445618b3a413229ec52313fd147e25a89848a2f018c514451380be29ca287c2bf0231135e2a684d68a1b170c2b344e58b3616b226cc5230e19135619b8a9681230c3c04844cf80c628ca253c33f14f50f8619f898286d3161c3d34367897613921b2c2cd06d10d2626390a6868b14dc4c342b780a60ad6164811885630c4429786ae855b15dc2be8431052b0e2c1c4859d09050a4e1a7835d05350a26287856b0a1909e62ee85ec84b30d741ab827e84ab0ca425481030c7e070c08a82950ed21c8a112c4b5057240ba0d8c36306a208fa0d2c5ff0b29063612c842d0c4d062e5888719000105ce09089fc82df017c1ec416d8cfa3e8a0aac0251ef104ee2fe849d08c504be0fa81ba81a7165c33085b681a3165c33085b8808f0ae425a8ff8808b01140ca819702923132022c155032e04bc068812703360654092895b140a277421682590daa06644c7885b036216041af83590b0a15ec02286b113c2145c17980470b821a3c18f8cfb1a06171c2ec89d313aa034c25784a9096612d44eb89d913a2277c1bb866d0b56190c7e3840081a706540cc8197131e16040c586df0ef6203c15682b90d7a27344ef862f20c9011e0cb812f01a2049c0ca8125008e272c2bd83590d622784179851702aa066c4ad8a0513ba10b412c86d50332263c0d88573031616141b183510d961b240b685fb0d261de43dc85c320621bdc35085c70b92274c09d8405043a01a40d780d300622712023c0d1032a04bc0938125032e15ec1ac86b113c20bcc28b81550336256c50289dd085a096436a8199131e15cc0c583510562011c365862f02da1edc3bd87bf06320f844e68a2d13bd05b60cb81950332263c25484b513b21a6c4ef4047825e03440938195032e04942bd83590d6228144ee81b10b821a3c2ea8d02808b05540cb812f01a2049c0cd8195024a256c50289dd085a096436a8199131e06c40c58603008a278428b82f30d3e202c37c84af095212d44eb89d913be186c34d89cb0b820ac426740458c0605540cb812f01a2049c0cd8195024a256c50289dd085a1b540cc898f0316011430c862113be275c15c84b50a26421c3db40458af60d643578155032e04bc068812703360654092895b140a277412c86d50332263c0d8818b0b0a0d8c1a889cb05da0ac40b685c10f020c7c2e183490efa011c40c86bf0bb6272411f809f008a01a4202822113a601bc09d416d832e06542bd83590d5e17dc0cd895b085a06644c7885b0ae6062c1a886cb0cfe18bc2ca86130c2a275c4ef85130c61055609780d1024e065c0ca81250332263c42d857306b215ec1a8853d0a82136426a89d90b821b2c364864b02da170c2ca86930d62187430f89d701e2272a068c19b032a16141b180d112ce055421685f314c105562c283630be604bc4c98155133a12d40c58195032e03444e78519031a05bc2e085410df21f6c0cd896714c217544cc416f825e264c0aa899d032a065c06889cf0a3215cc0c5835102de1b2c317863082df04bc0ca80d11326))) (q (q (ReplayFast.packedGroup 6 0x3a5a4d5cddb01d236f20e7c3970b6a19520d5c1ab0b36022c74a41ab8b36022c741808b0b36073c28783e51eea26ac2cb81ab1a7526ae30181ab1a6d13d624e8f74839f073c2cd808b0b12002427a8a4f1b8113d60458e90839f13d42cd81ce933f1bac1178f5a8f631624004842906e60f741cd83d908ae0e5a0e7c08b1d22162404580090f6231ac0e78e968f6303a40458e488c5b197431683a08bcf10245c7450f804225da27ac59b011627cc74943b3959a277a15ac11115a23e920e7c22f1476270a0c5c20f0401022e287808b039e00a40c541cf94b2267c045811f0a1e06842c580050012073c13b8471031600843d885e7076635fc69f80d5142a0f7427a80950ad615d4295853113560ad41c8845a876709dc23887b1023e068451383dd07ca0eca513c70f06ea41644ce81d70f121d6c0e8871d044e03ec09282048f630f9c3d84a1588e209dc00289cd0e1e043c51345e78c0629a20e7ca590116047c287860304ee11c40c580210bce37647648d470e92362c0e781d30dce075c1038a150e1d179e54585e70e1a34720c5c471031611c413b80050dd61bbc00084290e961e2438c83dd21a60dcc07c856903ae0e6c087811115a92966045850f004a41bc3c48a5900021c64375874b000a09dc238818b21a610a41b980f903ae07741ee839b021e15a456ac0571a212966012808b00021c64375874b0dc641bc3c4816b0a1e001413b847121a60dcc07c81d70736043c0888a5900ae34fa503c5491ee22e224cfca430115114610683e720b21d2c3ad899e8117143c30181a113e609dc2388041140e070456380e9011612742288e6f05420a44587408b872e0e6c04581dd0c9634d2503c9f30a1e180c503802115aa03a472a8a791a692b567658a791a91281e23882770dd600047b084290e961c641ee80fb0ad201c45034a73822203e24e7c49d0c951dd63c587348a1f1dd450743b39a96273c6c741cf800a03543fe8a73039e015402883b30a1d29ce06a80091ed602f420c81848eeb1dd4014897714e51dd6539820f07ca190482c80210e961d6c3e481a9035a080c10089ad1f620abc139831b049232143ba4ad3845e270a539c1a10b2e29cc7854ad18e3603e2567c113050a11dc22d4acd87ca4162564c22f040929660e981d105162962563c5a51e252b1620c841302252b0e24f841907312aae1cc8a950b1610545554ac187ca369a55fc559017d0ade15b8054939f001400489cf041213d406a856b012a02f4187818515770d3c10e499d933a0dd24f9c59b13e51fbe26e87ee952f137437787ef8f5a1e745d687ee93e72a5c4f9846914921c743a6836f07ba0f9c74a8d8f0ad2283a55bc46914912ad628183d8952f2a5c55a8ab69573192c2cb81aa956f27cc7834ab5951627cc6ee49ad841e26b24f9d04513e52ace7578a2b8b4a3a1a4f9c59b13e63a44107846914921d348068a2a95633b542d28f2693e7166c4f94a93804234624f9c4691526180c5458a490e9a41bc4f94a9395162a4c54bc02514992a060128e9715023b3c10789dc949b11a452649dd8dd627724f9cdc113e629a2549c5971bc1272e4e58374951716240048a4e950b0f941b74a5387ca294a2f3c5890012321c2f38dc89507083c53f4a819472377a4c1c95f09f213bc4c14a7f804a29f6117909294f716947354a798356192a539c58900123a6465c8f23041e27147688a390bce3782534c04d1ac1298e2d28e8294c33b2452ec5a51e11296e395812c94b3089c1734a57876a2e8a529c71117461e4c1cd903892bf0f6c4af83d8949f133c2f34a4d8dde29263d687891309261e23489869487047c0754a3b881217a251cc20f004a2db2519c65514630ce436e47ed8762125c1cb46f5892e1bd22f3c7ed082e179a517c46b08910de61f28378945b38940748e04945328a47824a2b8b2e3c2a514c0e91cc9286e70680e91c0128561ee820894273aac0748e4a86f313747de846706f11ec63d88b109423084403b4a0f8b2e3c72505c5971c5528262ae8184940f35ac0748d8c940b0fb41098076940309243ba49ff84ee3c724fec20d2019062e13b818a93f30fb421449f3842640324f7c3ed0ee1267e4cf8a9c93d32d1c0ef87510fb916b63c485ad14e1279e78a89e71d2502ae38380aa93cf40344f2c20f1e21278616382828ebf1a5c3af49df841e2daa4eec75b1ef9276e13b8f6093b3035404942b581aa001415a49d788e23d224e8c4dd1ef10ad62b182b500a9273e06a80050012414c10449cd84ee11c407c87b18f620dd24e5ca430f05272610782d720d5271601489c4935700244d549c5845a424a2b4c005001209dc2b449ab81aa3dac05f89a1867606124ced0790f05264e25b8480931f153c85a41ab936a07bc0e881d306ce06aa4c3c7870f56261683d83729307017c1fa8113081e0f5a4bec48b0c9525de1f2864092cf008c846496384ce09b404b495f882a0fd24a2c09317c6026a42dc005102f0ed402b480f86120872026c04100991fd61078f608fe7065c0cd80928fd70c04140475f835a174c3de8746809b1d7c02647c3869e0d740f590cc8f770cf43294627865a02621fac3f50c4d1ee620a89448f4f07545f881d08f0307bc0e9475f88e2378230fc58b0c3d05ce3af8173139604945274173824e05ca3afc9f9162e048c52646f58766) (ReplayFast.packedGroup 6 0x1a741f8802d10b6277c5cb87890c7a2a2c6a849cd8d3a19641f88e2d0c7a1e1c4ef4987805a0fc471489df172e28a24bbcae91e251a7651c8a61141628e40a089cd0a1e1a745138977130e290e2d18ece941728e4530814114a63b2c2d38a0a94730fc40168a851c462a2c6a38a2d972e277a514ca8b1a99289e71485a3144d279e78489ab8b463c32408c5570d91196652181408bcf2b6c56a8ee68a1f1e243ce85e682830504074850f1cd6284c2218a2d093a18f41cc8789082e41bc4d5414190223c4c57d88111e260504574463d805a003424e85fd07320e5c2ca839b07a240ac1b9450f8c7a03a422183f114520ecc32c8e5489ab2b5c2878e8082830034016863d0f66204451683f1001228e44d58a4f0b1e279c3c4814109a9279e51683f1147226ac10781a1005a1d344f381a903ae074411a8aae82830024267841715860e541cc839b09720dc41ee83d509e20504089843f0a2d2a062d18ed2902318f45518417156e0fc40d08af91502168c408906f1bc52046006802d0f66105c1f8874d041e41bc0d688110f512be61f88aa3156e1d34016800d1c52168c1078e2d201a1ecc4088e2a8c7b18f47898af915f716947654af98c7a2a147824ae98b463c5a573c66115ce18942978480950b0ecc1f8463d8c7a4114530463d8c7a2a12408cae9100518f655b874d154610241f8802d15f2411478485a31e1a18f457d81d710212bee0e88235155e3c2a57cc469140e41bc6ec4a85945a11a45428e2295032a046ef4af79d9e2a0c6e449c99e4e00a44e44af58b46378a4c0c5a31e591356004841713020e541cc864909aa2bbc06290ad16752bce20b8398821b00940b5810d0dd1196610783e50cb2190252dc02502d6296c3744ae98b1e2b743308391146728cc328475f84de1d7a56ec66101a616f413587e694b3188c186827e821b1c84086498183aa074c20b8ac3046e0e543648adc87e3260457483f11032296455b4add8b6a194a4c0cae915ba26041f84aeb845e278a2efc53105d1175626f87fb0baa177c5ab4981956e2a8c20b8aeb000a2bcc4c0906f1a3600843774af3800a26046d78c8b1a552bbe2bb856f086e14241ea4aeb805a001401e907706a20d8c267823e95d30fc456e8ae908d22a145754aed822234fa575c02d1d921436002850c95d30fc42348a851d212a1e5d984db150d2b862fa8ae695bb0fc45708add0b4a20646db80271499206620b8aa282f31b040bc864d8c9a2062551c46915452b7656e83f095cf19843144ae187e22b8482285a51c752b861f88a5d005229da56fc11104de03e256ec02914992b6e2d38f0c943717d4330865087e30fc478983f1143600b400285a50a1a3b2a158c661037e18a41588624955f19842de80d1155b0eb42f94977805225da50dc3f11d2527be1fa81130dc313c41ea45a9876a2ab2286c1e9090b00f40e981bd03761b841a8858506be0a0c84480d1053d0fc6016800507e2121400680090a1a383c6208981007a1ee46988e1b0046169c72385fd093a1fb42ca839707322a541cd841707960f4408989ef08b614c41748d668a1b00b4242800507e214347928e97196600f42d38ece8a1b003401685fd093a14342ca450f8b4e3972242c3f11c520fc474b8005130235342878f0887e312141f880e9005a00142d48a1b185e00f456d45a9805a03a455780050b46169463185a9007a397a557c00d005a069407480050bfa12742ca8397073201ec1cd841707a2011422d846506e61e242d28aaf007a41bc6dd4aafa0de36e21f8c485005a00340d28aaf021e001456c85a3197a3cb401e82d707e23b4a56cc5a31d352abe006802d034a03a400285fd093a16541cb839900f60e6c20b83d108b6011423283730f12169452c803d1c2641bc6e44a599c0e41bc6e0403da0ee07a40de803d0375284e2d18e6e890b1214016800500120dac5098aaf09ea296456c4adb8b4a380a56cc0e915af16942d18e5e89eb0f9427a4aaf890a284c1f284f50b4616a2509c0e9005a0014004836b1426169452c8e56890b121456b83e50c821a742d18e2d00422aba56bc02d000a00241b585a514b23b2256ac5a31dd12abe00289811aa129660f48a58946319543288a31073112162d185a5155e3a44074802d09092abe743869d1d1912161f28641090a1a740108d3d15170ed45574a6986661b2a52cc1bd03761b840e981d11372096c1108335146e085a2f3c54907ca179a51dc40b0785260e2e1898294171a7478b450d8b1e14324eec79d078927361f28f748d3b0f9434e49878df23b4a0d2c5c3034914361cb83990736105c1e88ddf08b641bc232850c8fc7102c569469d823e3dd424e80ea8b533ae40748e50890b03ac27a8e1087e33d4c01486ec811713741f2899c805b022c713808b005a28b42348443147606841b585970082121471582770d3a1e9455b8987088e1d343f1848b201a42441cb82070b520fc242dc74d0de226b2387cde30b46377a386cf1b0b463c7a118c02713b9043e2d18e2c805b022c713811f01d6022c505859708e200b47118a8b1b6238a42d282311c26007c3868d2c805b28ec0458a0b04ee11c41f28977139a1c3c087802d03ae216c6964a3b8116166c7034a27893a38b250ac33d0db91ec601386ee846300047b787b0835708c4057408b8356166c04589f38b4a)) (q (ReplayFast.packedGroup 6 0x29aa5f3c4cb078a0f1c20482a295cb13fc28185a0951f15fc6528bf9099606540cb8145059e2a3c656457f8996066c0ca819706b20d4402e81450afe0b84654850301723294234809d07ba267203ec19b032e1fcc03e809495c70f743b849a786b20d4427e804505be269c2bf4a5380c215fa523c59b14a5275605c809c934f0d641a8806505bd0e0e1c1846092e3067c7d1496d83ba3d92171c2e30f6611624b0c41b0d2125761d48fd88fbf132c5f245a185c606540cb835906a21f7c170806502890b8e2b982e287030fac11583808547066c0ca82a30b4225740388965015225b24aec19b032a065c4ae80a912b516860ca819700de028c03689c68547088c03689d48447066c0cb897100e2258205cc223148e168424e8399072e2fac2b98585083641dc05c82a28b43088c5f5819d08b2269c1ac8363044225d42d0850c949b2fb403089f6948f088c5f5835f06a2293251ec11117ad28de37f86e293ef2fb42bf87de93ab06540cb89f701422752111c19b032a0d641b183510442088c02d8a3c8447088c1038c23046232524d3c35906c6088402e8a368fbf15cc1ac857b06a20b84282804488b315cc1ac857b06a211622bfc195032e0d641a8857e8447088c1b183510476066c0ca835904421f7c02d80bc8fbf169460942238ae6161404f841b04460d641b18399093a1f7c1108507801215cc2bd805d0a0d1f7e2b98585013e106c1ca82a386b20d8c1d48a370441088e2c2908906a215cc365822f0b0a027c20d836304760d7c0ca81990546088c4d38a4715c603fc61a422386be0d44151819b032a102c3ef8ce104462b92520c19b032e002452045078a0e2f9a3f4c7e904012fc60fd85ba97db15cc2bd850b13f52a2e0f7805088b30b7c54543cf80462caa0d8c35906c601f4110408fa12e113a03ecbeb036201f41b58a37079e023c103845917d927ee4fd804488b3067422c4bed833a2fb400785a9191e08c460e4bed833606541b18351147906c603e836b146e133c0d88bec88b3003c01684590b290f3e1ac8351079e170c170804497db41dc5f5c35906c608725f3c5810ae606541ac858506a2011414382de88b30d641a880e908b22f9616f804497c70b2408e4be18a5a120a5efc5990b792f6e2aa84a097ab074c12e81d4978f12f4261845e97870b5c724412f8b3604ba5e0c4b70a5e044a5dfc05d00be142a40ac34b04fd1afe3d986ca8bdb17b440a86be977b15741cc4bb9976a2ee40074bbb833e0a6a5dcc83d03fa20fa5dac845001d2ece132821a975b22140074bab860a0b7a4dfc085137d2ea6819865e974f0c2c13f4b918a62120a593c59b164d1f5e23b8b908bd71f5c11685ea8c4f0aec3134ba5974a2e9c26e84df1e692e9e79d84e11e5d2e9673c8e7509b639ca5cfcb9f1ca6393426d8e4a973f3acc27084df1d551e563ca8ef31cb2138477147958f2a137c26d8e568f2b1e547304b8f8d762e3a5cec5270792142a5cccb991db211ac76f4b9988e211a47784b9589422e4e25c8394941302f450480c0972317e42304b8f896e15c25c5c525089a264a5c3c525096e15340894b6d96da0e325c2c4390b6d2e0e2c68431170310cc2db4b7f88d222fa5bec3e707892dee2de8b798b6e09ac7f24b7785760b043124b7580f60b84198814696e70c0413f4b718aae1a525b6c38f048211825b5c54f02252d9e2aa841a96cb163416182c70b791bf61c6838b096e1bf25afc19d00812d6e1d68b57a01216da5aac3f907152d46115822f1ddd2d3e46e88b10b9223825a6c19f001d2ca67dc8b288b5b119c2d649ef80ba27ba567c5ff159d0136034804c95df10c45774aab95561b324afc05f12bd063636a818c8af3170c2bc4a258b2e2892587c597161d093620f824c89cf005427345618bf2158255ac06515692d260088f76968f16946934b43815e132c59fc2cf167b05a40a74b3b8996053a59cc591149d2cde1da85bc966b10f48444b3195722cc201ec59b00792cce2348446966326d432583b503de15542de84bb09412cb60cf85c30efd2cae7b1901e964f07d400981bc964b155432b4b23882e0e52527c063149d28962fa8a24956b170c55a4b218dd6277a58ec18f032203da58dc4b70ca92c5e14c823703a9160e26d8582962b16f4588c26b0be5160e2c18b88961f17d43308622961b16947694b0b8b463652584c5a31d2d2c1e2d28dc896073c842e18f068cb3119c32c4b018aae1b124c3c5f5130d16a62d48afc95ff2a047674ab78b4635422d4c141005a001478d8ab70dde16940108ecd0b52352a57ec1411c4d2be62d28f1a95ef0cfc365463d8c56189435d863c95cf3afc2d18ebc95af1a2c349833305bd2b567ed8f88955f10541cc4aa38b4a3d322d6c7ad0b590b9e0b582e69517141c0224a85800a426a529c1e90375293614f8d86947317d45734a298f5629c2096c16b0259289e2338a4886df0f9c1b74a0b89b6273637790150f3a2eb231bc3e7041a18da4c2c467130919ee2f1867a930f1984518485b8b4a3d12310c01f14990b8e1a8857b06b20b8c310480f89b62a323cac4dd1dd51a7623486599546136c20487948c7b130424043f184ca203a0a0c14107e200b4006869d0cb2069431e898710b52726116818a930f168c2d28ed31c2612745798af690b73b3c4e48e288c7b261c2d189cd0cb2) (ReplayFast.packedGroup 6 0xea414a4045808a122c22b4045808a01dc0cd84cf0332139c04782a3143e4054654408d89ce023a022c3850546066c0ca8197008a018404682870dde1e7405f8409202a0f1c66b42878546018403b8c35033606540cc8021017e10242738bd908962f5a022c385008a305a085c49d1fa101160cc80770336139c04780b905460a1c16780450216140400c85070fe50a1e377879d0546066c0ca836301d214041438351078e3e6c052896a850f30d451e828686c730d4371871f079204440848351202a335a1a8c6ef0f3a27741e3410b986a066403b819b09ce023c37186ff0dde1e7405c82a306c60d44022850107920444085828b202a335c6008be7019208e47a78038879340545ec4385949a01dc2b9858512c10a1e15185810ae6066c0ca81970b0a0664143899712b226940358bfe86bf00545a943598bfe116a151c2a300ee16042b9835906a20d7c003801905be011450683a91faa128426b845509fa3e8c03b85850af616247f6435f86b20d445f282a300ee3f5426b895c854701dc2cc82a285c720a40e1882485470b8c151835f06a20e1414d85fd0ae60d4424e8657134e1b22171c07707920b8c0038c9287930d6403b82a306a20b7c02283c90d210a8e151845888af3f5403b4383800a0e0a1c2c077033e01f417142a380ee01f624e8fd480ef01f4151806500ee06540cb8385028e0f241ca839b00fa133c03b8195032e0a8c0328147079226d40478ae319410e1603e82a3143e115a151c2a300fa01dc1ac835105be0e541e48044854701f403b84cf19420f741cd83b5011e1dc207ac9c3175e0432061c1111f4a1c6c07a408f943a30d203ec5850af6100403bcca1011e30d41ac835100ee2ad403e80c305460b7c02284cb02510a8e0478077134e023c03b8ab5186a030c012807d06be0d641b1835118aa1bbc3d68b33186a0094371870709160e5c1cc8c5d073610241178a7f0ee201bc05640c393ee01da03ec08f00ee01f44e38c3506be0d641b1835120de1eb406184cb09fa29c460140c3808a0b3c3f8407d80ee066c0cb835906c6027402f807d043901de0cd8197070a01dc06189d517dd030e03b858106be066c0cb83590af60d8c1a880b9013a2ffc0618c030902288c6028c35032a06641f28a77136603f453640c3986a066c0cb809d011e065404690a300c211945f48025211a301203bc07707ce0fb466c4077870a023c61a819b032a01dc05c82a30b0e03f437786e50f3a3d643ef8c530786102462c857f01851f7e0ca819700c202343ef85a9151e051a3efca3508120f0c66b45878fbe2592151c197033225544ca407780ee02e461a80250dca3d64000870105463364108820120fe02844b242a3817230d401286ef0f3a0f0c1e2840909960a8c0228227059e3e6a2bfc211171901de03b8c1b186a02e42bf80290042304c5e4858712aa304407e820d12c925560cd8199134601ac4aa457f8dde1e741e284cb183e011410882cf0afd01de61a8195032e06644e9899501fa0004380807712a3084460f47df833606540cb87df13a601ac4b447df833606540cb807100de256a1c2c38512a202e40cb87df19b2054c1f6821113d51f7e377879d023e0d641a887df16f925460cd8197017202745fc43858336065c05c809d12a228fc5fc82cf032a065c1f38385186a0084106821114a629045ee4a53986a00a46484a418b0e31d24a8c19b032e02e404e8c35004200a40cc8bff17ae32342c38c6f041a259407e8950947f066c0cb80b9013a30d40108029147e2fd45e683e70afe0834634812f802604ba51fc19b147e047c0ca835906a2290405e80bf044e10243ef8f94948302e40018a470336065c05c809d186a00845208bc517960f9c106857e9483000c0cd8199151528fe61a8025183e30d40128021179200a4609858718220ecc60d4a1d804200945e449c7899e2fa24bdc4e114b525464bd895092cb066c0ca8197147e271c036896493eb30d401289dd81523e6a2bfcc35032a066410189a3147e15fc3ad497f8336065c4bf8abd00d628724c8c20d20c22a724bdc1970332264403689a28fe330d401285a18dd61d6c102822f181104a60a9802502d604a22bfc0fd0dd5114e2048f7883632ca4372408f994206c465c845306b20d4417080450b020d7c2bd8283091211c43f8808f14d615fc65283e717f1023e0d885810af612241ac835f0506328465c84710fe2330c1a882e1189a023c16b897a88a706c41ac835105c20114520845701d2114c6508cb919862fe4626847105ae25ec5a541b18362168422bc9f5194106c61ac835105c201142658c350ae606540cb857b08ae28340a28a6b14a62efc5fc8ca1194a305c1f3906f13b9023e5f68c350336065c6508cc317f2313402f809d0362081c0478bd0941b2fb41ac835105c201142658c351986313416b8a5b13ef133c60b445788ae00b46504457801227dc1ac835105c2011422b800d0bf216541e8839892f7066c0cb897b00da283254cc75b0f9201e42ebc5d70ba1287e0748a1e92e7083410041b1802206c44b94a6b832a065c0328ae5028d287e0ca819714d51fc60cb819916321fc450f41b183621fca03ec01700f929ae27f8065028d2006234880093eb16a465449738336065c00880948547066c0ca8197054625cc5358a9900d627d2535c0a1014a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5342c98225051e16345af8623058e180c1f885750ad614440ce853d10161ce40ac80ef04fe0d2c3ca891310a204847df888d030e1e3c003800b13b11e560068007001604941b28bb48bd312d429386fd044a0fc446387950bd11d8e3b1853c8db7003400586da8f2b089425a8593051e16345af8623058e16440ce8b73154917a6006800b0bd222dc36dc30116e917a6461885f001a002c16781250cea053473844b58dfa08941f8828f0aee001c2c6838f0a7217a436d88bb118e217c45b84b500da208c3ca85c70e3e23123cac7951df60f9c7908f0705ae13c4734479589de1e543efcefb07ce3c1a3cac3ed07d63bda25ac3f1044a1b6c46386fd1176001c005809b0aee12d46c7478f9b2e1dc616b8d6a8e9306741078d7707ca35e236dc3f1000e002c37e809b033a1b6c6c7820d1d291b6e37e800700160fc404d8211033a1b6a38fc26d0be51c5e0ce8d8f041a3b022f4c301044a0a3c0ce85930b1a17a45af46fd8b260894147858d16be188c16386fb833a2e9a36dc20f1ae9160e0ce85831c9d19f60ce8e7f041e394a313c1251cd908960ce80410a5214cc1478537061a0fc40ce86190d4a089413f4583841a083c6b842ef809e3f92112c00b0b220f642c9800d08c20d3416182c505760b840a6822510a224b40778870844b001c005809b033e06745cf87950b06217c43a885d106e219443386d3049e077418c82ef008e0a4411245838b1a001c1c78ba50b06189c33e80ef109119f603880ef1079189e45f80711239160e313890f024a35c46b68d6f0b0635ca313c00d000e002c0778469176a04946b7461b80d601b445d43f1833a2d7c30d85330a6e0fc230dc309051e164c2c6819d0bd3188c163827e8b4316342dd4587833a087a147c19d0b42161c034821f051d161e2f485310a5a06742c383f187e2087a2f4c5310a5a363c1f8c0070016067404a83f1013516862bb856b033a0a54020428f851e14c442f852d117601b441185870a4a230c003800b013600340cf85a107ce0f0476d88bd0f1e22c41158de9016a21f40a381231ced16862c8800b0d763c1c2c3c28f0a5e231c29688bb0aee12d62e388c50bc217ca147c19d051e010217dcea307ce3ab2147c5910a5e14b4003800b0a62026c29286bb08ca09bc0068477096a0a3c1808b6f029a0bec0ce8d8f00e2247c1068b9e85f7002c006814d033a21c443b8867173e19d46d687491cfd0a3e25a861b0c0614bc2988511033e067413f82a705860b1415d82fb10ee21d442e883710ca1b4417e86a3049e0644403880d0efa1efc28f828f1d990bee0ce827f05760b0c25a861b0c0614bc2968007001614c404d85250a220bec2c38d8f00e2247c2f489208b0f067c49188ad121201c40e38d84896b186c2c386030a5e14b4003800b0a62026c288819d0b420bec3138923129201c433e830104fe0d3415382c505be215c08f84b5144119f6292852f128214b449184770a62164400586bb001a2dbc0a68915174a04941f28d6c8c4f14b429785310b420bec23b861b0c061644003800b0136149435d8511001a06742e6891f124217a41808b6f029a24345cf8675024a084c6b945e9833a09fc1a682a7058a212425a81570cde19d4170890c8bc3067412c45a190ee173443545878aee15ac2c980070b1a0a541c785330c4516161988f548b030d5c1ae82828aff0e6454a854f022515ee0a3830505c115e629b8313200915ce69b82771a9d0df61be8459072d15c621783b7876e0e2a2b3c555071610bc23d450788be263c23144e7804e08ac38544d78b86293a267c4cb08b9011622f804516d911ee02286fc88b301145e04457808a2e3a22ac0450ae1112e0228b86880b011431343f5808a2aa201ec04500790f2602289ee878f01142f44385808a2b3a1b1c04515890d46022898285bb011455542bf808a257a156c0450af10a8e02283f4852b011423d4287808a159a10bc045042d0a1602289a8848301141204243808a1782111c045055907fe02282dc834f01140d341b5808a0a120cdc0450485052e022814a833301140ff4197808a402a0cac0450369044e02281128133011404c4107808a0e642a78a9508be187c33e40b98f021bec15f908a811f01840be90a0811b00447f84077808a1494240849d152a2dac1cc404580ee065c0cd80450e2e0a8c02e80190172024a022c2a3008a15ec047858500ca1012022c08f07ba0a8c61a819b032a065c02284cb02920b3c0838021011a02fc05e8409044e145c0cd80770332139c7c98bd6820f023c2c2857b080a06540cb82a3008a132c0a482cf020e066c0ca85170dd61d6c10189510dd61d6c7cd8203045e084467941078546088c030808d020e2fa2111cc35054601dc0cd8195032e066402284cb09ce05245e282cf00423e6c0838227137900e60eb8038820f06540cb82a3008a132c0a482cf0b41023e14a8045099606540cb82a302920b3c0cc80770336139c047808d186a088c5e281111f4a1b8c7cd87210dfe089c1158bf503aa074414581d70db6041a111c295008a132c14380b9032a065c1518149059e023c2b985850b0e27d420d8222852b023c60b428785462ad44fd408d80ee066c0cc808c811f0a8c0308195032e0a1c04781468447065c4bf822300de01b44f6428789960112047c2a301d2001403b85810af6) (ReplayFast.packedGroup 6 0x25413180491fc90b4e6c7820d0fbe15920edc06d0242144443182d303b621dc2d885b310ea21a425882b30f82181c5d442d38242218c0ed887705f221cc03685110016164418b86bb0a5a149443582d310e210941a5835706aa3f94213831d0fa640c4350867510ce1f7c181853c863b067c3da823b10c10c5e2c9858d0c5627fa169c87310d61094090886303b621dc17c806d0a22164c003858d033e002c2c889ff0c0618ac31286a30a4a0b2c40482d30d261a2c19982430132026c42f825d041a21842f58d8485a714942a1849083b704844318593001a001c2c6800b0b2214a4297853308c20f64438886d071e076c4ff86a90a8605345d284691e2101b6090800d001606740368529019a218c42e81db03460abc42f83110a86053443382ed05a60894439818d103a08a6132821c844b0c440ecc19d04ce0872066c52f024215d40ec88ef019a0d7407781191081076629481db03b20c1c2a141d9801a076c294800b029a07620edc6a513fd076629780f31e4239a40c7c2d7121d03362c680070a5e14cc1c78121001a1644005852907b2164c23088ef11e603340a688e7024a063c5d284691ccd063e3528e7d08e239da066c1210a5e23bc003800d0b2614a423085330016067418385430d4a087404d88b3041a36ac2358da280db0484288800d000e002c2c88225063a1aec2968525062e0b3c03688f910c6226447588f305fe063c0ec81db03ba12d4114807b0a86047c0a3830302d2026c459820d1b3e05641e0873709ce23b437b80cd1ac602d44134229824223e436885110b26067c2c8866f0d161a84199880d0efa08a411d88ca896b0484431834f06ae150c147c2df023e0a3a036c317063a149429682250a2212d40ec81db03461364463885f11761b4417c818f0bd20ccc2c183570a860b7c337811f0d42202c40687390efa0564114806d1162097c41145e99186231c2c9859111921a2c3388f208b070be42bb8333033e17cc11d88c511621094116871289b3164c003800b0b220c0c2c3854300d20254337868b04ca0ccc16f811f0a22067c26c88770da20be4350903104762184116822919623fa226cc18f05ee056439c8fb5101613640cf823b11c208b41148cb51fd112d62c98591115a217417c84b50a7a0c0c2a1866f0d161a84199880b05be1ce408f81588a8700340058b748a7b001c005809b1b1d12d6034820d0b0e225218bc31d0a4a08942c9800d00161644349814d062e22b442e889d094a229a18bc00b001a14940a685910b261a4c2968121000e0c5c04d84b50346231c42f88b7094a230a25ac8b307e308346c743178a4a07640ed8317001600340a685910b261a4c35d812107e223e443b8915128209dc0928e651ce2189c26d84771ccd0fc6005800d0a4a053409085110922063c17f83f111ce23cc252c1250cea39c21f8c6d103b6076413b86a3101a1df411482d307e2233a169c2d305aa39c2248c00b001a14940a685910d760484431886710e209dc33a8f0f1ce23cac26e84771e310c5e2c885930d26048428883170b0e01a424886d1094a218c433887105f209dc33a8cc116d21a8a252c6d1024214440c782ff1fd240c47da86a309b2056413b82d711cd1246005800d029a048428888f910ee24544a082f7031e04946278fcd02b10c76248812104ee23e418e8862892304842c9858d0c563c721f8c19f07d3096c11d431d91de181407788f706ca210217ec20d1b090a3e09088eb11f20bfc288866f07d21364459880b0b0e1ce40348158844b067c76641218dfa003400584b50a4e16445af8121154a0c0411285930d160ccc16f8147051e15ac5878af6824317a425a85270dfa15ac36d82fd063a12941f884910a8619d44388583024214f44464583896a149c37e82fd0016003436d814d0bd201a42c145438dfa12d429385e90db60bf418e84a507e201a4005800d029a15ac43385430b0708442c1454392260034003800b024614f45d643f1801600340a688791286245c092867507e1129618e86fd096a149c36d84910ce619c448944918bd20bf40ce820d1d390fc60ce83f0863b0bf4005800d0dfa12d429386db029a17a4112819d10ee24544a08125063a253433b83f1841a394a18ec225051e24cc25a85271282002c00686fd0db605342c98353122a21dc0928e67088a24f42c68b5f0c460b1c2b5819d0c8a205436342fd8016003437e84b50a4e1b6c0a6859306a60894147858d16be188c2ba856b05fa21dc499891512820494733831d088a19dc49e894d0c8a128217ec6fd096a149c36d828f07e20bf4487892d024a19d418e43f18016003437e84b50a4e1b6c0a685e90b260d4c0ce886710e219d43c783fb173e083c790431d8016003437e84b50a4e1b6c0a6867d0bd10bf62f482fd096a149c2c98225051e16345af8623058e15ac288819d07e21e5413f834b092219d4339888d12860c7409086c702b219143238731126e240c5a08547020a05d2248c19d0b260894147858d16be188c16383f10f2a09fc1a585e905fa1bf425a85270db615ac2888913110a19c42a18123122e056436387310c5e191432387af122223ec2228105094a12423cac3f1096a149c2b587950cea19cc29e89428f2b1bf425a85270db615ac4898671122e14f619f86c887e317a417e800b001a1bf425a85270db6)) (q (ReplayFast.packedGroup 6 0x5742c9858d0c5609cc0248511033a109c212806914ea0b4c499886d05f20f0429c816107f6063c248811f02b21cdc3b081d90a860c0c45f82db125e1724129821485b715d42c981210b1a18ac0ce8049084e05742128a7505a609cc499860712620f040b0853907f6063c0ec854306aa0c0c45f82f90a2221b40348491023e056439a874f0b6216bc4518919055e093c0f0802b006e3efc42641d984e6067402484270242001c0ae85930b1a18ac2128a7505a624cc17c851110da01a4248811f02b21ce440583c102c214e41fd818f08fa002c33782db0d42129449781d9012609b45d044a580d206742e488bf01120874417825b0a4208ac46b44918092109c0ae827307820584212853907f6063c090847d033a164c2c6862b14ea0b4c4998577033e16445cf868b06660b7c1ab8303117e17cc11d892f11ae17241168ebc878304840ce8049084e164c2c6862b084a29d41698527123a124448784b5078213bc25244b5833a012421381210b261634315842514ea0b4c293891d09e212960ce8e911d2a0f947474491800e002c212815d0a4e099404d447d8092067c0ce8e82884f09cc0248593001a118427684eb00f60f0448a860b121d0f060ce83c0884b057421284770092067410f88bf04223a52212c2730c1603cc43b41619282182c496415d8b1a0124003819d0a6a0e3c7478593001a14ac230858d000e14d41c781210c5601240ce842705a6247449683e708ee1644005852b0a6a0f640248593033a05840ae842488ef01240ce8d74884f1644005852b0a6a0f641ffc049033a3a42139c273009204842c9800d000e16340058591033a14cc294852f0a6e0e3c1ec88f308c223bc16986a50d522e7c2a1814c84e701240908593001a001c2c6819d04e618ac47783ff0a6a14ac1c7846105a5109656b8b9e87ff09cc090886311de164c2c6862b11f203bc4208049024206741ff82cd11ee181474c43ff8aea04621e0cbc3051d0b4e54f8ea108e23ada147c19d1d3909ce09085250a6209cc09088f9024214c4431852d11d60124003800b033a0994459809b0b9a01c46bd4265800e002c0ce821f06060a3a0c7c593001a002c2c8819d029a1a4c5cf40498092067413282d3031e14cc29785370452087c10783c085a7099402481210b2616340ce82d30a6614b431588ef041e22cc10f83fb07fe3bdc2388f0a85a70124090819d05a608a410f820f11650b4e09088eb0092001c2c6800b033a23e42e385cd11ea22cc133821f043a0d54187830310c6025413985251fd623bc0ce81211166087c2ba819f01de21047df80d5009623a41b68ec70462375a132c265009204842c9800d0b1a067c0ce820f1166087c16983dd0a4e0d4c29985350a5a02241ff82730c5623bc16783031732080c7e0821d0eb61d4c204825b0f361f147b388cb1fbe08ac6ef42d3833a087c0908593000e1634475822907ca23e42e388f504ce0874187830304e614947f5862b11de3bfc23586991df213ac781427391ce218c47c8593001a002c2c888f3029a1a4c25242658092001c2c6827304ca0b4c10785651fba0e3c23e82771b250b4e10983eb0ac9099613980490b260034003800b0b220674114842504ee1194292853101360254132821d06060534349842708fa11dc2c985910d26124473182d31ce1124618e8f0301163c62213ce6d1e560c76270831c8453001c005819d0a6e026c04a831104511096139858d000e0e3c02481210b26003431582771dfe0f9448e846901e63c54435852b08c109ce02481210a22164c006858d033e06741ee83530a6614d4296862b04e609dc78a8ed1041e08c41e0821f00d202241ff8eff08d2022c4e5882f0a4221b21e0c8bf01e6217a0c7c277009204842ba856b0b2600342c6819d031e14b41a9862b1e2a3c2c10783f705463bfc10f8b7e831f09dc09085770ad6164c00680070b1a002c2c8819d0782109404a809b04ca0874181818f0c560a5423b863d0a4a3c14349814d1e1e399426f831d85ae244a0c7c2770b1a002c2c88f0b0d763e3c18e83d91dfe3cac27484f11e2a39b4234818e884b04842c9858d0b2214c4295862b02de3c2a1e0c277009204842bb856b0b2616340058591078218ac14a84770c7a3bdc6c5820f07da15921e0c049000e163400585911e16364c10786bb0aca0e3c1f68efe863b15d42b5800b0b220a8c27783d885a7083c1f28b891246247c3c1867520bd0a3e114809483b73b1c066c5a51df9012602485930a62163409085370c5627fc02485350a56164c298800d08c21634003838f024214dc31588ef00db01b423489d680db3cdc2358f3e809304840ce806d03b60334169828f11de0f04131821f043a0c0c18e852700910f0609082d3051e23bc00685930b1a076c066862b11f201b4459820d07820d4c2128f491b5611a453a8f3e884b23bc003858d0c0a23dc2da838d08e211ac79b43c1800e1634005838f013636642388daa851f076c066812105a614b4292831d051e22cc106853c863b23cc47c8593001a002c2c888e70d26053409286751cfd0a3e2c985910606150c3458333051d0126024831781de2102169c0070242076c066806d0aee15ac2c9858d033e002c2c8831713fe1aec2968625052a0b2c169809b012a081c1318fe501aa3b341188ddc80930b24003800b0136) (ReplayFast.packedGroup 6 0x17361a58357047d096e7f9825b069608fa2e3c3ab0729151e2a7841a82ab102c0aa453d867a1b1a289c4750a6e0e44289453787120e1c002858b08c1144e22d845d0b1638221c7c3d307aa1624001838e859716647c28a5505963ebc7ea45118972044a26cc599070d12d631986bc895b185c33643fb895a0fea252c331031111fe2af818488fb14b421b811286ef14b41bb8437022612644c944278c8a3eba166cb511b9d0956180832f013107862c48fce822b3e3c225851280630b04166811503c2109c2b7856d0aba156c2aa825508fe164c32b8031020220e4082884e806311f4252803110b2151c42744a5906a151c418447d805601241ae847c88ff00ac024835d108600c4414847d86c6039212ac4270ada19a416081e10ab6164c2aa8657001a153c23182cd0aba04540248007059612d40288057077612942d7847f04aa210c481890b1202233448288ff0202176c2228e4084ab164c32b8255038611f447188d90202151a25ac19f096a13461278d3e896b210c0808d2c89531314218811288ef160c089442783c201242c682cb0cd6171c08942e38a6e14f440d41e1895219a4003819d05960b1c16082cd0cca13640f085af00ae093c2b988e4849f12d469641e185c60b3416082c7059619a408a84a909b20a9c1aa835d069a078210dc257049e23120f0c049033e067411d847d09a211dc0e188dd04ae107c10d81e10e9e1f542f786b1043a2d3a10dc1c31196067428881a3043603b42134477833a239448288cd04ae09343ee875103c2068c45a821b01da11da26cc4a9000e0b2c166881709b115ee46a89270bb624a22b2c00d000e002c5dc42558092067c23f8b99109a24d446b8255125513660cf8d3e85c712a4003819f05960b340288d3f0aca0b8a25ac2911aa10b8e08a82c11ea20b8c16081151ea2134416682cb000e01442548669058e12d446680a51a3912d60ce85730969134647e81c311a911f623e88428953418c08a804905960b04166866b0226136426888431096206c01a88470b5e214c2b28f5108fa12a22b2c19f00160d741a6853984760302254c19f1ea212a42ee80a51ba5134683180490cd6044c26c8115033e0b0416680310a6e20a441685af10660e642ab855909a220d440f8f510bb203fc25481c31c3513be24f839889b30d74831802b01ca0e64268c19f00160d741a684d8896b209c476819f0016232c06081c3014a346a254c83f0062209208ac049000e067c16582c1059a0d741a684b50cca159445081150ade15ec142823b0d96225c45785e31a9904561658565114219943348539096a0b3441d8191058e2264160889b0092002c2c882a7022614ec2e685af11521b5420f85e9114a13bc2548e2d022a18fc3918727115e2d043db85510abe0f6c453887b1c46134419181748bd322a4450883b1136155c2ac88af10f6176407f8e288b9b001c0ce80570ae5159629c82cb0b1a0b0416685c70ac914e625a82cb000e0b0416684bb098a015c29c45c78862160e21985ba8a7320ec2778d2c896b0b2c166883b096a16341d685bb113e110429c457b8ade20ec44d834d114a13bc716863f0d9622ba25ac66b05960b341608565073219ac16582cd058215944508049022620ec44d835d069a15642ab887b115e03fc25a889f0b5e22a42ec8e28896b00ac2c6819f00160e6c01985bb104212d44c645658092044c2c98197164a20ec44d80490226065c2ae8555115e040445285478c7e38b229ec035108d14e601988208a6f00c401b882a8a57155c34544af895e12cc48c431790c60c5c4774511912e068c45844ef9136040c45241018202240407f888a82030404081888289cf03c4076886c89b3156425ac23b0189129605b8f5089230d3411d447d9076070c41f4477916a021443244279162021443044258a8e152c49f43fb8c120acc32d42db85b608521ecc19f05410b6e16d85550aba15bc024856d032e153c204819f00520a841ec84251bc60fec167823d0e16236408288cc884b08ac1168dfe87b30b6c024856d06c50b6e1cc83d9033e002c2a685590aae02fc062825f05b60fee2c9800d0016164434a814f07f50ffe006800b00f60cbc2bd43d9833e08f41ec43fb9e5a0c7473743d99bc608ac46a840b1e490f060cf823c85b70cbc11d42c58c9a1b02139c593001a09ca147c3ad022509ce25f84b908bd08a62c9800d09320e642a78462842b067c70e85a51c8d0766106909281e703cc0788836831f2524499860911f105862c9858d033a01041628a5882bb163421b8b848243098c7f24071860e0b82024c1610092067474a815d0242164400580710d7614b4024819d042222ec1f58e9082c3001c00580710a5a14c40ae812102c10576038852502ba063c18e80710b22002c35d83fe831f01c429285930b2214bc3498049051d057600680710a4a002c298814d00920674724412180e214c4296826480e301242c9800d000e16340ce81210a6614a41c7846102ba0b4c03888bf0452087a038c1210a660674024858d000e0e3c00685370b2614a4230815d05a62474436800b040e01c40b0c09b08ed05762c9800d024214a42308591001614cc1ec858d000e0e3c29b8049033a1a9435482290a86087c0a68b9f10e2247c461891300e21d243b88716824301240ce8593024216343158e990242))) (q (q (ReplayFast.packedGroup 6 0x1a0417f860710ad2126019881d01da209a41cc84310ca03b44724835833a34dc1068d109043001c029819d113e20ec410885d006601ac10f889480d701ac6884833902e163450c482f902e15fa415c33f0685208e0cf8da9103f16946c2468580de1d2434242ff90ae0bfc41b481782c2156402484b9051d14e60b085590092067c0058639066e0a4c40b814b0972044c21f8538902f05840cf82a1066e0a6c15e88158c922022409c0490d6120362098394901716345bc4773805600dc0198899104e09a47f24161952a01240b084e78ee6044a0c9c837107a01ac40d41918326064440d4161977a058218bc1670207139c18b40f38b261954079810309ce2102081c80b020638b2079c92b01e623c2405c8e501e223fa2e4c853107a172442b48098b1a16f2273c0f309ce21323f5c5bb0b26164412182630d1a0c4404c47dd833a0d2c55d47af833a35f41078da88d0704842dd44258b26164409981310d290f6621283d912751096212893f0c6a2402340c00d00161a04341814c8d7b217c45980ed107904162c9859102660412342c19f033a36146bd81dd1a2518ce21b85ba8c37098c2d045218c36148218cc823006620f216cc19f04c208ea082c1310d2502a618c82d8814b2334082887e8147028c43f80a5103d028e05480a31049180e0cf819d1c36383c0ee8d308bd3001c220843d00a915fe2c685b68a3f226c082887a8a33002c05e84350189145628c851510d505860b08049072e0ec42f444c9833e002c11d823d04be02fa261c7dd020220e21bfc4c3033e0dfc6e444c3833e08ac7e5437f845a377a18fc5a51c1d0a36471863311bd058618f828d02c21ebc024819f05420e5c1cc842507b212a41bf84150fba389c71a8e22884b18cc31d890a87b3252c31f8906863f0a343d7893f0b26067c2c8819d0542240431a893b072e0a7401884c50d1612b4325828112563efc47880f1109d0a761cb84c505390a360b084250f5e067c3378ed307b238b408084c3020a0a34427893f0d7a204c3df831f0946132432e893a89871ebc1ec8e2d02c224043ee8397098e0c7a25ac0490c610fee0da8c7882c31ebc44981611112222c0cf82a1110618fc71681011072130c18fc19f1da6012454a839902260b6c20a8f0c853b01242bf41619126222c3d78593001a067c232845f053a058444684450542222c441863f1e2d0a76449888b0f5e164c2c8868d11220c7c018829d110618fc1fd86030c161fac44043fb88ca164c2c6819d1e522dcc315429d833e0a7218fc89108ca222c2c9858d0c46223c30286331e510586006859308ca117c44588930f5e001c0cf800b0cde1a145d6831f1012223c31984b510261efc1fd888102c220e415081010a3e11ac722416188ca0582404c89311161ebc0cf88090c7e0a8444148098f5e0f64716810110720dfe325837e87b31ebc1ec4411833e104411e47af9fc200c42c986570fe63f841cc80490b26164434a854f0f5d201e0ee8dd28fe70cb45dd45dd827a2eaa2bdc57b193e178c2ee89468fd706743f547f1867a0cbc34647e18aae29a214ec32d05391f760b4848b0202041442147d58a4e153408947cd8f9a255c4a780a912a51f4e1088bb68f8b12741c947378e6e13dc089429989ba2a3214bc299052e02623e0cd5f042237120b6c67f02d91ede0028699072d1ed624e84150f5f12a41cb47958f0e1eac4c2479389be2b544bc478f8fee0fac06487930e0241fa02dc05b01aa28223bec4ff00ca1f841ea858f082a103c23084630c4e12dc29881128e4f0ea43934771817e2684060476384260fac5db46198c3238dc2348e428c3311ac2388e32880315b42ba90c28653170418f832b06522912193c53308010a06186828082f30c9c0bc41b98b0206e2163cd9f041e35e2041c04301050a06163861905011af619586bc85ff1d8c17f43fd8482153400c83fd08f50fce1f981128edb19842c480d30b7a09ac0fd4761881e40ea3a7c415081e0fd23a1c6550ca60ccc408473986ba3ebc2c481e104d616f239bc46308c2101624c84750225096612c84048e6b10c421f80be8e630e34069843905291c9e2cc83970ace0e52392c39717b60e521c1c59d08f217e41c38383071900ee51b803a8e4714b40894717882e1a42389c49302251c2e58b8bd501310a0e14f834b050504561cc903b022902ae00f80c901561b8a1c4c00307120f341ca46fd800a1b5624e86c188c61aa622f8399152a153c29283f4836f17f424e81b6891b3c542348efe85b30bb4246876d05b10d4602f8350880b0c0420246a58a9e10bc08946a3898a19b22dcc5bd155a16e234cc55508f519f62cc8571802a192c8038777136a12dc29685550ae2044a33ac6610b2e17d4519839115b919ae33085f515c214bc312466580be0ab232dc4c116350eee2e1872481730eec00a80b9200d19362fe846108be13a424a81128c8f053c0a383050e8508e612e81fb069a08e231ec40b07ce0f0a313c147094a05322f7c3ed042640a222bc58b09fe115c23145eb893a38fa22bc58b0b1213fc032845708c1041e2c5810708c517a61cc8a95032d151627e846088ff0cfc23f44b58a8a12d22a5c04b0235103605a83e082f3152c05485e302f1093620f85dd049a3ea420645238a820c9431a86bd1fae197217fc52305fe05622ecc4bb072d) (ReplayFast.packedGroup 6 0xedc037819f0e92207a11dc06b0092067c005823d04ba08ec19780db02261cd44064251916620f407888be832b06540c7860511ed091e0708052844b11845ca41958c16063a082c105060e036a023c195008e0b4c13b848c808f22fc46b888911fe2134498893505ea091c19186350da6011a0cac88111ca23bc42080ff0c31064e0cf80b7047906460cf819d04ba12440fd4121845a37aa076c0c506fd037e1ca80dd897210fc08940db82c2164c2c8854d16e103661808305020502260b080490b2616442c380dd0112021406c84b9087e03b206cc58701ba036406f80890b1a02140b080490b26164406d85b7097603b6089854d0aae099434a40db8b0e037406c80df010a05840248225020a044c25b84bb097a036a06cc0ed01b204840b3834d05b103662c380dd01da0f0406c8161009216342dd85bd044a12ec082811281db0374076858701ba02140358161009216340058519018a155408984bb0b7a12f425b819f16b2040a0c3c0ef107d03b62c6898d01d9059e2c68167024103762c38161000e163400580dd0ada12ec25e84b900a616f42db8121044a3edc1a68095030e1fb436540dd82c20374112858d009206440a5819d062216ec131821c83230374112806b033e002c05f823d014606442bd8dde8323037411281610b1a155c0c885b70fba0d0a0c8c04902c2155c14740dd8b0e0124003800b033a041408980dd0872258c74540dd8092041408981610b1a1f740c880dd02ba00c41a187ea8323161c08287dd02c2001c005819d012a0c3c10e8263030e0d0c1ad41878b26164434585dd0d1903760b084b901b9060e24b8112827311ec201410582c2164c2c8854d0a5503b609c857e81bb058402485930b2210dc120852b0225028e0518887105a028446a4093801602f40cf819d0c0603740498dc681bb028c3e6888701fe23f2049c8071a4d01ae03580ed02c215640248093022610fc1ca409381da0374049853902c2164c25d81050a0215645ca83e10ca504160b084b9097615f404985590b1a061c1a785f30b6d03b60498161030605842ac806b012610d406e850308350376082806b01da03742068424820b05842ac809301ba0034005862681c3044c25e80e081db024c06e80ed02c200340058559020a189a0b1c46b08e23be2076c0ed01260f82076c59101ba05842ac80490b261a54076811300d6110421f858d02c6066c0b3c0310b6d058e2c68441087e09a42dd40ed80d6024c2c885930d2a0cc40b0873b0ab20124003857d01da038607180e104d20a12076c0dd084a001c04981610b22164c34a83310e7612dc25c85590b1a15f423d800b07b6012407682e901360a140ca810281db15f419340dd812605842ac85930b22061c3cc83310d29024e0b0806b016a2e4c04940db8152040a049c06b02c215640248113087e110406e80db05c501ae04981610ab2012403584bd0226205c2c68b5681270d94035c1610ab2164c2c8819d00d6024c07682810b0a064a049c817000e014c035858d16ca2dea035c06b02c201242c9858d01260c4c0b1842502ce064431486b082cf01ac049831300921ac40b0806b0ab2024c22c8313102e012430b8167000e002c128815d012d09462c682250b6d058e0358579012701ac40b81610ab2164c2c68591020a024c0b18625096a064e415868c82c704140b084b70092164c003858d0b22058c31884890d260ff41c54093800e014c0b080490b2616340cf8591033a18ac802863106ae0d5434681fb032501ae40b800700a605842ac80490b1a002c0ce806b012a024c1288267087208740898355097604842de42518c3609aa09cc0310d0502a62c9858d033a188c020406b833a09440208251102e001c02980a90b1a067403582810b7901ae0b0855900d609442c28817000e014c05485930b1a002c2c8868d0d260cfc2d083430c46112c09c82f7886610e41eb426b800e0bda128c26b04a2001c40b82f780a60b8e2c6819f033a15fc0188bf084d7001c035881702c2156402485930b1a002c2c88103096e044c219843907ae0e2c09c848904d61894353905108fe1a52135c1610b22002c2ac8049096e044c21c843307ae04e42c986170d261a2c198834284a301ac40b81610ab201242c6800b069e061c128826b04c2030421982a9822612ec2de425180d60d5c82881610ab20d3c40b80490b2616442bf83430d1a1ac430b81028327109c40440a9833e067416185e103f501ae40b800700a614e40cf819d015200c4076806b1086206c41b884105520bdc0c98207106a0b8c41d85b103f609744298357107e0c840c681030b92185c409419380d6067410f883c80d7205c05480ed00d6064c35c82510cc200c400380530b1a0bfc112868285ff001c029819d117222cc18c857284a3058425d8031033a12b410f885f01de22fa0c9c1610323156441540ed82c200c42ac819d050209fc35c834b068501ae018800700a603b44748863104e1dcc03540ed800e014c0c88835006603b440e419181da21a2054c817000e014c419882110160b0c054884710d203b447440a9902e20cc410800700a6202c16180a910aa21d407688f6815314e440b800700a619bc08f882f1066208440582a7058609ac1aa82210d7a20e40c886d3096220d4424881b0326210412880a9108a050c428852310b2)) (q (ReplayFast.packedGroup 6 0x149e28682d71cc9148e03580490452142a289c4db09c2399a286c06b033e2ac2279cf2105ae39a223ac5a902823c4222acfd50d22122c20486d882ef00543bb85c707560a942c6802d081e05940bb44418bfa19342798460880b0ccc36443fb8b3a11e42b0814b070d0ce619c86bf0db90e96117822d1b990e361c683a4859b08b416643d38882030216cc06509fe0b641ea43a796a237da1c9c475080a0fec39b850707250e3623983a7071a187c1c343a5874a1d841e982f5082a11521d2c38f0b12163c825847308ea0e5c1d28aaf0225140e0888d5886b306d41ac44f98a4e14b422e43098b020c2411044e7816a014a266c015169913262fe87b5146512d60208314871f0e3c24c849307e6103c1c8840505ea14da1c7d03b0932124c1f9840505ea0e3a1e9c76105ea0f4a08ac115003240da1a9c06305ea044c1ea82a306a603a423e4407802e40da15fc56b0ade15b42a68555057e101a16cc41705b1037e03180df0ee112c62bb857d090612b61d28387085e40ea248d0690fc24152246c49f030512261d4859900dd0e36002802d07190e0e1d4838288fb1dc4073909f069e33321fbc06b0efd0fce1fb83f2825b0b5c4f18759025911de78186b51df9115e24e87e088ab144c089432f8f3a0cba21cc2d7087110f654a84e68873137c3fd441f87da107a091ca65142e048c5b042f589e60bd221bcf03084f0b5c731442585220432210c01f03b1101e08984070a9a0f4a20fd0d100f110365788752880709f404c41539ec6054a160c36705821a8c1cb4401841a0f9c01a897287fb099c3af8b0e806b1d6c3a987050f0e1d1403a8371006a06a21e0c5f70d4e18921dbc38d17c20e2a12fcee109b63b62058c6bb097e044a028c00300ae0144058825f0e650d1e5c483e51625041e016810685f3140409d4107893a041a159c3b707be26243bc87bf20620be432e834705661a8430842f98c1e183417c86a0876f1b44369860c818700841ee8f61056a030c103836d02a200ec063809c875f004481b4377841a2caa1adc6e50dde1e5c197c78921290b7e19785cd05bd0d0e25e87d48633010c21f80e6850f0d3c18c426d8b3e40920a9c1d913362a7209bc3eb02a6284208ac02d000a00241fc8f8f04da045409b877712de0e9420b84150bbe044a08ac02d050e0f4408a402d8b3200b219fc2d702590cc61d38493072d045e1938116863309a45044313863200a41894319863236bc0118d168633009c0128318865700a40138db285ff0bfc869432785921e8a191c3211e321384782432189ba137c7874319803e34aa189c0250042346a188c5a51e710c361078efa805b00b40ed830d005a3882186c59b005a3a3c2cb8a79005a3bec77f8d45041e417217fc74b0f562d1217bc00907322afc3b8412185ee04846e542f7845608bc76e42f589d2044a179c235052e1c2a174c015054a0eac13c8699072909e613c903a85c7165c51c403b804200ea16cc0e90ef90aee26285d885070aec141408f8ade023a0cac46503290b4e25f8376850b166c54242538802094a041c43701050a062cb866a84eb17fc2a2426d80322d52135c54f1739099e2cb8ae084c717f437e42538a4e1a92124c0e908ad091625f847c8477166c286421b8cc217d42cb8623061a2b820c9c6550aae194a01dc111007505de5a9800f00a6017c85b4171841e1d2c3ad81a9035a080c10082af049209d418d876a82c30f94107899d171213343c187891eb21ef43a682030402174c0d481ad06360924179869f055e2da209ac0050e4d034e1c5873101a619842b78b1117bd03b625d811281bb10ec84f40db800e033e0c980528113021c203406b82c201ac25d858d097215f4037cb150b6d01ae035819f019e027c129806f0112110411e80a2811301bc12980cf013e01ac024811301b6022438f80a28113067c135406f84a6033c04f80ed00de022403581610092067c33780dd0226155c11e889710fe235446e857b11c6086c20f813502e10376129856f01b9033e0378161009208ec06741058b1a160a067c0ed011201ac0b0800b019e03742ab80db020a031419784c8820b067c0ce823d116215ec6e3820f1bf90376076806f011201ac0b080490b1a044c319858d0016037439a85ba81bb164400583d70092067c11e903b072a0ebc06e8262819f03b4037808900d60124003858d033e002c2c880cf022611042f4843d087202fc1c583d7047a098a067c0ed011201ac0b0800b033a15bc29d855701b6041485685f3116221fc06288d511c60d3c122826d06560b7c412811f084205dc3a086f7019e01a4133426b865e1872133c7c1041a083c6b14263800e002c04b88971162234c342882481db094c005806b044e03b2129c06f02c2012411dc58d0296155423b406f80d60584005806f044e08ec2aa80ec847701bc113806b0092044c28c837e80df02240b080490016164411d825308aa13e4089806f05ee2372037c0490226002c2c884551162001c13188d50d4a10d44698825012e172c037882284c70124089800b0b22102413283d684a701ac11d887f011222c40b0866f04c615bc29d85550aae2354471832b162223742bd8253083e17b2131c089047601ac024811304c610fc21a839484c71464131907504cb10dc1ca4263904a22c4003858d0016025c469806f0f5e) (ReplayFast.packedGroup 6 0x124c1294057808a003400581450682015a019c497096e128c2be805500561554035834d06ba3d4416186c703f2039409c80cf06fe234441f8033104901562c685550092067c15086490b6e10cc0c1402b808a0034003819f0016067401582a10526192401b829d01b20af40fd8bbb09ce158c02a40d9833e00ac40a82a080ab0d2c4db9018805700ac2c685550092104c08984bb00aa2dea067c19f09a1015e0ad809880ab1554209802b00aa0d2c0248113097a158c0ce827f0092044c25b84bd062d015602485550826044c25e800700ae00ac0fb84b70132036402485550826044c25e800709ce01140069019013e01ac0248591149e1412015c555008a0124006800700160d54146802b0826044c25e84e70ac6436a015c0cf00620154015885510860d342aa806b0092164c2c686c7082621640898635096e213440482c3108218a43048f28805700c42c6802b0b79033e018834d00d6164c2df402b80620d3401582270aaa01ac02485930b1a0b0c2db82410dba044c32984a3096e033c09c824f022208b4714413980920d54035858d0062164c31486ad051a0a9c48388fb11ca242c47f890905da1824339851d02ad033e0cf8aed1c2500de14687f2805700ac01b8b390aaa01ac0248505013f124c1b140378176011400682ef203100ae015806b0092067c01b80cf119a015441f83630826123425d822911be238c31a8e1d0222350a02ac04900a900de024803700ab12f41b1403780561554003858d09ce158c28c81fd0d3212dc0358049000e16340cf8591149e124c09c85050522236c12f8ed6805700dc015828f013e1554022811f00d6001c13488cf11a2015441f84e7096607f443f84bb096e237c46b82b9080a238c501873f0f7e1e2c32f8471073d0a36035831c80ab027c2aa8045023e01ac0248007097a044c0fe8433085e10d40bd81430262237402a882505c2236c43085150592090c175852084d3001c05b805317c6015201bc413019e155403580490b22044c25e82cd149e124c146850505de234441f88cd049e00dc0198897104a09a47f2831d869a0d5417042ef80d602ec1ff42cd8092155408984bb019e0a3c03585930ca628543a188ce819f01ac0cf82a10c922e0c067832d05c20d545dd40cf859a067c14982a10c920a7403583a30aaa012408984a3096e125417780cf033e0a8431788d111be20fc41282b9085600cc31642ef813e011408f806b0092003400580b7016a039c46888e310fe235c80c814500d2021c501850511a60a4439e83bf0846146c3cf83ee859b067c1508649053a18bc03583a3013e011408f800d000e139c02b805320321f6421a844b11be20fc471887f095e0ae4501872d0cb90a762aa80490b1a12f45c08112851f0b3c146c555008a01ac024800d000e067c2c88a4f06c6104c249848d0a0a12f41509019017602d427388d1107e23344128033049d094616482ee8483002c21983d28453156c36241fd8092002c06285190aaa044a080c1010986213a0e6c19f059a0e9a0c8c593001a1b5a0c3c59100160f6c2a68398808b01141bf8b39039902c6128822703fa159448780f111cd01160228229030e02c2022c06b00f6011411480b10092153428488cf039a1044389415d841e0fc2058c229053a01ac03d8045119e08a40e680490b2600341cc854f082214240898273178e033a022c045073201140ae82290a1a01ac0248593001a153c284845f0162238c33988e10322185c3554191808a23640ae850d0b26194414682d71cdd02c60358229039a153c00685930092142422f80b10822044c5e384c1019d011611481cd0a1a01ac0248593001a001c2c6854d0a1211340228427048209ac0a582910822044c5e384bb019f001c2c685bd019e0642120c229030f0734005859107ae09041ca415d84520734286806b0092164c00680070b1a002c2c885510a120a3c2268045084e0c741eb81870a7a1104322815c830f14342c98229009201ac2a88509001a1634003828f089a0114213831d001607342c883d708fe1bcc46b82d71b7a028c21d80e1010e0d0c0c38860863b012403585510a1211341358a1502960a4646988d706da2342147c229009201ac2a8828e8163002c2c8843101610a3e284800d0b261aa2114c06b00f614340e682290b22002c1ed806b0092164c0cf8a4f082a0e5c1bf823d0952236c4678a330cee1b144714229839a002c2c88a910a1a01ac03d8049033e293c2468228839b1434035807b0b2600341478291039a141c2c9800d08c212dc0358049033e04ec1b1822996020dfc11e88e311b619dc46741cd851e0a44114850d0092067c289852b02960734406850a839b14341148513051e0a44024852b0296246c035807b1226148c18e80070b1a067c23d848d0226109c25b892d05420db448185a7039a3c5c3218e6e8a57148c293c0490879148e1478291045214342c9800d033e155423185130832142e1bf823d11b50a4603580490a9e142a114c06b0092149c114850b05210a3e035828f0512148c293c06b051201ec73285270646244a291c049063a0e541cc84b9075a044c24685a705b50a3e291828e848b09141ca428f801a164c2318461096e0124114828f07290c76286806b00f6067c18e8e54852301ac03d800d033e3b24293813b1c460a84786829111f5)))) (q (q (q (ReplayFast.packedGroup 6 0xb841a780e50146024c6db887b113603fc41d4033801a01140058037029e00ac0248033014a044a019c033000d00de024800701c215340764033805613141ca4007808a01240cf800700660cdc14d82bd006e05f408980db01c100de0cf82a10b2618e41f08650806700dc0038033008a04cc070844b020500de02480070066154c089807112de02a2019c00700e2011403580490b2600342c6800b033a00cc0208623006e044c25f804b0db60532025cb650df500de022817f006e033a019c00700e201242c9800d0b1a1894019856d0abe156423183d9019e120c0784033800e00cc19d80490226012c03585930ca6204432a40338b26001c024803300a6044c025865b0205014e2c9855f0ab2064c1ec80548067001c0228131019e001c022813100e216342c986250056012400581130096194c32d83e1018200cc0ce830f010a2eca025c02b01e60e62003c04500d601242c9800d0016001c0a3814f07fe0c141708333065a194c0258055022603cc06c404b8056002c062837f016100ce0ce804100ad001e0ce858d0b2601c4070844b0c4601040038049020215340898033020600ac035819f001616441508293101212543ec804b0a0a031402983d7010e038a019c07101c2112c024854d022604142c685930c460674020803300560114035800b0b22040c09e8119092a14141eb80910ed2015a08ccf290b4e067c7684105833a16342c98623008200cc0cf86531da2169c79441018a9a1442079c02b0b26003425b8224819f0034022800b029e156407040718056012403880e10ab22e4c089407180d6002c0068045019e01c41a2814480e301ac03840b191c6237c31a88cc80ab01540cf80b11da50386015839881b712e440440cf809201ac1a586ae814b15641cc40a1876a013a02ac02b030d013e01583948067065401988ee80970af4405403f869e0d5c170403780d60c041704033832a063c3038930805701ac0248593033e00ac0a5803f054200dc01984a9146500fe024802b0296164c01f86570caa156c254403f805601240a5806b009e00fc2b684c50d8a0f6201fc04f00aa00ac2188049029601ac005819702260f642a7855d032200cc01883ff007e123c26180a50236012c05e81cc807f01240158431032e052c02783d90b5e044c019855d00d6153c1ff803f00aa0284482890b119a176c3258602814300cc2ae806b0a9e0ffc0c8819f0c7e238c4a181c31c3e385c70d84150832136c1d2404f80aa00ac024814b009e12a42ae821506ca130a027c0490056052c027856d0879013e027803f005610c4024814b033e044c2ae80a10202071c70e40a1809200ac218811300660a3408c404f80aa00ac218806b0092002c02780e10226153c2ae81910066036c48183ff11060a3402588cd017a20a406780a1088a37ea070c3bd0055013e01f8055005610c4024814b008a01ac027884301b6044c25f827311fe038426184a7121603c447d80f3120604cc077886481e719dc2228f4a81e30114035814302621b6c07940e1833e067470e8e1103ba34ca06dc0490056052c2ae80d8809f00ac2188049098e046c089828d006500fe01584310092052c070889b0b6a03c41ec8215007e044c2ae803302020a34027811a807f0124015814b01c2226c2da80f107b208544858055120e15b426380db1086130c0c480b5017620a4466824b0b6624142ed842d007d03c6218806b0092156c0cb80db0d8d03860158049029603842ae852681c30154024802b02960114035800d001603842a7855b0066051c18282e1069e03c410a83d90c7e16d445740f18202094428f40e180aa00ac2188049029601ac2548113098e130c10a83d90c761b1c45580db833e06741a6834f01c101560158049029601ac2c980db127e156c254805481c30ef40fd40db809200ac0a5890100d6067c35980db01c2229407883d9095216bc2ae803312720ffc46c81c30bb63b3a078c0490056052c07088a501b6164c3598657120210c4035819f0016041407884c7022600cc2ae828d07fe222c2a588d9106202f40e180a11ba9041649b804500d60034005819d029a1b6c2a188f106060c1c460893d034619c476240e181b60124015814b0d6603842da83d9069203c649b85930d66195c03580f1122219dc79640f1926e15042c986b30cae24041928045023e01ac0cf813102020ffc4458e1d02ea236411682c481c310c4022806b009200340cf800b033a05342a18147051a0d5c2ae81fb077a044a06dc0490056052c35984310a9e12a408983d9098e12fc427892b01b603bc43740db8b261acc32b8045026603660808e2c819f422c47f40b185b63c3202ac6550d89011e106906a805700ac1cb4033808a0034005854f0aba053a015c0490b1a155401582a9020a00ae5f18055005616340038555008a01ac024800d033e002c0ce8033022610cc217843500a608e40b385b7012e00c475d834f06ae062417089b7029d00ce25b84bb0afa00ac0038555033a00cc405805301b6011c2528189069609fc08189bf00af02c42b288d701e2232a023c06b0aaa125c2c684bb0066202c3628049000e00ac2be805301c207dc06d84b700aa159c2c9800d033a015c067834b04fe18a406c864f137e118402340d9896e040a067c04500d60034003800b0132090c18281470136) (ReplayFast.packedGroup 6 0x72c0458ef90116064c01186ef0a1e3c420c9cd5b208e064a0f0c08b032e07dc4da83b50c960c440b6c4130bfe00fc24e81a709d61f5c297821502da078210ac68b0fc21a4a0fbc1cb00e2065c4da80f30812104c10a81a708ca281c0fb87df1b1d08564da8409032e03cc04582099e26363411683e7041a2c7a0e5c071011607042d28f430bfe1b542f3408b80e201540458a5d0cfa13742d28d4d0d22008c229408b94ba03342d2846901163c6a0cec19d0411065e0cb80710096015405880e91bb6065c05885a9000a1c9c6eb419780e2012c02a80b10396009c07486eb0eb6065c78841cb816216a401380050dd61d6c0cb87271df507160ec81c5153907260e581c902df10344b9416982d22cea058c1090162377c6ee822d041e062c3ad87530e8a407c68e867d159a375a058c10900e2012c02a80b102de021c563416f95f2065c10787530de21d1480f816f1a9235142ff832e82df065c3ad89b5011a102456683811b1102c6025866f036e02c410a867d0b4a3c6c0b78d4c842b16946588cb51e363bf47918467019d02c60e0804f0b4a3c6c0588efc83f70f8c15941f787863dc41ba41b78b4e1694792410980e22972025c109009606dc6d8813500521bbc6eb850f1bb906de01386ef0b4a04d477e81a38a1e3c6a084c0710656089410a404b809601c408481a3004617fc0438dd91bae0d6c6ee41a38212012c03881a3038234842ff80871a3e3494189835a8347012c03880870212375c0d18109009617fc6ee835b005236c20d1c109009617fc03881a303ed049e2d38f1e8213049c0258071021206dc043c5ff0b3201f41d4808708f211cc16583930be21f9c34841b7809601c42d380270dca3d640db85a5032e3cf20dbc0270bfe0d6c0fd85971546127409d81b708be15f42a390a483f717fc0e080d91546028424e813b036e117c34384c10ca104262ff80270b4e07ec0b586e90e421b04245849d0a0604220fdc1c11c7e34bc050814f04ee38f20d1c67d0276127437a807708bd049e0258071034626d42048027024d06962d28e28824f08ac0d28f9b024e3de20d1c64b0916127471184251e19012e02581a31bb5012e02581a383f601c46ec81fd034608c40118ba30b4a0ed469342318c8616941f28dfc83f707ec118423980321c9a118c071004e0896375875b032e216a10ac5a51be107f61d48ba283f7009c54b41f98b4a36820fbc5a71be507ae4b683a083bb0774332404b80963c420eec02d020107362e183f6838f00b43db41c3841a29fa0d2c02704561c220cfc97d100901c603889f2833b081c5d88b48833308b40ec41939aba27246ad416f841e0f3a038c19d00be064c0e085c309ae05bc0388313019a1bbc2e185ad033101c61a883b10afa017c3258071097601ba0cec4d7033a067c0118027168d067e0ce85a51b220ddc6a6419d89ae19f40cf819c834716946f5419f804e1b7a0cec1930dde1e243d680cd130a06662e183f70b4a3c8a0cbc22b031505be00c83f9181605bc2cc81990715065624d85ab08b5064e2d28192831f09d436685ff09fa170c09d8499031d064e0c884d71bee012c7a341918b860fdc27e85ff0202039401686cd04ea0afc09d818f892214bc34984570d1502e600a800e80e300b434d405580aa01c472481571c0a39a410780b900d634d482e8e6c80e301c40c78e6500aa1154738418f80e2392402a815701721c9c00c8e671c0a34d46b58093172e083430a8e6c831309dc15a418780422732038ce6f00e239920c1c20d035905b639c87e680ab05b473140538bf6014c330859703d60f0402a416d9cca055c0b68e4882ff08d4582417583de1adc53c83b5136a165c83940118022003a0b8c1ef166d05b61d98e6880e3168c038416782260eb401f415b893a261a0abca7b1ca9053e011896c829708341e7404f8cfa0ea40274007800e101a0a2c0070671045600381148287001c136413d800e0eea09cc007206d0236003808c8263001c1af411b800e3e8208cc007210104160038f5e8207001c5a94101800e069207fc0070f6503ce0038a6681e3001c3c640ed800e403a072c0071f45038e003897481c3001c30940db800e3e5a007c007001d03660038594819f2e243c381708163083c05240a987ca05c43c3879b17120dc42a483c508da11bc20e853f1f59028e107822b0146062a052c3e507fa11941a3902d0d2e09bc51240a39f1a407a050c0070b2e3f4c33085fb093a286c32a86c30cfe2ddc14d409f80061c9a049c3a90b3211e41c1869104d60e1a048c0231399021e25681a6810b174429f824c807f00fc1cb4071814e39ea035c6610bea16647ea805716b60b9424f81eb00aa0a5410d40578d2207448388a5480ab0a5c04c87bb03a9014e0e880d10cc2165c13085b8809f001c2fa866110061db45ef834d057a0b0c0c98653144a05b4364404b841e08c2024c7ed05c5011610d827f04cd00fe04f8394806f006c393403388ca2b7a018c5fd0da900ae27587d6801b001c1d7400b885e1c8a003c0070056418a003c02b0732001c0068045009212f40898559001615340a7828d0239001e015819f033a001c0188033006e00fc4da81fa807f01ac01f4037809e001c05085af00921314089803300560114035800d033e002c1cc84ef0ab215342ab82a107fe051c2bd80c5060a)) (q (ReplayFast.packedGroup 6 0x2bd4087802501ea04761178a13021b0b5c7cd410b83b2362207ac1c31b2d03c621b899e81c3019c0ad802713cd019e0c88066816313f42e185ff21ba041c01682dd04ea0854070818e80cf03c40138067021a052c0ab802514fe08bc16381d91d21019e0788067004e03d4559819501623b9c0e18d8280cf009c018810b001e17fc36080f1004e019c08e90a308ca03c40138025031a35e474f89f91d59063601286eb031a277c7a2418d845e009453f81d9058d03c60ee818d01e106566e6803f1b850636013810882af379c0a08dee82973cc40a08f44821b38c40a08e3881e300c401381dd01e203d40868eb10b4e3a1a086c10d01623b9c5418ee4821b37340588dc281eb382c0588e1481e30774013803101e203d4085cdf10b4637ca07ac0550bfe1b0424c84930916009c08e810d01ea0a2c20481d521520e5416f833d075a042a08ec5eb0b4638ea085c1a7036a11643474097864e0472013c027012e06ac6db409782ae17f4013810b0eae01f40ca40278296025c01385ff077e021c0e2414b8296069404b414b812e055c2d280270dd61d6c793814b1f3239ac074818c8217025c0e4803f02161b3a0d5c5a5012d042e04b81c9007e055c18f83bf02160154013803f02d61b947dc81ab046201f475241ab804e102c0d54231807e17fc01381e10b4a3af20fbce2109ea389a0e4c157077e056e03e815a838b169478d81e11df9065604b85a503ee37aa0c6c6ef0f1201f42fe849d0276117c26584650a4a3de420487c5214a0e6c1d68373022613dc21b4157836e025a071c6ef0f120e5c1cc839b08120dcc7bc8465099d025e0718151077e055c04380971d8d055e7098aff1b92063472a80e91d9e04ec265815482a300f413180f79b0e07a40e883350f8608fa04bc0e30eae0c4c2ff86ef0dca07843ce8fb91c32374477a8241045e29fc2058a3b0c7a396c056820707ba3614063805d002e025a071c0e302ae03dc70383bf01ee3a540ba80870bfe07240f08e8e81ef0efc04380f71c4e0ecc71040f782ea0efc0438195077e021c77d8ddd02ea0efc01286e90c821c6c1f380f700aa1f8c78d40f7a14614040748fd108ca12646a58d8f00ba189c088815101ed06561d989df0dd62e5c0128d1e82af384c07183bf010e17fc0ca83bf01c6021c11881570bfe09040e28dcb15063b720e2c141038a0d6a120cef50fc63742118d0a308ca0714763908d1d9906567448e85032a36fa0ffc5f503fd02e61b580b8828b156c0a2422584ba0a1a105c25713d1021e09a8086809f01ac02740898a6a0222104c59b149500fe0d0803e83ff166c15840d38b2e034a0b3c5f902ce1b04045c493011507e616584890fce0d74336415b893a17f40ad41f79a4e37f40f5c02103c305041ad41cb93023c9a0cad06f02820cba0adca6f152a056c2a381950835053e03e814e8393009454941978cda4194857416781d213b43eb40e381c637047038e9d02963924074803116123a6a071c3bf01c601540c68197039237940e58199139e059a0e5c2d709c21bbc3ff8f790cf63e6a0e4c40b045e1f8c33c8e2e832f377c714814b1e4d06366e48e131daa052e16b897a81c703a40a5803101c606640b381c481c72a040b380e9031a038c57a822f0b4607646ca418d956e06340c98af5045e1004585418d8b462bd47968e2d1e02102c11783b3172e41b44cf8a8d17ee1f3c7dc82d505a219dc06185e5015a09c40c6414b81d200c40a58197033107166e480251c2506660cc8d1d004a34b20ccc01f004236c20cbcecf02cf1f0c3c090350d6d053e7ea86910932249483a841b08660fec165414b8296053c07480e28297052c77e414f9d9e054c6c8414b9d9e0ecc78d4127882640ea066cd8901e63512050c75d018900fe01f8135014200fc0b38029019a3bfc13b87f51df5033601f80710296059c01480010e8a1c6405081410c821f7c78e83dd1b1e11c42b440a1807e04d401f816701423bf418689c48143033401f814b02ce00a437781a300521bbc0e0814f0a1e0284093414f8dca3d640a7416d95fa38820b3cafd026a38820b0c1931df9033601f81350b5203320a5c03f026a00fc03881099e0e050477b40f993e22cd406840b982c611a478a40a988d23c4a045c49902cd00fe05c8071010e065c01f80b901f200fc7e8848b0116351417c8f011f223882045c197007e01c408490a308ca110c08f866f005603b400e8069015200a484689ff011502a661b8c331c4e02a4715410985f22b6a07ccfd1136a0ed40b640b981f2065c06d8197007e018405c810902960f3c1078d8e8213056468840f9821203e46a489e5079d042606680f9021200fc08f846902c2008c53b8af882c319bc5e98bcf1a96033c0b040f981f206640e2819701e636320e2c0691df206764da84090411066607c8159032e06640798d88833300fc0cc8029011a35920ccc469032e1bac377842914ee1d2c3c483dd06e60e6c0ce8d8e8327168c780415983921bac3a581c481f3065c03880f901e607e207cc0f90052388a07cc1991e11022e37786e91ec210a43c4871b04160f8c1ef837301f203ec25981590eea07aa01fc03f011601c4043408b81162b1a0a7c9c91e2100fe0cb8193005617fc0f081cb019a00fc011814f06b627fa01fcd2d00520d6c6a5402b805607fc01f419383c2) (ReplayFast.packedGroup 6 0x2540288f16812b18bc0134087802a002c174802d001e0eac1cb8279056e025c85b407d87ce067a02dc20d0405014632587810c92022a025c3e7208100ee030800b073202fc0be8b94804b12f42ba82468027004c5308013004a1d5c74840258026388c01280311bb1009601286eb13be3c1a009c67d14ae004c0058f1315f600c632583b5136a01443c040138eae004c52b800b0646376c71281551e25009e0058b308027295c00581751d26002c009804b1dda385c5608dc880273b6401f8ea08017004c24e802700622bcc005807d0211002e0138013093a2bcc2fe800b020e171406c400b802612740138ac3087a1dec0188009152a041c1318a6f0bfa0d641c28531001600ec11d805b037a021c18481ba810f06f404a809b01ae08644f085b880b70e5c0e781f30b6a0a6c36186508077004c24e8027152a1dec1ac84650c9601f41cb839b14de1024579809d007e00ec04386ef0df2016a043c79d0f12021c1b98d76813b004c03e81f70076004c24e807d0ef62a54325835908ca0e5c1cd8a6f0812027405080211a7d02863778bf70f1236041b98eda813b087c0138013093a098c07680310ef62b0c54a8385008201f4325843d06b214bc2988009162e019c17281850132039c18a80bd059e089c7cd80211a8a05046a5403b804e004c24e8af304c603b402a80310ef62b0c54a83850082192c5378359001610f429881b5072e0e6c00480950136031c05a80d7043a0c0c0b985730076004c03e81f6810f1fdc17d83c280cf08d411281d080a307bc35b816500a1016e0118d288027016c009814e80b7169c0098a4280572c0411483988027009c009811d0662049c043805a8027019c3bd80131e123bf401581970116353471480210dde068a015c0671e1238a401385f90056353401081e11e35022e55c81708057165c0b886b70f0219a411b829e8027009c01580130662049c02dc69100b6022c0fc40678ef6009c20b8a4f15e603d44da858f09320d4a02cc1330139004e009877b0116065c0c9805903d2361c83b84e50506089c1cd8361040e08043ad85a30f0e173c794405980260164033409388e20622045c0e902ce009a02cc0e9004e293c2c780e0802700ac00980270ef61f0c0ba8059082e293c07a87b90b1e0d4a02cc0550b8a166c0f48d870286024a015c013016217fc013877b0f860164015805480b31dec013859b00b100ae03080e91fa21404851802b0116065c298852f029a08540cd858903da16e2049c2c10b7101660f482850b7200ac0cb401380b2004c0874059823e009c20b8a4f15e6163c249849901be15dc4da83528027047c009805900b70cc404981970b320ea45ad806e80b3021c009c01300b2168c79687571aa241dc010822702190166009802700b200242d18e9b1e1a3c0479684e105ae18dc6ca805b1aa20084836810d1ef21ca411384090141016e08f80d505ee1ff4204805b044e19e202cc013023e01ec01385a31d363c347808f2d09c20b5c31b8d9501e63544010811101c604347bc8b01012e178c4d84051816e0162009c067050a17fc033802702321b0404b801300a2168c7868d5103d63c7a028c0270232004c2d18d571e663d046ce8021188e04da009c0131596079c028800e80cf168c7808e9b1e1a0ecc78f4027804e377c0338b07004f04e408e8067004e0694709406780ce03da013c101027204ec096862f004e398c0a581411cd1009e09d812d093a17f40a8810100ce08f40b58121006204ec24e85fd02a218bc03d8139004e110c016814114620e6406c87b506ca0f442798a5f08b62944298852f028a170419484e30245048611e807b024210dc52241518f32060419b865680cf098c01e8066825b03dc096814f961a3c92096c0f70276040426a80250b4e3b3c0968ed4827704e427f82d901d204ec3e384f90e9e117209dc13900ca03a416c84ff0926126431385350226103c132411b8026046a07bc0f700cd040609c813b020204e4016818e827704e42e187f900cd04e609c802714b904e60338151004e3b22033c067023a053c033411d871e0e341cb8399082a088a07ac40f20c503c60a98d8a80cf019c131870f01e238a4078806704c6043a078c06704c603c474b81b7004a3b3c37589df1e3503c60128067000a000c07a82ad023a3a742d28e8301e23924096c22f0219047603380f50b4a00140018263004e04740788a80823b001400182ad04c604b4012811c825b00940018ed51ce2000437587450eb62b4c4d6840916060f1a07ac067004e098c4d540f189fe0b64070858f078e2a4420a86270a6a0fd4089849308b9038612482d909fe1b0486e846109320f2c122406780ce038407880f51dfa3b3c71481391e4e377c0968e6b09fe04ec0db412d8b4e3c9409d84cb045604b207ac0f1160e03c407080670b4a03d20a5ce6f093a17f409d845f09d213243e290a5075a0bd207ac0f51d8e384c0a581411d99052e0a58e5509fe04ec540414b804a1ba42d1872b1da604ec265833e81eb169476a40f181c2019c0788e8f1d2e03d40a08e9481eb00c456c40f181e23bf407a813982823c6a07acf271bbe046c09c8e6b1b220b5c1068991089e1b9c0eb87550516074411382e71c5103c607a80f11bae05046ee40f182da03a401280f10282009407484f3133d03d6018811b0272))) (q (q (ReplayFast.packedGroup 6 0xc40148f031c423bdc06c8d448063009c01d80311586105c1ca8af30972002484780f502fe0b9424683c9013213c410f80a102be0f5409f82d30a66011425a403b804e16a403b807d082e0e5457984b9091600248478a4f0b1e00b43d3803b094202cc21f856b09f6264c1ea808902920b841808355060e0a7c31581d303ae0bfc77f407d802a3a9203bc135004d014e4bc9011089d010e2288d8c80833a746cb84511e1d00ae7478e211a8a0084085402780563c4c013807b0056014c020802900aa0a2408b8f051e3235242898e2505ae262a020cb1715860614364810300c6105c579851700ce0e5406f8043087e020c073808f07aa01fc04080bb0a520b9402083150131014e0158ae8804f00ac029806100ee389474981c1077e009c6a48b970e962c5c56186c9015a3be403e80931e2902b606d806b1b1a27f478a4077805625da029c02b00a63c12015c0d500ee02b4144802b162e2b0c0c28029022e01ec02a8321162e2b0c364862f005202fc06382d70fde27345b189af14be1cbc37880fd0256278c0bc80ef0ecd031e6a981871c5d02fe06b80db017d00ae05680770512035403d8055064200ac0638ba30fde0e6c39786f103fa072c16b89e316c604ac11381d103ae0d242d989af16ba27042ed8efc818f3c247868f0f0d6a0b5c5b1407d8b2e01f2056c061015a2c5c56186c900ee00a406a80c701ae038426d89cd01da00846a283b30cb203746a740ed9c420ecc32c80dd1c5503867818d531c5e0ecc0498f2b01bb283c03e40d78052351c77b8e2308d2035c1cd880106e6122c3c489870e3a1c5478540d78fda00a46a38397072a122c1b184470f4a1c64539826f04ee0a0478540c78052036c05f84551aa6365c717820d0042276c0358f2a817f00a46a38d8b017e388a056c077005202b406b81cb01ba0e6420480c701c2136c3b389cd08d23514074c0211c410386786848f1c4503761cd848b1002058206bc397072a122c20481cb018f1b644f340ad8752036c030839508321c942ba896f0a0a1364056864680ef040c031841715e60e5425c805300f62bbc0638ac3162e12340338771030a023c04183190de60f5403f808100ee14a41728045096a0bca063c05315e6122c20b83950736200438b80c71e01014e20b839515e6018c0818053158601c420b839515e612e407a80310792007206ac0151d2d014e5798417072a12e403181030076423c02180530f4e128403f80b309f6051a063ce631e0611dc21c40bf8042054a05dc0451716286a05bc599016e01be2be8663077201ba056c17b01761e9a050c063018a02fc06e83d48137166409383a91faa025603784bb0e49023e20b806301c6045423e40718ec20dec370848c80a70e640478b94802b002c0298029002a01c474180290117022c3258b2d06ce1e02043c76101c60eac2e182e9072e0e542c5855501c20f341c4817706fa07543f890a880a700540298e931a6e37040438e8f0b52007c37786e30dca1eb43ce87890e0e3d6404d8e91053218f472480951ae9026e2e183f7130a3a62043c053002a370469b801f1d2608bc37786e30dca1e743838f592036081c0438299081628ec72481b1015a0f740508d74810f16641d483950e4e102400c80870ec203fc24482bb0e49021e6e18d391af2007c11781b080a7005426b8e931a6e3a440298e8f08d23a5474780d52119014e00a8e9309ae3a4469b83a91faa1a4424584091c0e008404d403385ca01140198052804b04d406d40158016298c74e80c71c923a4c26f80d7005200c46e0801515d63a3c514875a802b00541d58761022a0a941ca8555004a021a071c571005a04c2070c3ab038e133206bc0c701ae3a4c74e8d3701c23704724801f1d22137c37787ad12f229c451784651d1e3a642ce8f8f1aea04a470340d7818e3a747498d3701c63a4472484df01ad038e7498e4909be34dc20b83990916035480a40d989b6061a063c0c701b2004e1df801281c33a4c74e8d37101e370206cc0c71d263a7469b84db01af273406ac0211c0d031e0638e9114c605d406a8e931a6e3a3c3108dc081ab01943b083a9026a3f543488489082a0aec250811307e601ac27884d91722189a063c0c701aa28ac20b839515e60e6c24580d881ab031c748817501ae035206cce9310023a3a06bc4170732122c1ca839b0972036440085a301ae3ae206cc41707320e5425c85a31d52035e56180f50791035600e810308ea3a3a063c7171d2102de4b880b70c0101161728044815f2cf4057409580ba025205ec3eb17ed02de2ce857d0772199c03740b58dda01e2058c2d70f25028600c80c71ffd027600f809b8dde2e6c3ce83c308ca0f7426c4097845e108204ac689081608bc5a18ac8811b007c05581691ef101f63f682e5001617d44c3866105c6194c5ad827f06160964246821b0a4a0532028c26f009100a6009817514c1004e33e8757004e004c02885a91d1e388401f80291e06136c325848b20290146013800b158d004e0098055004e0234028864b136a122c204809500fa35d401f86d91b2d02564da84091d1e362401f820d1e06136c3f4822d1df90146046800b1df2067474940278cfa1d5c04a80270b5205d476340278026015404a8027011a014404b4027802601540468095004e025e763804b1afd02560058ecb0016) (ReplayFast.packedGroup 6 0xd402c401380161694789801b02b236440098f09022a3bf42d4800d1a9a008c6ef80a31e35008e00588191e25004e01f8f2700163c4c00984db0122353200dc00113e500462348c568003008c000801b036e1d5c0058011069e017c00b859f0bea1984015803101fe00cc33a81ff035e00e44a28345161e14c485284808073002c08280c502f603aa00dc039036e006c0198000804729742d280290046002c6a68efd1e3602a44b34023808600a401b85a5001600ec0238023008a11a41b7908d1b5101162d28d9b008a3cf2023cd550096345201dc5a51b4a35740228f46807316940058efd015200e2018c3350f7500ae2cf80f90375004600b827b0b3e085c01581bf03e2100a000c001007600c400880068077002c01880b9007316940db8d911e3600e44fc80231a9900c600585a51dfa006c2cd85a5036e3bf403783a9076d000601880370002002c7858ef71bb200ec7824001806e002c02380130cde16942d38efd017235340118fc3000210a484687890fca1c641b98b1d073a3c4415584d303f63c72023c00b0b4a3bf47898f230cb23c9a018c0470062169400b810500223bf2023c0310087005c393402d805a0462018c5a50016010c01b8da11e8a16940188efd004602e44fc4043801600dc2d280470026010c77e80b906dd011e6d48da5208a366a022c0231f861e743e580010e020fac10880b5017a1f4c04283c480873c547888d491df2058c4b340418b861fe2015c017005500ee3d88a26807304bc593830903ea03e40974035882e145c060833b07d100ce1d480d2806300a46a3400d801a00a2015c217037500460058474801f003c008402783420042004c0090021007e1088a98803b089c05a401981720dca008c01101a9005610983ed00e9004600a800b003237946ed8011005200c46ec40118016376c6ef801d022a017c0198dd7002234742348a490e3a36c42d18a731bc609bc02487a8803b35840ba80268033005400c801d006a002c11c802b1e0a00a46a4801f0c8201340228e24806b005400c801d047200ac3108015003200a46a98d4700630664505402b8052002c7818d451df2007c018401d8032002c00a801d0056010c782402b86d600ac00f8041141603c2015c02900ce351a00ec01900520054005801d1e0a3c646a48d8d1df204d404f86910812007c02382cf05ae0234733401d803a00ac00e801f14161b8c00086ef1b163bdc37f87010f5a083406481d91faa01cc113848b137600e40e8402b803e3c3c6cb8f03026a027c34884091ef2274402380ab09962cfc02a401d8052354c00e8d448033002c0ba80191a92002c00f8b211e21006600a8175003218842348a490e9a1bc44d68d4a803305d400c82391a8a08e4618875b00ed00660ba802b01ea3f5401d80188063282c77b40278332054a00ec02908aa351a00cc0f500160ea43e187250be642c405b401581aa009c00a8ddd0032375c1d98b2d1bb100666ee813d1bb2029c0358de2802b009c0058019165a007478880151df100760ba801d006a3bec6a58f1b0b52114400f822f0532363c02a805d133e0b3c018403582ea277c1d98c311a8900767838d47003e2c8200cc0270016007409e8051009e1c9c3488019081200d46a48f110f1e3632028cf071e12083c80d87530e8a2ec402b4027804e002c03080511df20ecc7884061804e0efc014806103321bac37789df0f5a1e2478e89851df5019e1df80291a8a11446884061804e01461df8050806b0efc01487271faa0ea434880190916102401a809d1a9500d61df8029014e277c6a88d950e0a1d8a013c00b004e376c782804d00c2002c77c8f131e2229e43f68d4906a200d46c6406180163c4c6ed801d022a01846a4404d801625da013c0671bb237846ee870f01fe009c6eb8a7908ce01340cc89f91ac1019e03d80291e12351c0338f0680f701f40138a790fda06641a8815d00f600aa01ac3ed006901ee03d8b210eb6406c78d402b9dfa08bc015407d8116009c0b0807b13be1c3203dc7951862353a03bcefd1df6083c80d4067986208bc1078c50806b083401a901a80c330c43ad822f012e062c6c74051801616647ea869109622d9a019cddb0b52375a018c01f0dca3ee4546840b099602ba013c7610016170c072859907523f542fd8094803b021c014400f801600260078f110012135c033800f1df200c400ac3b31e09003e00484d700ee00540078029003a352c7138fa501261c6c0198f1c803b019c77d800f8012135c0338015001e00a42d489df1c422e5c6a2400f801e002400a83b309ae00a46a38a2d1c45003e033801513be1bac007806901d20332007c0510012135c014801500ce0074007806100aa009c6c4405180ce002426b8ef6802b014400a8ebc80a30144822806700f9014600484d700a101de386807700ce01ec00480a707663c0203dc00909ae279a03bcae70012135c7e280a7002a3b0a033c135024e026c06d80d51faa00ee24486490075014600a8eae804f0fac01389de8077057437340278f361c42004c027001201dc01d40459df2024c06180511e2900ee23a8ef88063005475a400980ee009c01880090b522e940148e211dee061c6a24009804e00240188417072a2bbc579848b00ee16a421b807b00ce17cc01d8efd0baa398a01dc5a91e0500c603b80270b52)) (q (ReplayFast.packedGroup 5 0x5c1b4803d20ee05fc0018227001a0954185827d0016344400d82111a95002e00e801f007e132c005801901722a2400a401f8032002c05c801506e608143c487850e3a1bbc7c380210892381409280308033002c3ad8787003100460f48361002e41dc11b8045044e0a7c005820701f2006c008801d0095006e00d801d8736002200dc00b0402107c3ad806d0f41005e0f2801b002e00b4242401b86ba0d5411081e513720d8200ac00b1e2201e46c6400781aa000471081751a8a3bec010803d002e41dc00e8d888003076c06a8001000e3b5400a801b007600040208ed109ae000451387570045006e06a8015208a0004766400781aa005406a8469003600ec0038001003e02c46bf401f8002015c3ab801f088e122c24380239b92322c69f401f800237243d287ad1ede322c1ba801f07da013200fc0011ad2011c68740078036001c01d401b8d3a005600580011d9500167668015000a076a00ac1a1003e2bfc00a80291c26013c76880391a7d005657f8761002a009c01280e300c6010c20b8ac316462bcc01a847c802b3b3c5418e12800b007c10780051daa005472a846900a500560028ed5002a35fc00f820f150e3b247098ecf14fe168c013801b1da5001600a8d7f000a3224642801f041e19bc0158ed1005e3b242e18ecf149e0664011402f88ce0de4067402b841e06840e68ec9014e0294769401f80163b2a00ac3ed0422005400f87470f0606b401587c90e0a2a9c502402b8e8e06b40d482af07da1e0c1b885d1041600bc372401f87da1c0c7ac87bd20fe2a6c502820100b617447d8842d04960bc418d801f0bde2cbc1578fb2803f0fb483f824b085a26643e887db0eca1dbc11987d300aa0e843c384ab06e9005603483ed00560164764801f0e0a1e1c00a837100a20dd41cd842b09562c8c1d08dc90f2208bc80d80cb0ea205bc3a981df0e8a0abc0d6405987da2b3482d87c90bae25ca02bcb2315422bca004c00b001207a40e8839520e20822025c37300961e0a02ac75b0e962a740c1805b12e60abc176831b140101461b88bb707362c8c6e4403383d2166c523803306c208fc0d94027804e3722026c0011d9a0da46a5404b9eb20802024c0170079003611a823701310016002800c808f001408d4045800a0462021c005020500fe002814c800f0014003403580ca00d201dc0011d9100d61c88070800b04d401f8443000a004c01d8034807f002c01f8ac71d9500fe11d8008807700f400440399f4a0444235827715a100d676585a91d8d00ce0f181b8806311a407d402b841e0bf2011ca7d1b91006e561805d15e6105c24b839507920a8c21f873507aa) (q (ReplayFast.packedGroup 1 0x401b80d480030004003800301aa012483b833500120eb40f4825b047e42b401980d10f85001e06a8d870001000e00080d5000e361c008826f008a) (ReplayFast.packedGroup 0 0x4c00180050001000e00781a10003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30816 : (runProg 6 (evenMask 217) (s30816,get4 s30816 0) p30816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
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
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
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
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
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
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h21 h25 h50 h51 h57 h67 h74 h75 h85 h89 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s30816 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3873,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5127,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1971 u118 118),Z6074,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2942 u89 89),(R Z7293 u75 75),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z285,Z4202,Z285,Z285⟩,⟨(R Z1355 u89 89),Z5303,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2184 u74 74),Z6398,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3134,(R Z7484 u119 119),Z3134,Z3134⟩⟩,⟨⟨Z519,Z4490,Z519,Z519⟩,⟨(R u96 Z1546 96),Z5581,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,(R Z6696 u119 119),Z2340,Z2340⟩,⟨Z3372,(R (R Z7695 u25 25) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R Z771 u75 75),Z4875,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1755,Z5807,Z1755,Z1755⟩,⟨(R u112 Z2483 112),Z6961,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3986,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5159,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2039 48),(R Z6152 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,(R (R (R Z7343 u25 25) u75 75) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z308,Z4282,Z308,Z308⟩,⟨(R (R Z1410 u75 75) u89 89),Z5430,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2238 u75 75),(R (R Z6494 u25 25) u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3182,Z7524,Z3182,Z3182⟩⟩,⟨⟨Z621,Z4610,Z621,Z621⟩,⟨(R u32 Z1577 32),Z5625,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),Z6740,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3427,(R (R (R Z7726 u25 25) u89 89) u118 118),Z3427,Z3427⟩⟩,⟨⟨Z883,Z4932,Z883,Z883⟩,⟨(R (R Z1843 u35 35) u52 52),Z5849,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u113 Z2558 113),(R Z7012 u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3677⟩⟩,⟨⟨⟨Z179,Z4070,Z179,Z179⟩,⟨(R Z1199 u119 119),Z5217,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2076 112),(R (R Z6278 u75 75) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3022 u57 57),(R (R Z7379 u75 75) u119 119),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z4346,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1446 96),Z5477,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R (R Z6529 u25 25) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3236,(R Z7560 u118 118),Z3236,Z3236⟩⟩,⟨⟨Z657,Z4702,Z657,Z657⟩,⟨Z1624,Z5704,Z1624,Z1624⟩,⟨(R u48 Z2404 48),(R Z6814 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3464,(R Z7761 u118 118),Z3464,Z3464⟩⟩,⟨⟨Z936,Z5054,Z936,Z936⟩,⟨Z1873,Z5950,Z1873,Z1873⟩,⟨(R u116 Z2680 116),(R (R Z7084 u25 25) u89 89),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4134,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1236 96),Z5264,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2134 u97 97),Z6340,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u116 Z3080 116),Z7422,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z401,Z4414,Z401,Z401⟩,⟨(R (R Z1514 u85 85) u89 89),Z5508,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2315,Z6622,Z2315,Z2315⟩,⟨Z3318,Z7596,Z3318,Z3318⟩⟩,⟨⟨Z717,Z4760,Z717,Z717⟩,⟨(R u96 Z1654 96),Z5745,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R (R Z6890 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3531⟩,⟨⟨(R Z1015 u52 52),Z5071,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1927,(R Z6016 u119 119),Z1927,Z1927⟩,⟨(R u51 Z2805 51),(R (R Z7125 u25 25) u89 89),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1096 21),Z5138,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1977,(R Z6086 u119 119),Z1977,Z1977⟩,⟨Z2962,(R Z7310 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z289,Z4226,Z289,Z289⟩,⟨(R Z1359 u74 74),Z5307,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2188 u74 74),(R (R Z6407 u25 25) u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3151,(R Z7496 u118 118),Z3151,Z3151⟩⟩,⟨⟨(R Z534 u9 9),Z4506,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1556 96),Z5585,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,Z6708,Z2344,Z2344⟩,⟨Z3385,(R (R (R Z7708 u25 25) u89 89) u119 119),Z3385,Z3385⟩⟩,⟨⟨(R Z775 u75 75),Z4901,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1760 u97 97),Z5813,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2507 113),(R (R Z6982 u25 25) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1159 21),Z5164,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2047 48),Z6162,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2996,(R (R (R (R Z7349 u25 25) u75 75) u89 89) u119 119),Z2996,Z2996⟩⟩,⟨⟨Z320,Z4298,Z320,Z320⟩,⟨(R u32 Z1414 32),Z5439,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2249 48),(R (R Z6506 u25 25) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3203,Z7529,Z3203,Z3203⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4646,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5649,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R Z6765 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3445,(R (R Z7730 u25 25) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4982,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5859,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 Z2666 116),(R (R Z7027 u118 118) u119 119),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3703⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,⟨(R u32 Z1206 32),Z5230,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6288 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3035,(R (R Z7400 u25 25) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z354,Z4366,Z354,Z354⟩,⟨(R u96 Z1456 96),Z5484,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),Z6544,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3261 u119 119),(R (R Z7580 u25 25) u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z667,Z4722,Z667,Z667⟩,⟨(R u32 Z1642 32),Z5712,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),(R (R Z6832 u25 25) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3493,(R Z7824 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u51 Z946 51),Z5059,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1899,Z5958,Z1899,Z1899⟩,⟨Z2749,(R (R Z7096 u25 25) u89 89),Z2749,Z2749⟩,Z3816⟩⟩,⟨⟨⟨Z247,Z4150,Z247,Z247⟩,⟨(R u96 Z1244 96),Z5272,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u10 Z2145 10),Z6350,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u116 Z3093 116),(R (R (R Z7439 u25 25) u89 89) u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4430,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5537,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2326,(R Z6638 u119 119),Z2326,Z2326⟩,⟨Z3323,Z7610,Z3323,Z3323⟩⟩,⟨⟨Z724,Z4775,Z724,Z724⟩,⟨(R u96 Z1658 96),Z5752,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6933,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3572⟩,⟨⟨(R u116 Z1019 116),Z5091,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1932,Z6030,Z1932,Z1932⟩,⟨Z2843,(R Z7132 u118 118),Z2843,Z2843⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1105 21),Z5143,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2007,Z6114,Z2007,Z2007⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7318 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z293,Z4246,Z293,Z293⟩,⟨Z1380,Z5362,Z1380,Z1380⟩,⟨Z2212,(R Z6430 u118 118),Z2212,Z2212⟩,⟨Z3155,(R (R Z7514 u25 25) u89 89),Z3155,Z3155⟩⟩,⟨⟨(R u10 Z567 10),Z4530,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1560 96),Z5594,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,(R (R Z6720 u25 25) u89 89),Z2348,Z2348⟩,⟨Z3394,(R (R (R Z7713 u25 25) u89 89) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4906,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 Z1796 99),Z5819,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2517 113),(R (R (R Z6988 u25 25) u89 89) u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3660⟩⟩,⟨⟨⟨Z158,Z4026,Z158,Z158⟩,⟨Z1167,Z5185,Z1167,Z1167⟩,⟨(R u112 Z2061 112),(R Z6244 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z3004 51),(R Z7354 u75 75),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z329,Z4314,Z329,Z329⟩,⟨(R u32 Z1425 32),Z5456,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),(R (R (R Z6517 u25 25) u89 89) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3210 u118 118),Z7544,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z647,Z4662,Z647,Z647⟩,⟨(R u96 Z1601 96),Z5673,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R (R Z6775 u75 75) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3451,(R Z7744 u119 119),Z3451,Z3451⟩⟩,⟨⟨Z922,Z5011,Z922,Z922⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5865,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u116 Z2672 116),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3733⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4102,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1215 32),Z5247,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2113,(R (R Z6308 u25 25) u89 89),Z2113,Z2113⟩,⟨(R Z3046 u115 115),Z7409,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z378,Z4382,Z378,Z378⟩,⟨(R u21 Z1475 21),Z5492,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2304,Z6560,Z2304,Z2304⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7585 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z671,Z4736,Z671,Z671⟩,⟨(R u96 Z1646 96),Z5723,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),(R (R Z6837 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3515⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5063,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1911,(R (R Z5986 u25 25) u89 89),Z1911,Z1911⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7102 u118 118),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3826⟩⟩,⟨⟨⟨Z267,Z4170,Z267,Z267⟩,⟨(R u10 Z1321 10),Z5281,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u10 Z2156 10),Z6372,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3108,(R (R Z7443 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u10 Z475 10),Z4446,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1522 32),Z5555,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2330,Z6652,Z2330,Z2330⟩,⟨Z3328,Z7615,Z3328,Z3328⟩⟩,⟨⟨Z739,Z4805,Z739,Z739⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5792,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6941 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3614⟩,⟨⟨(R u116 Z1028 116),Z5098,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1950,Z6046,Z1950,Z1950⟩,⟨(R u116 Z2885 116),(R Z7148 u119 119),(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z5147,Z1138,Z1138⟩,⟨(R u99 Z2021 99),(R (R Z6128 u25 25) u89 89),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2985,(R (R Z7327 u75 75) u118 118),Z2985,Z2985⟩⟩,⟨⟨Z297,Z4262,Z297,Z297⟩,⟨Z1404,Z5422,Z1404,Z1404⟩,⟨(R u99 Z2226 99),(R Z6436 u119 119),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3163,(R (R Z7519 u25 25) u89 89),Z3163,Z3163⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4562,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1573 32),Z5618,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z6734,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3412,(R (R Z7717 u25 25) u89 89),Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4919,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5836,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6996 u118 118),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3666⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4054,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R Z1195 u85 85),Z5197,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2070 112),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z3008 51),(R (R Z7372 u75 75) u118 118),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z342,Z4330,Z342,Z342⟩,⟨(R u32 Z1432 32),Z5462,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),(R (R Z6522 u25 25) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3226,Z7550,Z3226,Z3226⟩⟩,⟨⟨Z652,Z4678,Z652,Z652⟩,⟨(R u96 Z1605 96),Z5679,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2399,Z6798,Z2399,Z2399⟩,⟨Z3456,(R Z7750 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z931,Z5027,Z931,Z931⟩,⟨(R u116 Z1858 116),Z5871,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7068,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3759⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4118,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1221 32),Z5259,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2128,(R Z6330 u118 118),Z2128,Z2128⟩,⟨Z3052,Z7416,Z3052,Z3052⟩⟩,⟨⟨Z383,Z4398,Z383,Z383⟩,⟨(R Z1489 u25 25),Z5503,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2310,(R Z6610 u118 118),Z2310,Z2310⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7590,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z695,Z4746,Z695,Z695⟩,⟨(R u96 Z1650 96),Z5731,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z6861,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3522⟩,⟨⟨Z990,Z5067,Z990,Z990⟩,⟨(R Z1922 u97 97),Z6002,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2795,(R (R Z7120 u25 25) u89 89),Z2795,Z2795⟩,Z3830⟩⟩,⟨⟨⟨Z276,Z4186,Z276,Z276⟩,⟨(R Z1329 u25 25),Z5288,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2170,(R Z6386 u119 119),Z2170,Z2170⟩,⟨(R (R Z3130 u53 53) u57 57),Z7452,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4462,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1532 32),Z5563,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,(R Z6684 u118 118),Z2335,Z2335⟩,⟨Z3337,(R (R Z7690 u25 25) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z749,Z4848,Z749,Z749⟩,⟨Z1750,Z5800,Z1750,Z1750⟩,⟨(R u112 Z2479 112),Z6951,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3618⟩,⟨⟨(R u116 Z1035 116),Z5116,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1957,(R (R Z6058 u25 25) u89 89),Z1957,Z1957⟩,⟨(R u113 Z2927 113),Z7155,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5129,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1972,Z6076,Z1972,Z1972⟩,⟨Z2946,(R Z7294 u75 75),Z2946,Z2946⟩⟩,⟨⟨Z286,Z4206,Z286,Z286⟩,⟨(R (R Z1356 u74 74) u89 89),Z5304,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2185 u74 74),Z6400,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3135,(R (R Z7490 u25 25) u89 89),Z3135,Z3135⟩⟩,⟨⟨Z522,Z4494,Z522,Z522⟩,⟨(R u96 Z1547 96),Z5582,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,(R Z6698 u119 119),Z2341,Z2341⟩,⟨Z3375,(R (R Z7696 u25 25) u89 89),Z3375,Z3375⟩⟩,⟨⟨(R Z772 u75 75),Z4879,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1756,Z5809,Z1756,Z1756⟩,⟨(R u112 Z2484 112),Z6963,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3990,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5160,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2041 48),(R Z6154 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2993,(R (R (R Z7345 u25 25) u75 75) u89 89),Z2993,Z2993⟩⟩,⟨⟨Z309,Z4286,Z309,Z309⟩,⟨(R Z1411 u75 75),Z5432,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2242,(R (R Z6496 u25 25) u89 89),Z2242,Z2242⟩,⟨Z3184,(R Z7526 u118 118),Z3184,Z3184⟩⟩,⟨⟨Z622,Z4614,Z622,Z622⟩,⟨(R u32 Z1578 32),Z5634,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z6741,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3432,(R (R (R Z7727 u25 25) u89 89) u119 119),Z3432,Z3432⟩⟩,⟨⟨Z894,Z4957,Z894,Z894⟩,⟨(R Z1844 u52 52),Z5852,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7017 u118 118),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3680⟩⟩,⟨⟨⟨Z180,Z4074,Z180,Z180⟩,⟨(R (R Z1200 u85 85) u119 119),Z5220,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2083,(R (R Z6280 u75 75) u119 119),Z2083,Z2083⟩,⟨Z3028,(R Z7380 u75 75),Z3028,Z3028⟩⟩,⟨⟨(R Z351 u67 67),Z4350,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1450 96),Z5478,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),(R (R Z6530 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3250,(R Z7562 u119 119),Z3250,Z3250⟩⟩,⟨⟨Z660,Z4706,Z660,Z660⟩,⟨(R u32 Z1628 32),Z5705,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),Z6816,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3467,(R Z7799 u119 119),Z3467,Z3467⟩⟩,⟨⟨Z941,Z5056,Z941,Z941⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5951,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z7087,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1238 96),Z5265,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2135 u97 97),Z6342,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u116 Z3086 116),(R (R Z7434 u25 25) u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z403,Z4418,Z403,Z403⟩,⟨(R Z1515 u89 89),Z5524,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2316,Z6624,Z2316,Z2316⟩,⟨Z3319,Z7605,Z3319,Z3319⟩⟩,⟨⟨(R Z719 u74 74),Z4763,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1655 96),Z5746,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),(R Z6896 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3533⟩,⟨⟨Z1016,Z5072,Z1016,Z1016⟩,⟨Z1929,Z6020,Z1929,Z1929⟩,⟨Z2807,(R (R Z7126 u25 25) u89 89),Z2807,Z2807⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1100 21),Z5139,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1993,(R Z6088 u119 119),Z1993,Z1993⟩,⟨Z2965,(R Z7312 u75 75),Z2965,Z2965⟩⟩,⟨⟨Z290,Z4230,Z290,Z290⟩,⟨Z1360,Z5309,Z1360,Z1360⟩,⟨Z2189,(R (R Z6408 u25 25) u89 89),Z2189,Z2189⟩,⟨Z3152,(R Z7497 u119 119),Z3152,Z3152⟩⟩,⟨⟨(R Z536 u9 9),Z4510,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1557 96),Z5586,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,Z6710,Z2345,Z2345⟩,⟨Z3388,(R (R Z7709 u25 25) u89 89),Z3388,Z3388⟩⟩,⟨⟨Z777,Z4902,Z777,Z777⟩,⟨(R Z1761 u97 97),Z5814,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2508 113),(R (R Z6984 u25 25) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3654⟩⟩,⟨⟨⟨Z141,Z4010,Z141,Z141⟩,⟨(R u21 Z1160 21),Z5173,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2048 48),Z6164,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2997,(R (R (R Z7350 u25 25) u75 75) u89 89),Z2997,Z2997⟩⟩,⟨⟨(R Z322 u5 5),Z4302,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1418 32),Z5445,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2253 48),(R (R Z6508 u25 25) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3205 u118 118),Z7539,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4650,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5652,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R Z6766 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3446,(R (R Z7731 u25 25) u89 89),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4984,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z1848 99),Z5860,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 Z2668 116),(R Z7028 u118 118),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3704⟩⟩,⟨⟨⟨Z185,Z4090,Z185,Z185⟩,⟨(R u32 Z1209 32),Z5231,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6296,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3037,Z7403,Z3037,Z3037⟩⟩,⟨⟨Z356,Z4370,Z356,Z356⟩,⟨(R u96 Z1457 96),Z5487,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R Z6552 u118 118),Z2295,Z2295⟩,⟨(R Z3262 u119 119),(R (R Z7581 u25 25) u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z668,Z4726,Z668,Z668⟩,⟨(R u96 Z1643 96),Z5718,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6834 u25 25) u89 89) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3495,Z7832,Z3495,Z3495⟩⟩,⟨⟨(R u51 Z955 51),Z5060,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1900,Z5974,Z1900,Z1900⟩,⟨Z2750,Z7097,Z2750,Z2750⟩,Z3817⟩⟩,⟨⟨⟨Z261,Z4154,Z261,Z261⟩,⟨(R u96 Z1245 96),Z5277,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u10 Z2146 10),(R (R Z6358 u25 25) u89 89),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R u116 Z3098 116),(R (R (R Z7440 u25 25) u89 89) u119 119),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4434,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨Z1519,Z5538,Z1519,Z1519⟩,⟨Z2327,(R Z6640 u119 119),Z2327,Z2327⟩,⟨Z3325,Z7611,Z3325,Z3325⟩⟩,⟨⟨Z735,Z4779,Z735,Z735⟩,⟨Z1712,Z5760,Z1712,Z1712⟩,⟨(R u112 Z2472 112),(R (R Z6935 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3589⟩,⟨⟨(R u116 Z1022 116),Z5093,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1934,Z6032,Z1934,Z1934⟩,⟨Z2864,(R Z7133 u119 119),Z2864,Z2864⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5144,Z1114,Z1114⟩,⟨(R u99 Z2010 99),Z6118,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2978,(R (R (R Z7321 u25 25) u75 75) u89 89),Z2978,Z2978⟩⟩,⟨⟨Z294,Z4250,Z294,Z294⟩,⟨(R Z1383 u25 25),Z5368,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u99 Z2217 99),(R Z6433 u119 119),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3156,(R (R Z7515 u25 25) u89 89),Z3156,Z3156⟩⟩,⟨⟨(R u10 Z569 10),Z4534,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u96 Z1561 96),Z5596,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R Z6726 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3395,(R (R (R Z7714 u25 25) u89 89) u119 119),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4910,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5832,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u113 Z2519 113),(R (R Z6989 u25 25) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3661⟩⟩,⟨⟨⟨Z159,Z4034,Z159,Z159⟩,⟨Z1173,Z5186,Z1173,Z1173⟩,⟨(R u112 Z2064 112),(R (R (R Z6249 u25 25) u75 75) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3005,(R Z7355 u75 75),Z3005,Z3005⟩⟩,⟨⟨Z334,Z4318,Z334,Z334⟩,⟨(R u32 Z1426 32),Z5459,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),(R (R (R Z6518 u25 25) u89 89) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3211,Z7545,Z3211,Z3211⟩⟩,⟨⟨Z648,Z4666,Z648,Z648⟩,⟨(R u96 Z1602 96),Z5674,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R Z6777 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3452,Z7746,Z3452,Z3452⟩⟩,⟨⟨Z923,Z5022,Z923,Z923⟩,⟨(R u99 Z1853 99),Z5868,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u116 Z2673 116),(R Z7060 u75 75),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3739⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4106,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1216 32),Z5253,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2116,Z6318,Z2116,Z2116⟩,⟨(R Z3047 u115 115),Z7410,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z379,Z4386,Z379,Z379⟩,⟨(R u21 Z1480 21),Z5493,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2306,Z6564,Z2306,Z2306⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7586 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u10 Z676 10),Z4737,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1647 96),Z5724,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R (R Z6838 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3517⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5064,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1918 u97 97),(R (R Z5987 u25 25) u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7103 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4174,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u10 Z1324 10),Z5282,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2164,Z6376,Z2164,Z2164⟩,⟨Z3109,Z7445,Z3109,Z3109⟩⟩,⟨⟨(R u10 Z478 10),Z4450,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1523 32),Z5557,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,(R (R Z6674 u118 118) u119 119),Z2332,Z2332⟩,⟨Z3331,Z7617,Z3331,Z3331⟩⟩,⟨⟨Z740,Z4817,Z740,Z740⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5793,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z6945,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3615⟩,⟨⟨(R u116 Z1030 116),Z5104,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1951,Z6048,Z1951,Z1951⟩,⟨(R (R Z2890 u118 118) u119 119),Z7150,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u85 85),Z5152,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2027 u119 119),Z6138,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2988,(R (R Z7328 u75 75) u119 119),Z2988,Z2988⟩⟩,⟨⟨Z298,Z4266,Z298,Z298⟩,⟨(R (R Z1407 u75 75) u89 89),Z5423,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2227,Z6440,Z2227,Z2227⟩,⟨Z3175,(R (R Z7520 u25 25) u89 89),Z3175,Z3175⟩⟩,⟨⟨(R Z616 u75 75),Z4570,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1574 32),Z5621,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),Z6735,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3417,(R (R (R (R Z7723 u25 25) u89 89) u118 118) u119 119),Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4923,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z5837,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6997 u119 119),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3668⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4058,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5203,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2071 112),(R Z6262 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R (R Z7373 u75 75) u119 119),Z3009,Z3009⟩⟩,⟨⟨Z346,Z4334,Z346,Z346⟩,⟨(R u96 Z1440 96),Z5463,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),(R (R Z6524 u25 25) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3228,Z7551,Z3228,Z3228⟩⟩,⟨⟨Z653,Z4682,Z653,Z653⟩,⟨(R u96 Z1606 96),Z5692,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,Z6803,Z2401,Z2401⟩,⟨Z3460,Z7753,Z3460,Z3460⟩⟩,⟨⟨Z932,Z5028,Z932,Z932⟩,⟨(R u116 Z1860 116),Z5872,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7069,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4122,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1229 96),Z5261,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2130 u97 97),(R Z6332 u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3075,(R Z7418 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z386,Z4402,Z386,Z386⟩,⟨Z1502,Z5505,Z1502,Z1502⟩,⟨Z2312,(R Z6612 u118 118),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7592 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z705,Z4751,Z705,Z705⟩,⟨(R u96 Z1651 96),Z5733,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R Z6864 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3524⟩,⟨⟨Z991,Z5068,Z991,Z991⟩,⟨(R Z1923 u97 97),Z6004,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2796,(R (R Z7121 u25 25) u89 89),Z2796,Z2796⟩,Z3831⟩⟩,⟨⟨⟨Z277,Z4190,Z277,Z277⟩,⟨Z1348,Z5291,Z1348,Z1348⟩,⟨Z2176,(R Z6388 u119 119),Z2176,Z2176⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7479 u118 118) u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4470,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1533 32),Z5564,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,(R Z6686 u118 118),Z2336,Z2336⟩,⟨Z3339,(R (R (R Z7692 u25 25) u89 89) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z764,Z4852,Z764,Z764⟩,⟨Z1751,Z5803,Z1751,Z1751⟩,⟨(R u112 Z2480 112),(R Z6954 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3619⟩,⟨⟨Z1036,Z5118,Z1036,Z1036⟩,⟨Z1959,Z6062,Z1959,Z1959⟩,⟨(R u113 Z2930 113),Z7156,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5133,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1974 u118 118),(R Z6082 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2958,(R (R (R Z7296 u25 25) u75 75) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z287,Z4210,Z287,Z287⟩,⟨(R (R Z1357 u74 74) u89 89),Z5305,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2186 u74 74),(R (R Z6405 u25 25) u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3141,Z7491,Z3141,Z3141⟩⟩,⟨⟨Z531,Z4498,Z531,Z531⟩,⟨(R u96 Z1548 96),Z5583,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,(R Z6700 u119 119),Z2342,Z2342⟩,⟨Z3378,(R (R Z7705 u25 25) u89 89),Z3378,Z3378⟩⟩,⟨⟨(R Z773 u75 75),Z4898,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1757,Z5811,Z1757,Z1757⟩,⟨(R u112 Z2485 112),(R Z6966 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3994,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1147 u118 118),Z5161,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2044 48),(R Z6156 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2994,(R (R (R Z7346 u25 25) u75 75) u89 89),Z2994,Z2994⟩⟩,⟨⟨Z310,Z4290,Z310,Z310⟩,⟨(R (R Z1412 u75 75) u89 89),Z5434,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2243 48),(R (R Z6502 u25 25) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3190,(R Z7527 u119 119),Z3190,Z3190⟩⟩,⟨⟨Z628,Z4618,Z628,Z628⟩,⟨(R u32 Z1579 32),Z5636,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R Z6743 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,(R (R (R Z7728 u25 25) u89 89) u119 119),Z3433,Z3433⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4961,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u99 Z1845 99),Z5857,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7018 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3697⟩⟩,⟨⟨⟨Z181,Z4078,Z181,Z181⟩,⟨Z1201,Z5224,Z1201,Z1201⟩,⟨Z2084,(R Z6282 u75 75),Z2084,Z2084⟩,⟨Z3031,(R Z7381 u75 75),Z3031,Z3031⟩⟩,⟨⟨(R Z352 u67 67),Z4354,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1451 96),Z5479,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),(R (R Z6532 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3258 u119 119),Z7566,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z665,Z4710,Z665,Z665⟩,⟨(R u32 Z1629 32),Z5706,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R (R Z6829 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3488,(R (R Z7808 u118 118) u119 119),Z3488,Z3488⟩⟩,⟨⟨(R u51 Z943 51),Z5057,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5954,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),(R Z7090 u118 118),(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4142,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1241 96),Z5266,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,Z6344,Z2136,Z2136⟩,⟨(R u116 Z3087 116),(R (R Z7436 u25 25) u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z404,Z4422,Z404,Z404⟩,⟨(R Z1516 u85 85),Z5531,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2318,Z6628,Z2318,Z2318⟩,⟨Z3321,(R Z7607 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z720 u74 74),Z4769,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1656 96),Z5748,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3536⟩,⟨⟨Z1017,Z5077,Z1017,Z1017⟩,⟨Z1930,Z6026,Z1930,Z1930⟩,⟨(R Z2811 u53 53),(R (R Z7127 u25 25) u89 89),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1101 21),Z5141,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2002 u35 35),Z6096,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7313 u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z291,Z4234,Z291,Z291⟩,⟨Z1368,Z5310,Z1368,Z1368⟩,⟨Z2193,Z6418,Z2193,Z2193⟩,⟨Z3153,Z7499,Z3153,Z3153⟩⟩,⟨⟨(R Z538 u9 9),Z4518,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1558 96),Z5589,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2346,Z6712,Z2346,Z2346⟩,⟨Z3392,(R (R Z7710 u25 25) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4903,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1762 u97 97),Z5815,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2510 113),(R (R Z6985 u25 25) u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3656⟩⟩,⟨⟨⟨Z149,Z4018,Z149,Z149⟩,⟨(R u21 Z1161 21),Z5183,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2050 48),Z6168,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2998,(R (R (R Z7351 u25 25) u75 75) u89 89),Z2998,Z2998⟩⟩,⟨⟨(R Z323 u5 5),Z4306,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1419 32),Z5453,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),(R (R (R Z6514 u25 25) u89 89) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3207,(R Z7541 u118 118),Z3207,Z3207⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4654,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5658,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3447,(R (R Z7732 u25 25) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5001,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5862,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 Z2670 116),(R Z7030 u118 118),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3706⟩⟩,⟨⟨⟨Z186,Z4094,Z186,Z186⟩,⟨(R u32 Z1210 32),Z5236,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,(R (R Z6306 u25 25) u89 89),Z2110,Z2110⟩,⟨Z3041,Z7404,Z3041,Z3041⟩⟩,⟨⟨Z374,Z4374,Z374,Z374⟩,⟨(R u96 Z1458 96),Z5490,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2300,(R Z6554 u119 119),Z2300,Z2300⟩,⟨Z3264,(R (R (R Z7583 u25 25) u89 89) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z669,Z4730,Z669,Z669⟩,⟨(R u96 Z1644 96),Z5720,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z6835 u25 25) u89 89) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3496,(R (R Z7844 u118 118) u119 119),Z3496,Z3496⟩⟩,⟨⟨(R u51 Z956 51),Z5061,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1901,Z5978,Z1901,Z1901⟩,⟨Z2754,Z7099,Z2754,Z2754⟩,Z3823⟩⟩,⟨⟨⟨Z262,Z4162,Z262,Z262⟩,⟨(R u96 Z1247 96),Z5278,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2150,Z6364,Z2150,Z2150⟩,⟨Z3101,(R (R Z7441 u25 25) u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u10 Z471 10),Z4438,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1520 32),Z5541,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,Z6644,Z2328,Z2328⟩,⟨Z3326,(R Z7613 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z736,Z4799,Z736,Z736⟩,⟨Z1723,Z5785,Z1723,Z1723⟩,⟨(R u112 Z2473 112),Z6938,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3591⟩,⟨⟨(R u116 Z1024 116),Z5094,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1943,(R Z6040 u75 75),Z1943,Z1943⟩,⟨(R Z2865 u52 52),Z7145,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,Z5145,Z1121,Z1121⟩,⟨(R u99 Z2014 99),Z6120,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2983,(R Z7324 u75 75),Z2983,Z2983⟩⟩,⟨⟨Z295,Z4254,Z295,Z295⟩,⟨Z1385,Z5414,Z1385,Z1385⟩,⟨Z2218,(R Z6434 u119 119),Z2218,Z2218⟩,⟨Z3157,(R (R (R Z7517 u25 25) u89 89) u118 118),Z3157,Z3157⟩⟩,⟨⟨Z590,Z4546,Z590,Z590⟩,⟨Z1570,Z5597,Z1570,Z1570⟩,⟨(R u48 Z2350 48),(R Z6727 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3397,(R (R Z7715 u25 25) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4912,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5833,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R Z6990 u25 25) u89 89),(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,Z3663⟩⟩,⟨⟨⟨Z160,Z4046,Z160,Z160⟩,⟨Z1180,Z5189,Z1180,Z1180⟩,⟨(R u112 Z2065 112),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,(R (R Z7358 u75 75) u119 119),Z3006,Z3006⟩⟩,⟨⟨Z335,Z4322,Z335,Z335⟩,⟨(R u32 Z1430 32),Z5460,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z6519 u25 25) u89 89) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3222,(R Z7548 u119 119),Z3222,Z3222⟩⟩,⟨⟨Z650,Z4670,Z650,Z650⟩,⟨(R u96 Z1603 96),Z5676,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R (R Z6782 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3454,Z7747,Z3454,Z3454⟩⟩,⟨⟨Z926,Z5025,Z926,Z926⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5869,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 Z2674 116),(R Z7061 u75 75),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3756⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4110,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1218 32),Z5257,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2121,Z6322,Z2121,Z2121⟩,⟨(R Z3049 u115 115),(R (R Z7412 u25 25) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z380,Z4390,Z380,Z380⟩,⟨(R u21 Z1481 21),Z5499,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2308,Z6568,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7587 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u10 Z677 10),Z4742,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u96 Z1648 96),Z5727,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R Z6844 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3519⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5065,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1919 u97 97),Z5992,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u51 Z2792 51),Z7105,(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4178,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1325,Z5283,Z1325,Z1325⟩,⟨Z2167,(R Z6382 u118 118),Z2167,Z2167⟩,⟨Z3115,Z7446,Z3115,Z3115⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4454,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1530 32),Z5561,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,(R (R Z6676 u118 118) u119 119),Z2333,Z2333⟩,⟨Z3333,(R (R Z7623 u118 118) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z747,Z4822,Z747,Z747⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5794,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R (R Z6948 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3616⟩,⟨⟨(R u116 Z1031 116),Z5106,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1954,Z6050,Z1954,Z1954⟩,⟨(R u113 Z2921 113),(R Z7153 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3978,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5157,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2035 48),Z6142,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2989,(R Z7330 u75 75),Z2989,Z2989⟩⟩,⟨⟨Z299,Z4270,Z299,Z299⟩,⟨(R Z1408 u89 89),Z5427,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u99 Z2229 99),Z6444,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3176,(R (R Z7521 u25 25) u89 89),Z3176,Z3176⟩⟩,⟨⟨(R Z617 u74 74),Z4594,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1575 32),Z5623,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),(R (R Z6737 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3420,(R (R (R Z7724 u25 25) u89 89) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4926,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,Z5845,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6999,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3670⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4062,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5211,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2073 112),(R (R Z6274 u75 75) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u51 Z3016 51),(R Z7374 u75 75),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z347 u67 67),Z4338,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1444 96),Z5473,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),(R (R Z6526 u25 25) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3234,(R (R Z7557 u118 118) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z654,Z4686,Z654,Z654⟩,⟨(R u96 Z1607 96),Z5697,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),Z6804,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3462,(R (R Z7759 u118 118) u119 119),Z3462,Z3462⟩⟩,⟨⟨Z933,Z5051,Z933,Z933⟩,⟨(R u116 Z1864 116),(R Z5934 u118 118),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z7071 u25 25) u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4126,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1232 96),Z5262,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2131 u97 97),(R Z6334 u119 119),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3077 u52 52),(R Z7419 u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z389,Z4406,Z389,Z389⟩,⟨Z1508,Z5506,Z1508,Z1508⟩,⟨Z2313,(R Z6616 u119 119),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7593 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z706,Z4754,Z706,Z706⟩,⟨(R u96 Z1652 96),Z5743,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R Z6865 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3525⟩,⟨⟨Z992,Z5069,Z992,Z992⟩,⟨Z1924,(R Z6010 u118 118),Z1924,Z1924⟩,⟨Z2797,(R (R (R Z7123 u25 25) u89 89) u118 118),Z2797,Z2797⟩,Z3832⟩⟩,⟨⟨⟨Z283,Z4194,Z283,Z283⟩,⟨Z1351,Z5293,Z1351,Z1351⟩,⟨Z2179,Z6392,Z2179,Z2179⟩,⟨Z3132,(R Z7480 u118 118),Z3132,Z3132⟩⟩,⟨⟨Z517,Z4482,Z517,Z517⟩,⟨(R u32 Z1534 32),Z5565,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,(R Z6688 u118 118),Z2338,Z2338⟩,⟨Z3341,(R (R (R Z7693 u25 25) u89 89) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z765,Z4854,Z765,Z765⟩,⟨Z1752,Z5804,Z1752,Z1752⟩,⟨(R u112 Z2481 112),(R Z6955 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3620⟩,⟨⟨(R u21 Z1044 21),Z5122,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1963,Z6064,Z1963,Z1963⟩,⟨(R u113 Z2933 113),(R (R Z7163 u118 118) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z5137,Z1095,Z1095⟩,⟨(R Z1976 u118 118),(R Z6084 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2959,(R (R (R Z7309 u25 25) u75 75) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z288,Z4222,Z288,Z288⟩,⟨(R (R Z1358 u74 74) u89 89),Z5306,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2187 u74 74),(R (R Z6406 u25 25) u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3145,Z7493,Z3145,Z3145⟩⟩,⟨⟨(R Z533 u9 9),Z4502,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1549 96),Z5584,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2343,Z6704,Z2343,Z2343⟩,⟨Z3384,(R (R (R Z7707 u25 25) u89 89) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z774,Z4900,Z774,Z774⟩,⟨(R Z1759 u97 97),Z5812,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2487 112),(R Z6967 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,Z5163,Z1148,Z1148⟩,⟨(R u48 Z2045 48),Z6160,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2995,(R (R (R (R Z7348 u25 25) u75 75) u89 89) u118 118),Z2995,Z2995⟩⟩,⟨⟨Z319,Z4294,Z319,Z319⟩,⟨Z1413,Z5436,Z1413,Z1413⟩,⟨(R u48 Z2248 48),(R (R Z6504 u25 25) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3191,Z7528,Z3191,Z3191⟩⟩,⟨⟨Z634,Z4634,Z634,Z634⟩,⟨(R u32 Z1580 32),Z5648,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R Z6744 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,(R (R (R Z7729 u25 25) u89 89) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4971,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u99 Z1846 99),Z5858,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7019,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3701⟩⟩,⟨⟨⟨Z182,Z4082,Z182,Z182⟩,⟨(R u32 Z1203 32),Z5227,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6284 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R (R Z7393 u75 75) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z353,Z4362,Z353,Z353⟩,⟨(R u96 Z1452 96),Z5480,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),Z6540,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3260,(R (R Z7578 u25 25) u89 89),Z3260,Z3260⟩⟩,⟨⟨Z666,Z4718,Z666,Z666⟩,⟨(R u32 Z1632 32),Z5707,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),(R (R Z6831 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3491,(R (R Z7823 u118 118) u119 119),Z3491,Z3491⟩⟩,⟨⟨(R u51 Z945 51),Z5058,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5956,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2748,(R Z7091 u119 119),Z2748,Z2748⟩,Z3813⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4146,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1242 96),Z5267,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,Z6348,Z2144,Z2144⟩,⟨(R u116 Z3092 116),(R (R Z7437 u25 25) u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z405,Z4426,Z405,Z405⟩,⟨(R (R Z1517 u85 85) u89 89),Z5534,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2319,(R Z6636 u118 118),Z2319,Z2319⟩,⟨Z3322,(R Z7608 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R Z723 u74 74),Z4773,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1657 96),Z5749,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2467 48),(R (R Z6928 u75 75) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3564⟩,⟨⟨Z1018,Z5083,Z1018,Z1018⟩,⟨Z1931,Z6028,Z1931,Z1931⟩,⟨Z2840,Z7129,Z2840,Z2840⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3880,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R u21 Z1102 21),Z5142,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u99 Z2004 99),Z6100,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7316 u75 75) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z292,Z4242,Z292,Z292⟩,⟨Z1378,Z5312,Z1378,Z1378⟩,⟨Z2205,Z6422,Z2205,Z2205⟩,⟨Z3154,(R (R Z7512 u25 25) u89 89),Z3154,Z3154⟩⟩,⟨⟨Z565,Z4526,Z565,Z565⟩,⟨(R u96 Z1559 96),Z5591,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2347,Z6718,Z2347,Z2347⟩,⟨Z3393,(R (R Z7711 u25 25) u89 89),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4904,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1763 u97 97),Z5816,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2515 113),(R (R (R Z6987 u25 25) u89 89) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3658⟩⟩,⟨⟨⟨Z151,Z4022,Z151,Z151⟩,⟨(R u21 Z1164 21),Z5184,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2058 112),(R Z6234 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,(R (R (R Z7352 u25 25) u75 75) u89 89),Z2999,Z2999⟩⟩,⟨⟨(R Z326 u5 5),Z4310,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1424 32),Z5455,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2255 48),(R (R (R Z6516 u25 25) u89 89) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3208 u118 118),(R Z7542 u119 119),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z645,Z4658,Z645,Z645⟩,⟨(R u96 Z1600 96),Z5671,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z6771 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3449,Z7741,Z3449,Z3449⟩⟩,⟨⟨Z920,Z5007,Z920,Z920⟩,⟨(R u99 Z1851 99),Z5864,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u116 Z2671 116),(R Z7055 u75 75),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3716⟩⟩,⟨⟨⟨Z187,Z4098,Z187,Z187⟩,⟨(R u32 Z1212 32),Z5242,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2112,(R (R Z6307 u25 25) u89 89),Z2112,Z2112⟩,⟨Z3044,(R Z7406 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z377,Z4378,Z377,Z377⟩,⟨Z1466,Z5491,Z1466,Z1466⟩,⟨Z2303,(R Z6556 u119 119),Z2303,Z2303⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7584 u25 25) u89 89) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z670,Z4734,Z670,Z670⟩,⟨(R u96 Z1645 96),Z5721,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),(R (R Z6836 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3510⟩,⟨⟨Z967,Z5062,Z967,Z967⟩,⟨Z1905,(R (R Z5985 u25 25) u89 89),Z1905,Z1905⟩,⟨(R (R Z2756 u50 50) u53 53),Z7100,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3824⟩⟩,⟨⟨⟨Z263,Z4166,Z263,Z263⟩,⟨Z1307,Z5280,Z1307,Z1307⟩,⟨Z2153,Z6370,Z2153,Z2153⟩,⟨Z3105,(R (R Z7442 u25 25) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u10 Z472 10),Z4442,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1521 32),Z5554,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,Z6648,Z2329,Z2329⟩,⟨Z3327,(R Z7614 u119 119),Z3327,Z3327⟩⟩,⟨⟨Z738,Z4804,Z738,Z738⟩,⟨(R (R Z1733 u33 33) u50 50),Z5788,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z6939,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3613⟩,⟨⟨(R u116 Z1025 116),Z5097,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1946,Z6042,Z1946,Z1946⟩,⟨(R Z2866 u52 52),(R Z7147 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,Z5146,Z1133,Z1133⟩,⟨(R u99 Z2016 99),(R (R Z6126 u25 25) u89 89),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2984,(R Z7325 u75 75),Z2984,Z2984⟩⟩,⟨⟨Z296,Z4258,Z296,Z296⟩,⟨Z1395,Z5417,Z1395,Z1395⟩,⟨(R u99 Z2223 99),(R Z6435 u119 119),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3158,(R (R (R Z7518 u25 25) u89 89) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4550,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨Z1572,Z5603,Z1572,Z1572⟩,⟨(R u48 Z2351 48),(R Z6732 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3399,(R (R Z7716 u25 25) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4916,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5834,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z6991 u25 25) u89 89),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3665⟩⟩,⟨⟨⟨Z161,Z4050,Z161,Z161⟩,⟨Z1191,Z5192,Z1191,Z1191⟩,⟨(R u112 Z2067 112),(R (R (R Z6251 u25 25) u75 75) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z3007 51),(R Z7359 u75 75),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z336,Z4326,Z336,Z336⟩,⟨(R u32 Z1431 32),Z5461,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z6520 u25 25) u89 89) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3225,Z7549,Z3225,Z3225⟩⟩,⟨⟨Z651,Z4674,Z651,Z651⟩,⟨(R u96 Z1604 96),Z5678,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R (R Z6795 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3455,(R Z7749 u118 118),Z3455,Z3455⟩⟩,⟨⟨Z927,Z5026,Z927,Z927⟩,⟨(R u116 Z1856 116),Z5870,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7064 u75 75) u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3758⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4114,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1219 32),Z5258,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2122,Z6324,Z2122,Z2122⟩,⟨(R Z3051 u115 115),Z7415,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z382,Z4394,Z382,Z382⟩,⟨(R u21 Z1486 21),Z5501,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2309,Z6602,Z2309,Z2309⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7589,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u10 Z678 10),Z4743,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1649 96),Z5728,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z6846,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3521⟩,⟨⟨Z989,Z5066,Z989,Z989⟩,⟨(R Z1920 u97 97),Z5998,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u51 Z2794 51),(R (R Z7118 u25 25) u89 89),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4182,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u10 Z1327 10),Z5284,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2168,(R Z6384 u118 118),Z2168,Z2168⟩,⟨Z3121,(R Z7448 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4458,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1531 32),Z5562,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,(R Z6680 u118 118),Z2334,Z2334⟩,⟨Z3335,(R (R Z7689 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z748,Z4831,Z748,Z748⟩,⟨Z1749,Z5796,Z1749,Z1749⟩,⟨(R u112 Z2478 112),Z6949,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3617⟩,⟨⟨(R u116 Z1034 116),Z5107,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1955,Z6052,Z1955,Z1955⟩,⟨(R u113 Z2924 113),(R Z7154 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3982,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5158,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2038 48),(R Z6150 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2990,(R Z7331 u75 75),Z2990,Z2990⟩⟩,⟨⟨Z300,Z4274,Z300,Z300⟩,⟨(R (R Z1409 u75 75) u89 89),Z5429,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u99 Z2232 99),Z6448,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3181,Z7523,Z3181,Z3181⟩⟩,⟨⟨Z618,Z4602,Z618,Z618⟩,⟨(R u32 Z1576 32),Z5624,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z6738,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,(R (R (R Z7725 u25 25) u89 89) u118 118),Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4929,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1842 u35 35) u52 52),Z5848,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u113 Z2557 113),(R Z7011 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4066,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5213,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2074 112),(R (R Z6276 u75 75) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,(R Z7375 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R Z348 u67 67),Z4342,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1445 96),Z5476,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),(R (R Z6528 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3235,(R Z7559 u118 118),Z3235,Z3235⟩⟩,⟨⟨Z656,Z4690,Z656,Z656⟩,⟨(R u96 Z1608 96),Z5702,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R (R Z6807 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3463,(R Z7760 u118 118),Z3463,Z3463⟩⟩,⟨⟨Z934,Z5053,Z934,Z934⟩,⟨Z1871,Z5946,Z1871,Z1871⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7082,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1235 96),Z5263,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2133 u97 97),(R Z6336 u119 119),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3078 u52 52),Z7421,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z392,Z4410,Z392,Z392⟩,⟨(R (R Z1513 u85 85) u89 89),Z5507,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2314,Z6620,Z2314,Z2314⟩,⟨Z3317,Z7594,Z3317,Z3317⟩⟩,⟨⟨Z707,Z4757,Z707,Z707⟩,⟨(R u96 Z1653 96),Z5744,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z6887,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3528⟩,⟨⟨(R Z1014 u52 52),Z5070,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1925,(R Z6012 u118 118),Z1925,Z1925⟩,⟨(R u51 Z2804 51),(R (R (R Z7124 u25 25) u89 89) u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3842⟩⟩,⟨⟨⟨Z284,Z4198,Z284,Z284⟩,⟨(R (R Z1354 u74 74) u89 89),Z5298,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2183,Z6396,Z2183,Z2183⟩,⟨Z3133,(R Z7482 u118 118),Z3133,Z3133⟩⟩,⟨⟨Z518,Z4486,Z518,Z518⟩,⟨(R u32 Z1535 32),Z5579,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R Z6692 u119 119),Z2339,Z2339⟩,⟨Z3352,(R (R Z7694 u25 25) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z766,Z4868,Z766,Z766⟩,⟨Z1753,Z5805,Z1753,Z1753⟩,⟨(R u112 Z2482 112),(R (R Z6960 u25 25) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3632⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5123,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1968,Z6070,Z1968,Z1968⟩,⟨(R u113 Z2936 113),(R Z7168 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3872⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30816 ok30816)
