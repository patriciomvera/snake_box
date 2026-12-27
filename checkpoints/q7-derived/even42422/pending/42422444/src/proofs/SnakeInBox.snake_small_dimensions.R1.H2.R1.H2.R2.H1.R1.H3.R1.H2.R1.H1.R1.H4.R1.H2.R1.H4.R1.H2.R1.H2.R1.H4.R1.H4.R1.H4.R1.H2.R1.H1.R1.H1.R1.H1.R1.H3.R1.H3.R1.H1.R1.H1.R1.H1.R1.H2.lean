import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29368 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 107214867251230) (lf 1204363) (lf 1204363)) (node (lf 4094074931) (lf 1116994974384062518) (lf 4094074931) (lf 4094074931)) (node (lf 134704738771141) (lf 82472901722126) (lf 134704738771141) (lf 134704738771141)) (node (lf 136904835801273) (lf 111063828742218) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 114908697059465) (lf 981883685752750132) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107741) (lf 107761669251086) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 7748380190965030502422) (lf 67626072694811) (lf 67626072694811)) (lf 3424537)) (node (node (lf 102815008776331) (lf 1135024764781297750) (lf 102815008776331) (lf 102815008776331)) (node (lf 47834058006599) (lf 134153572876321) (lf 47834058006599) (lf 47834058006599)) (node (lf 1597603) (lf 945863684222763034) (lf 1597603) (lf 1597603)) (lf 3539279)) (node (node (lf 1384489) (lf 9371756723147742019612) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 15838806124) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177937) (lf 135255500439656) (lf 16175177937) (lf 16175177937)) (lf 878285499884830736))) (node (node (node (lf 10403029131) (lf 102265857007656) (lf 10403029131) (lf 10403029131)) (node (lf 34638307581975) (lf 1135039059975962736) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 9529868302) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419804) (lf 9076897092324469669996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 434205) (lf 1116992774085738550) (lf 434205) (lf 434205)) (node (lf 8523341871) (lf 88520753365014) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 909809593067388950) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 103364831715482) (lf 5829873768000938803216) (lf 103364831715482) (lf 103364831715482)) (node (lf 119310502125765) (lf 141300801159242) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957033337000) (lf 108862791794726) (lf 131957033337000) (lf 131957033337000)) (lf 3490145)) (node (node (lf 163834346455083) (lf 837761900271173662) (lf 163834346455083) (lf 163834346455083)) (node (lf 8191291231262545068174) (lf 13154451506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407238955171892) (lf 1098986072358944806) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 1080953530431176720))) (node (node (node (lf 918828892453732493) (lf 918828892922937388) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655849) (lf 9372081013107238862932) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 7748542316153569624078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153061708849987774)) (node (node (lf 100615985488019) (lf 918844288233209928) (lf 100615985488019) (lf 100615985488019)) (node (lf 1056831) (lf 2105540) (lf 1056831) (lf 1056831)) (node (lf 17114587355) (lf 945838393307840534) (lf 17114587355) (lf 17114587355)) (lf 3227955)) (node (node (lf 87421577519247) (lf 7600761203478323494936) (lf 87421577519247) (lf 87421577519247)) (node (lf 1663051) (lf 13154484360) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 16509747242) (lf 68726792233005) (lf 68726792233005)) (lf 3539313)) (node (node (lf 11879702671) (lf 1080966175754420254) (lf 11879702671) (lf 11879702671)) (node (lf 14027432137) (lf 1044950571398529106) (lf 14027432137) (lf 14027432137)) (node (lf 66528440148023) (lf 909835981346619434) (lf 66528440148023) (lf 66528440148023)) (lf 918823944382414872))) (node (node (node (lf 113810124955787) (lf 981880387217866798) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416524441) (lf 134151224230004) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 91269531746326) (lf 16711885015) (lf 16711885015)) (lf 3547567)) (node (node (lf 7969822190145161576584) (lf 981897979403911246) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515681) (lf 17248583722) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 747682203894595610) (lf 1827033) (lf 1827033)) (lf 3342663)) (node (node (lf 270361) (lf 6420178592157042720796) (lf 270361) (lf 270361)) (node (lf 1495254456089575501) (lf 909809597228335126) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 17114734767) (lf 1605754) (lf 17114734767) (lf 17114734767)) (lf 3277179)) (node (node (lf 7583703057) (lf 8855401020266358947884) (lf 7583703057) (lf 7583703057)) (node (lf 120410819158163) (lf 14094008402) (lf 120410819158163) (lf 120410819158163)) (node (lf 1144050111280234678) (lf 115461874925618) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 107214867234844)))) (node (node (node (node (lf 1597587) (lf 954852741804097566) (lf 1597587) (lf 1597587)) (node (lf 134153036562613) (lf 1135019268766662732) (lf 134153036562613) (lf 134153036562613)) (node (lf 134154714497220) (lf 9076473702282449567758) (lf 134154714497220) (lf 134154714497220)) (node (lf 9445854497302006923448) (lf 135253084553334) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7674638256168252850316) (lf 1135006073083625524) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091067) (lf 1044913185855119374) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 9076545764274534137878) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 1144034165206794330) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 179226167279687) (lf 17248583802) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528037642281) (lf 7748524308352129875994) (lf 66528037642281) (lf 66528037642281)) (lf 3293523)) (node (node (lf 97318121824393) (lf 927843788289327132) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912858267791) (lf 91268592320550) (lf 114912858267791) (lf 114912858267791)) (node (lf 16174948529) (lf 909818389160345638) (lf 16174948529) (lf 16174948529)) (lf 756694357259911184))) (node (node (node (lf 13624369291) (lf 954855490918711336) (lf 13624369291) (lf 13624369291)) (node (lf 105015642742935) (lf 1144052856300486780) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068499) (lf 115458251046926) (lf 135804653068499) (lf 135804653068499)) (lf 139104664527037)) (node (node (lf 1237015) (lf 109964250529864) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 891797393312587802) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 891820488425783318) (lf 6376087639) (lf 6376087639)) (lf 3375401)) (node (node (lf 17044242358287) (lf 7600761199080276983824) (lf 17044242358287) (lf 17044242358287)) (node (lf 128107668906183) (lf 115459526443090) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742795) (lf 129753513033766) (lf 7315742795) (lf 7315742795)) (lf 3195235)) (node (node (lf 130304812884109) (lf 837765198806106142) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965263) (lf 129751499767858) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028053) (lf 7748524314949199642662) (lf 139104933028053) (lf 139104933028053)) (lf 878287699444989976))) (node (node (node (lf 43433863553039) (lf 981891932693938220) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639449) (lf 9298276025712291807322) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 945833995261329422) (lf 5973401685) (lf 5973401685)) (lf 1056889)) (node (node (lf 963857191877664914) (lf 981894680869027912) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 401441) (lf 17248698450) (lf 401441) (lf 401441)) (node (lf 14967038111) (lf 91269800181786) (lf 14967038111) (lf 14967038111)) (lf 3359031)) (node (node (lf 122606218076303) (lf 8855211858086892765208) (lf 122606218076303) (lf 122606218076303)) (node (lf 1486246157188972619) (lf 9530572814) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139104127639757) (lf 13556596786) (lf 139104127639757) (lf 139104127639757)) (lf 3252619)) (node (node (lf 12819226767) (lf 7896161313535881281566) (lf 12819226767) (lf 12819226767)) (node (lf 14027399313) (lf 9530605582) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537855774774) (lf 1062960569982205994) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 963859940656201752))) (node (node (node (lf 927837190414786698) (lf 1135002774548742190) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 104466222637210) (lf 1319052) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368537) (lf 108861718052886) (lf 14564368537) (lf 14564368537)) (lf 3293455)) (node (node (lf 155033153011739) (lf 1144027565989544014) (lf 155033153011739) (lf 155033153011739)) (node (lf 2105505) (lf 141303082745898) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 9076545766473557393434) (lf 1777873) (lf 1777873)) (lf 3539273)) (node (node (lf 1319065) (lf 7895918118056491204636) (lf 1319065) (lf 1319065)) (node (lf 112713566560397) (lf 82472499888150) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114456239) (lf 134153707094086) (lf 17114456239) (lf 17114456239)) (lf 3416479)) (node (node (lf 16174686383) (lf 1135009372356706350) (lf 16174686383) (lf 16174686383)) (node (lf 8929206034056162730178) (lf 1147002) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445950812216) (lf 1098987168514752562) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 954852741669879836)))) (node (node (node (node (lf 110512261177481) (lf 1080953531370700830) (lf 110512261177481) (lf 110512261177481)) (node (lf 134153036562613) (lf 1080981570796257366) (lf 134153036562613) (lf 134153036562613)) (node (lf 47834326425623) (lf 693632411296284686) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702428837122228314) (lf 9076743949046417866822) (lf 1702428837122228314) (lf 1702428837122228314))) (node (node (lf 14161207443) (lf 918834390481076278) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 17248206870) (lf 12684992669) (lf 12684992669)) (node (lf 122060489179290) (lf 909809593067323414) (lf 122060489179290) (lf 122060489179290)) (lf 3391773)) (node (node (lf 8043618172539877081226) (lf 1144046259834699888) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 113263121064130) (lf 1062958374515998790) (lf 113263121064130) (lf 113263121064130)) (node (lf 1621357445551554600) (lf 909811795312066586) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3473751)) (node (node (lf 828759099802173576) (lf 1080966175620202524) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 113813078204559) (lf 945847190340386854) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 1107976775717437478) (lf 16577880275) (lf 16577880275)) (lf 819744752043212816))) (node (node (node (lf 95118293049483) (lf 1116985077504344104) (lf 95118293049483) (lf 95118293049483)) (node (lf 855785096552431766) (lf 9372081006510169096264) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804116164759) (lf 9530458126) (lf 135804116164759) (lf 135804116164759)) (lf 140754468831420)) (node (node (lf 47832447049751) (lf 117660227756118) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 1157552657918656538) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 107762206851094) (lf 6376054863) (lf 6376054863)) (lf 3260715)) (node (node (lf 52231030431771) (lf 837756401773428752) (lf 52231030431771) (lf 52231030431771)) (node (lf 128107668906181) (lf 1157559260491448428) (lf 128107668906181) (lf 128107668906181)) (node (lf 7181262891) (lf 409642) (lf 7181262891) (lf 7181262891)) (lf 3342691)) (node (node (lf 1062952877965025420) (lf 837769596852682782) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436448785) (lf 127556503273576) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982863572) (lf 9076743931454231822374) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 774708756306296856))) (node (node (node (lf 1216014783430770703) (lf 810743601377476654) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639513) (lf 17248583713) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 693636808805924886) (lf 5973385289) (lf 5973385289)) (lf 2105593)) (node (node (lf 1253401) (lf 1144024267454660680) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 17248993398) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 108861986488346) (lf 778333) (lf 778333)) (lf 3440961)) (node (node (lf 7010483411371519295630) (lf 7896017195049270280216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8634058124478226456770) (lf 1044913188003184654) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507057627309) (lf 16375513138) (lf 132507057627309) (lf 132507057627309)) (lf 3424633)) (node (node (lf 3288719401) (lf 1135009371954053160) (lf 3288719401) (lf 3288719401)) (node (lf 50033618231379) (lf 10335911962) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672215) (lf 115456908869674) (lf 140204444672215) (lf 140204444672215)) (lf 1134996726496591896))) (node (node (node (lf 1225005489071464462) (lf 102266662314036) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 12617998490) (lf 17248583820) (lf 12617998490) (lf 12617998490)) (node (lf 9150562459341049888920) (lf 134150485868566) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3457297)) (node (node (lf 102815008792731) (lf 1080980469741125716) (lf 102815008792731) (lf 102815008792731)) (node (lf 1663171) (lf 111055640870945) (lf 1663171) (lf 1663171)) (node (lf 1712289) (lf 945840589646413850) (lf 1712289) (lf 1712289)) (lf 3293515)) (node (node (lf 30239724216359) (lf 837761900136955932) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062963875027697860) (lf 11141185574) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139654084542638) (lf 127556905664586) (lf 139654084542638) (lf 139654084542638)) (lf 3359103)) (node (node (lf 11879653521) (lf 981886985428484148) (lf 11879653521) (lf 11879653521)) (node (lf 8929206034056095482002) (lf 129751768203306) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554777) (lf 111058862293042) (lf 136905775554777) (lf 136905775554777)) (lf 1116982328255512604)))) (node (node (node (node (lf 109962438246537) (lf 783718705078321192) (lf 109962438246537) (lf 109962438246537)) (node (lf 34638307680279) (lf 1117012566838542426) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215052822) (lf 9076491716680959082510) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084797) (lf 945866980610162762) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5704491033) (lf 963877534855512118) (lf 5704491033) (lf 5704491033)) (node (lf 4228309039) (lf 1157536164975558678) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 1107967979624415254) (lf 8389369947) (lf 8389369947)) (lf 3440927)) (node (node (lf 6241624093) (lf 1144052856904466556) (lf 6241624093) (lf 6241624093)) (node (lf 57730333745223) (lf 1157552661139882058) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789159081) (lf 1107970178916728858) (lf 132506789159081) (lf 132506789159081)) (lf 3375457)) (node (node (lf 1044936280432255112) (lf 8855401011470265925660) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14966972615) (lf 91268592910374) (lf 14966972615) (lf 14966972615)) (node (lf 68727597867061) (lf 945847186716246054) (lf 68727597867061) (lf 68727597867061)) (lf 918823943845543952))) (node (node (node (lf 774704907479523466) (lf 810742501865848876) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 9076653869361651826838) (lf 9372026965513663807564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 945833992576712718) (lf 135804116066455) (lf 135804116066455)) (lf 14093889002893577273406)) (node (node (lf 100615582834835) (lf 136351925428344) (lf 100615582834835) (lf 100615582834835)) (node (lf 9371806279240076607646) (lf 344097) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6375989279) (lf 7748542320551616135190) (lf 6375989279) (lf 6375989279)) (lf 3359023)) (node (node (lf 86441664234464075638292494) (lf 6346382606463792283672) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 128107668906121) (lf 1157560360539963508) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 14093533226) (lf 1941613) (lf 1941613)) (lf 3441009)) (node (node (lf 34637770743847) (lf 927843788423544862) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448525) (lf 1062958372838277190) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982617780) (lf 111055640870954) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 819744752580083736))) (node (node (node (lf 96217938927759) (lf 918829992434565166) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622839) (lf 1319048) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 7453178242589612261398) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 119309428007063) (lf 981896882039767116) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548465) (lf 891803990382395425) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 129752707727386) (lf 761937) (lf 761937)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 981886983549435928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8634058124478159274122) (lf 747680010642702358) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135037413930401964) (lf 13557596234) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3539321)) (node (node (lf 3288702993) (lf 8855256905078282829868) (lf 3288702993) (lf 3288702993)) (node (lf 185823505596499) (lf 1146930) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310192311) (lf 134148606820394) (lf 140204310192311) (lf 140204310192311)) (lf 783715955829489692))) (node (node (node (lf 1225023082331373585) (lf 954862087988478004) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 4094074909) (lf 693632416597884942) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 747680004871340054) (lf 67626206978075) (lf 67626206978075)) (lf 3277079)) (node (node (lf 102814874558603) (lf 981902377450422358) (lf 102814874558603) (lf 102814874558603)) (node (lf 112163609419970) (lf 141300801765450) (lf 112163609419970) (lf 112163609419970)) (node (lf 1925315) (lf 909811792090644506) (lf 1925315) (lf 1925315)) (lf 3490125)) (node (node (lf 100617059377319) (lf 7379508363183486566428) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 13288669254) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188794928) (lf 13556990026) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3473791)) (node (node (lf 168228903354419) (lf 9371900851529957670964) (lf 168228903354419) (lf 168228903354419)) (node (lf 7852433491) (lf 13154484346) (lf 7852433491) (lf 7852433491)) (node (lf 136905775325369) (lf 135248118464562) (lf 136905775325369) (lf 136905775325369)) (lf 783715955963707422))))) (node (node (node (node (node (lf 1335435) (lf 900809546275553310) (lf 1335435) (lf 1335435)) (node (lf 64325524299827) (lf 9372080996614564446262) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098997070630109380) (lf 675618012786769934) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812360920) (lf 1098993770953605202) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 114910844559503) (lf 981891933230809140) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685107381) (lf 891790796242821134) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 8560036930209727168534) (lf 67626072629275) (lf 67626072629275)) (lf 3473689)) (node (node (lf 120407194820747) (lf 1144031964036055126) (lf 120407194820747) (lf 120407194820747)) (node (lf 1468220762757857351) (lf 141303620337780) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 133056612024482) (lf 1107993270808395802) (lf 133056612024482) (lf 133056612024482)) (lf 3195219)) (node (node (lf 1333096279248805926) (lf 837769596718465052) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 14027448523) (lf 16375677044) (lf 14027448523) (lf 14027448523)) (node (lf 16175177905) (lf 134156257230956) (lf 16175177905) (lf 16175177905)) (lf 878287698908119056))) (node (node (node (lf 13624254603) (lf 900812295390167080) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 1144046259230720112) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 13154500622) (lf 119311441649815) (lf 119311441649815)) (lf 114852675792889672658288700)) (node (node (lf 696349) (lf 1135007172595253302) (lf 696349) (lf 696349)) (node (lf 8523341855) (lf 10805788698) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 945838390623223830) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 846764701413228684) (lf 6420169578360718196752) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 128106595147973) (lf 1157552661676752978) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355079848104) (lf 111061815083046) (lf 136355079848104) (lf 136355079848104)) (lf 3514795)) (node (node (lf 1417261) (lf 6420241643651337650206) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 108860778528818) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 1107993271613702182) (lf 139104933028083) (lf 139104933028083)) (lf 1116982327450206224))) (node (node (node (lf 1171471) (lf 927836092177694764) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 8855419057754612645974) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 9076707889463073259534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105473)) (node (node (lf 118209782145171) (lf 927851485340483656) (lf 118209782145171) (lf 118209782145171)) (node (lf 499761) (lf 17248600134) (lf 499761) (lf 499761)) (node (lf 14967070879) (lf 9076861016248450646038) (lf 14967070879) (lf 14967070879)) (lf 3277107)) (node (node (lf 105014032031895) (lf 7895909108658213191704) (lf 105014032031895) (lf 105014032031895)) (node (lf 50033081294923) (lf 127552745177192) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788191944845393964) (lf 999466) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3178869)) (node (node (lf 105015105872015) (lf 1116994972773449758) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 1108013060809736296) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 108859839004714) (lf 69826975031351) (lf 69826975031351)) (lf 927831143637172248))) (node (node (node (lf 113811198828687) (lf 981891932828155950) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622825) (lf 10805641338) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 10066673686) (lf 14564384921) (lf 14564384921)) (lf 3383707)) (node (node (lf 972878685320454280) (lf 1080977171206242382) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105529) (lf 141300532297770) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 882796796764799002) (lf 1827025) (lf 1827025)) (lf 3424585)) (node (node (lf 270353) (lf 837756402578735132) (lf 270353) (lf 270353)) (node (lf 114912724082885) (lf 1044917586049695766) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174932143) (lf 111063962566726) (lf 16174932143) (lf 16174932143)) (lf 3309947)) (node (node (lf 11879702701) (lf 9372026947921477763116) (lf 11879702701) (lf 11879702701)) (node (lf 133604958691475) (lf 15838838892) (lf 133604958691475) (lf 133604958691475)) (node (lf 2039929) (lf 135253084520498) (lf 2039929) (lf 2039929)) (lf 900809546141335580)))) (node (node (node (node (lf 106663500726410) (lf 954870333990141982) (lf 106663500726410) (lf 106663500726410)) (node (lf 134153036562613) (lf 981897980947415118) (lf 134153036562613) (lf 134153036562613)) (node (lf 134154915848388) (lf 675618017618608142) (lf 134154915848388) (lf 134154915848388)) (node (lf 9445854496202495295672) (lf 7748542346939895201862) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7674638256168252850312) (lf 1144013272338382900) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058221) (lf 1062927584633036814) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 747680009703178262) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 8043618172539944263826) (lf 1117024659922944112) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 179226167328839) (lf 909835981346619425) (lf 179226167328839) (lf 179226167328839)) (node (lf 62129453998121) (lf 9076689881661633511450) (lf 62129453998121) (lf 62129453998121)) (lf 3342675)) (node (node (lf 128104447402121) (lf 954865386053599260) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448463) (lf 107763280707622) (lf 14027448463) (lf 14027448463)) (node (lf 9445818463007429755056) (lf 1044926379994726438) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 774708755769425936))) (node (node (node (lf 86321394720907) (lf 963862690173468712) (lf 86321394720907) (lf 86321394720907)) (node (lf 135802505322663) (lf 8855355999663247949896) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 127552879132686) (lf 122609976631447) (lf 122609976631447)) (lf 140754468897004)) (node (node (lf 30238650343447) (lf 112162669617228) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 909811792090505242) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 945863683954327574) (lf 6376087631) (lf 6376087631)) (lf 3424553)) (node (node (lf 34636696870935) (lf 7822122127965194256400) (lf 34636696870935) (lf 34636696870935)) (node (lf 119310502125705) (lf 141301338030162) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742763) (lf 134151559610406) (lf 7315742763) (lf 7315742763)) (lf 3228003)) (node (node (lf 103365905588364) (lf 7527055295275178770462) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465169) (lf 135249057988658) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 9076689888258703278118) (lf 139104933028021) (lf 139104933028021)) (lf 734173610880778264))) (node (node (node (lf 43433863667727) (lf 1080958479508570156) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639541) (lf 9372081016405773746266) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 1107963581846962190) (lf 5973401673) (lf 5973401673)) (lf 1056881)) (node (node (lf 963870386017198226) (lf 1080973872671359048) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 96718788214909369626001440) (lf 17248878696) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 10335109146) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 122608365592731) (lf 7379508360984463310872) (lf 122608365592731) (lf 122608365592731)) (node (lf 120410416455883) (lf 747675612596191246) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127639725) (lf 14093533234) (lf 139104127639725) (lf 139104127639725)) (lf 3277175)) (node (node (lf 855780697969049742) (lf 8855419026968287068190) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948497) (lf 1062927586781134862) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672243) (lf 1098989367538040874) (lf 140204444672243) (lf 140204444672243)) (lf 981874339165716504))) (node (node (node (lf 927837191354318991) (lf 1144009973803499566) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12752224443) (lf 1147009) (lf 12752224443) (lf 12752224443)) (node (lf 16711885001) (lf 111060741341206) (lf 16711885001) (lf 16711885001)) (lf 3375377)) (node (node (lf 155037179543579) (lf 963886879429279828) (lf 155037179543579) (lf 155037179543579)) (node (lf 9445588753034933305504) (lf 141303619682346) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 747682208726433818) (lf 2105561) (lf 2105561)) (lf 3195211)) (node (node (lf 1319057) (lf 8855148809891132719132) (lf 1319057) (lf 1319057)) (node (lf 130305886871693) (lf 10335879194) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654084772046) (lf 135253218738246) (lf 139654084772046) (lf 139654084772046)) (lf 3473789)) (node (node (lf 11879686313) (lf 1144016571611463726) (lf 11879686313) (lf 11879686313)) (node (lf 8043744303020015894674) (lf 91268860756006) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955258445145505848) (lf 1107994367903711282) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 954870333855924252)))) (node (node (node (node (lf 110512261243017) (lf 1134996726899245086) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 1135024766324801622) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 7305604285601620901902) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936633856090) (lf 945864781586907206) (lf 1702429936633856090) (lf 1702429936633856090))) (node (node (lf 14161240211) (lf 927841589735833654) (lf 14161240211) (lf 14161240211)) (node (lf 16980091053) (lf 107762206122006) (lf 16980091053) (lf 16980091053)) (node (lf 120410617757850) (lf 945838390623158294) (lf 120410617757850) (lf 120410617757850)) (lf 3473693)) (node (node (lf 1286173) (lf 1135043456478969976) (lf 1286173) (lf 1286173)) (node (lf 117661167575234) (lf 1157554859894734918) (lf 117661167575234) (lf 117661167575234)) (node (lf 1621361843598065704) (lf 9076743924857162055706) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3490135)) (node (node (lf 1044936280432255142) (lf 1116994972639232028) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14966972619) (lf 1044926382142717990) (lf 14966972619) (lf 14966972619)) (node (lf 135256306770130) (lf 91267652730918) (lf 135256306770130) (lf 135256306770130)) (lf 102265521307664))) (node (node (node (lf 112710479093899) (lf 1134999476013858856) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107989974287311014) (lf 8855401037858544992332) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068487) (lf 747675606824828942) (lf 135804653068487) (lf 135804653068487)) (lf 2089087)) (node (node (lf 1252030385236410391) (lf 119859251011674) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819226783) (lf 1157554856941944858) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 7453376400973216923670) (lf 8523604055) (lf 8523604055)) (lf 3309867)) (node (node (lf 34636696838159) (lf 981886983012565008) (lf 34636696838159) (lf 34636696838159)) (node (lf 119310502109321) (lf 1157560360003092588) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941739) (lf 1605674) (lf 1941739) (lf 1941739)) (lf 3211625)) (node (node (lf 129754989961356) (lf 7896026205547059920926) (lf 129754989961356) (lf 129754989961356)) (node (lf 7583965257) (lf 129755526529132) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982863540) (lf 945847189400862758) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 783715955561054232))) (node (node (node (lf 87420906365067) (lf 819750800632234030) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639157) (lf 141302814277665) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 693636809342795798) (lf 8120901717) (lf 8120901717)) (lf 2105585)) (node (node (lf 10330573028833030774806) (lf 927853684363739212) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564833) (lf 1319034) (lf 1564833) (lf 1564833)) (node (lf 778321) (lf 111061009776666) (lf 778321) (lf 778321)) (lf 3473729)) (node (node (lf 8191075032088930599054) (lf 9371756720948718764056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8043708269824413548682) (lf 1062927586512699406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135039063399416012) (lf 16509747250) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3449251)) (node (node (lf 3288719377) (lf 1144016571208810536) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846528083) (lf 107762475434010) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672183) (lf 127551536955434) (lf 140204444672183) (lf 140204444672183)) (lf 1144003925751349272))) (node (node (node (lf 1225023081257508878) (lf 900818892459933748) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 12752216218) (lf 141302814572648) (lf 12752216218) (lf 12752216218)) (node (lf 1794139) (lf 135249997512726) (lf 1794139) (lf 1794139)) (lf 3490065)) (node (node (lf 120407194837147) (lf 1117009266760155220) (lf 120407194837147) (lf 120407194837147)) (node (lf 1728707) (lf 141300800766002) (lf 1728707) (lf 1728707)) (node (lf 1153043564894748832) (lf 84670582964250) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3342667)) (node (node (lf 161631296618535) (lf 837764099160244252) (lf 161631296618535) (lf 161631296618535)) (node (lf 936861435992506508) (lf 1114154) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139653681889454) (lf 129755928952906) (lf 139653681889454) (lf 139653681889454)) (lf 3383707)) (node (node (lf 16174686377) (lf 7822320306140008218676) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 129751768203314) (lf 1744981) (lf 1744981)) (node (lf 136905775554745) (lf 1108000964973576242) (lf 136905775554745) (lf 136905775554745)) (lf 756694358199435294)))) (node (node (node (node (lf 109962438312073) (lf 878297596123529256) (lf 109962438312073) (lf 109962438312073)) (node (lf 30239992635415) (lf 1135026965348057178) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 693632416128122894) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019293) (lf 1062960570922008650) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 434201) (lf 981884785264377910) (lf 434201) (lf 434201)) (node (lf 4228309023) (lf 1062938032812687382) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 82471559708694) (lf 6241869853) (lf 6241869853)) (lf 3473695)) (node (node (lf 10478164998020239958042) (lf 5756068777307456864272) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12101532535098593321030) (lf 1157554860163170378) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136904835670185) (lf 11140415526) (lf 136904835670185) (lf 136904835670185)) (lf 3408225)) (node (node (lf 58827026571307) (lf 8855419025868775440412) (lf 58827026571307) (lf 58827026571307)) (node (lf 122609439662223) (lf 13154451498) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528305913909) (lf 909834888009039910) (lf 66528305913909) (lf 66528305913909)) (lf 927831143100301328))) (node (node (node (lf 918820095555379338) (lf 819749701120606252) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107989974220062870) (lf 9298276018015710412876) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571270) (lf 1107963581577969678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14093889002893308837950)) (node (node (lf 100615985504407) (lf 138550948683900) (lf 100615985504407) (lf 100615985504407)) (node (lf 516153) (lf 2105386) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 9076707893861119770646) (lf 8523603999) (lf 8523603999)) (lf 3457327)) (node (node (lf 86441664369572614550798358) (lf 837755302798655512) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8560262142083443769540) (lf 141303753949302) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930637) (lf 15570108458) (lf 68727060930637) (lf 68727060930637)) (lf 3457393)) (node (node (lf 25841409253391) (lf 954865386187816990) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448521) (lf 1098987169857306694) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 115454224252970) (lf 2023543) (lf 2023543)) (lf 102265521373208))) (node (node (node (lf 113810124972175) (lf 927837191689322542) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622761) (lf 9127862322) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 7748326147769501958166) (lf 8120901657) (lf 8120901657)) (lf 3449251)) (node (node (lf 828750302635278472) (lf 1080976071694614604) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548449) (lf 909818389160312865) (lf 1548449) (lf 1548449)) (node (lf 729121) (lf 134150754304026) (lf 729121) (lf 729121)) (lf 3211591)) (node (node (lf 1318945) (lf 9372026936926361485336) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 82472499232790) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 14094467154) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3187075)) (node (node (lf 7583703085) (lf 981886984891613228) (lf 7583703085) (lf 7583703085)) (node (lf 120410953392339) (lf 1605772) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371822294) (lf 135248118464554) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 810737553593761820))) (node (node (node (lf 79724190736521) (lf 954870335466537012) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 9530515470) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 882796796496363542) (lf 67626341195803) (lf 67626341195803)) (lf 3293463)) (node (node (lf 120409073885339) (lf 981902379597906006) (lf 120409073885339) (lf 120409073885339)) (node (lf 116561655931074) (lf 115461874925601) (lf 116561655931074) (lf 116561655931074)) (node (lf 1925283) (lf 945840589646479386) (lf 1925283) (lf 1925283)) (lf 3359055)) (node (node (lf 95668787273890) (lf 7527082315773431414812) (lf 95668787273890) (lf 95668787273890)) (node (lf 43435743043599) (lf 13557104714) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161131920359472) (lf 134154512400466) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506559)) (node (node (lf 20535738419) (lf 9372026952319524274228) (lf 20535738419) (lf 20535738419)) (node (lf 119311307530437) (lf 129751768318060) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641238745) (lf 909835989533933638) (lf 136905641238745) (lf 136905641238745)) (lf 810737553727979550))))) (node (node (node (node (node (lf 1597579) (lf 918823944785068062) (lf 1597579) (lf 1597579)) (node (lf 7852171315) (lf 981894682412531784) (lf 7852171315) (lf 7852171315)) (node (lf 118761551708356) (lf 882787999866339342) (lf 118761551708356) (lf 118761551708356)) (node (lf 9445854497302812360888) (lf 1108000970208362578) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 97316510998665) (lf 1080962877555081268) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107373) (lf 909805195020738574) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 8707610882799672016918) (lf 122610245066955) (lf 122610245066955)) (lf 3490073)) (node (node (lf 120409073901723) (lf 1080983768276009050) (lf 120409073901723) (lf 120409073901723)) (node (lf 1468220762757857351) (lf 135253084520481) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908841) (lf 107762475286554) (lf 1908841) (lf 1908841)) (lf 3227987)) (node (node (lf 10920940896786848227366) (lf 900822190525055004) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 114912858300559) (lf 16509894774) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175145169) (lf 15838691436) (lf 16175145169) (lf 16175145169)) (lf 734173610343907344))) (node (node (node (lf 10403045515) (lf 918826693899681832) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407757334) (lf 1135043458022473848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 108861181181966) (lf 135804250415255) (lf 135804250415255)) (lf 114852675792889672121417788)) (node (node (lf 5704687645) (lf 1144014371850010678) (lf 5704687645) (lf 5704687645)) (node (lf 12819325111) (lf 17248239642) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 1107967979624480790) (lf 8389369885) (lf 8389369885)) (lf 3309863)) (node (node (lf 103364831715468) (lf 837755302261784592) (lf 103364831715468) (lf 103364831715468)) (node (lf 110514274869385) (lf 1157554860700041298) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 115459861659686) (lf 1925227) (lf 1925227)) (lf 3539297)) (node (node (lf 1351139265865973805) (lf 837764099294461982) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 5436465229) (lf 111059801817138) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576213) (lf 107763280592934) (lf 139104664576213) (lf 139104664576213)) (lf 1144003925214478352))) (node (node (node (lf 25840603766799) (lf 954857689941966892) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639543) (lf 9372081014206750490710) (lf 8120639543) (lf 8120639543)) (node (lf 9076798001593970114710) (lf 909805198242299918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056895)) (node (node (lf 118209782210711) (lf 954873083104755784) (lf 118209782210711) (lf 118209782210711)) (node (lf 466993) (lf 17248632906) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 9076897045045469675542) (lf 14967038159) (lf 14967038159)) (lf 3309875)) (node (node (lf 122606218076311) (lf 8043483061248158040088) (lf 122606218076311) (lf 122606218076311)) (node (lf 1486246156383649867) (lf 129751768432748) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 139104396091627) (lf 1605682) (lf 139104396091627) (lf 139104396091627)) (lf 3277173)) (node (node (lf 12819226791) (lf 1135009371282964510) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 127552476627048) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537923154006) (lf 945866977925742634) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 954852741401444376))) (node (node (node (lf 783713206245908618) (lf 1080959579020197934) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622809) (lf 141296774774798) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 10066739222) (lf 14564368585) (lf 14564368585)) (lf 3211535)) (node (node (lf 1269787) (lf 1117005968225271886) (lf 1269787) (lf 1269787)) (node (lf 1450145) (lf 141300800765994) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 7453232287984164061210) (lf 2105567) (lf 2105567)) (lf 3457353)) (node (node (lf 1319071) (lf 7379409283991684235292) (lf 1319071) (lf 1319071)) (node (lf 114912724082829) (lf 1062931984559210518) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114685647) (lf 115462009143366) (lf 17114685647) (lf 17114685647)) (lf 3375485)) (node (node (lf 11879702697) (lf 9372080991117006307372) (lf 11879702697) (lf 11879702697)) (node (lf 133605361377491) (lf 16375709812) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393833) (lf 945864778902454322) (lf 66528440393833) (lf 66528440393833)) (lf 918823944650850332)))) (node (node (node (node (lf 92919001391241) (lf 963859941058854942) (lf 92919001391241) (lf 92919001391241)) (node (lf 16376070325) (lf 981901279482298452) (lf 16376070325) (lf 16376070325)) (node (lf 1761367) (lf 84671925010446) (lf 1761367) (lf 1761367)) (node (lf 69827377979499) (lf 9076707920249398837318) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 7674638256168252833928) (lf 102266796531766) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058205) (lf 1157554856136638478) (lf 12685058205) (lf 12685058205)) (node (lf 122060489244874) (lf 82466727870486) (lf 122060489244874) (lf 122060489244874)) (lf 3277083)) (node (node (lf 8043618172539944263818) (lf 1135039058432458864) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 118211393167559) (lf 1157536168196784198) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500509225) (lf 891797396802551834) (lf 66527500509225) (lf 66527500509225)) (lf 3359063)) (node (node (lf 128104984289417) (lf 963872585308356636) (lf 128104984289417) (lf 128104984289417)) (node (lf 122609439695047) (lf 891803994811842598) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577896691) (lf 1062940778772643878) (lf 16577896691) (lf 16577896691)) (lf 783715955024183312))) (node (node (node (lf 95117487743115) (lf 981891932425502760) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802505322647) (lf 9298077857433082495048) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164807) (lf 134149948997646) (lf 135804116164807) (lf 135804116164807)) (lf 1153060609204256956)) (node (node (lf 47830836387863) (lf 113262181245006) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 1157536165243994138) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 1098986071285202966) (lf 8523604059) (lf 8523604059)) (lf 3522857)) (node (node (lf 34636696870927) (lf 7895909104260166680592) (lf 34636696870927) (lf 34636696870927)) (node (lf 128106595147913) (lf 1157554862176436328) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255266891) (lf 135251071254566) (lf 8255266891) (lf 8255266891)) (lf 3260771)) (node (node (lf 129754989985965) (lf 9297942726354516951070) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436448841) (lf 108864805601350) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 7748542329347709157414) (lf 136905641074869) (lf 136905641074869)) (lf 878288798956634136))) (node (node (node (lf 1215997190170869775) (lf 1135001675037114412) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825541145) (lf 9372081028500401651824) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 84672461881366) (lf 8120901719) (lf 8120901719)) (lf 2105599)) (node (node (lf 963870386419859607) (lf 1117002669690388552) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564861) (lf 17248911468) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 10335174682) (lf 14966972575) (lf 14966972575)) (lf 3375425)) (node (node (lf 122606218043535) (lf 7527082313574408159256) (lf 122606218043535) (lf 122606218043535)) (node (lf 129207314784459) (lf 107761670094862) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091597) (lf 15570108466) (lf 139104396091597) (lf 139104396091597)) (lf 3375481)) (node (node (lf 1450033) (lf 9372080983420424912926) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 10067476502) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905775538391) (lf 1107996566926999594) (lf 136905775538391) (lf 136905775538391)) (lf 1080953530968047640))) (node (node (node (lf 927837191354310794) (lf 819754099167117364) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 104466222637210) (lf 2105484) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564270233) (lf 115458787917846) (lf 14564270233) (lf 14564270233)) (lf 3408145)) (node (node (lf 155037179559963) (lf 981901277938794580) (lf 155037179559963) (lf 155037179559963)) (node (lf 1614019) (lf 17247977514) (lf 1614019) (lf 1614019)) (node (lf 1777825) (lf 84665751126042) (lf 1777825) (lf 1777825)) (lf 3244363)) (node (node (lf 1368227) (lf 9150296715071022415900) (lf 1368227) (lf 1368227)) (node (lf 130306155323589) (lf 747682209665957914) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654084772014) (lf 13288554566) (lf 139654084772014) (lf 139654084772014)) (lf 3506557)) (node (node (lf 11879686289) (lf 837769598329077812) (lf 11879686289) (lf 11879686289)) (node (lf 8929188018558074372242) (lf 1062940780920668198) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 113643749955257345633878072) (lf 945866977925742642) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 963859940924637212)))) (node (node (node (node (lf 92369178460297) (lf 1144003926154002462) (lf 92369178460297) (lf 92369178460297)) (node (lf 31339772796967) (lf 1144031965579558998) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 7453178238191565750286) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 1107994368172539974) (lf 2072701) (lf 2072701))) (node (node (lf 115459056910483) (lf 954863187500105782) (lf 115459056910483) (lf 115459056910483)) (node (lf 16980091037) (lf 107762206908438) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 1044917583901704214) (lf 6241869909) (lf 6241869909)) (lf 3359007)) (node (node (lf 4093878299) (lf 1144050655733727352) (lf 4093878299) (lf 4093878299)) (node (lf 117661570228418) (lf 141300532723782) (lf 117661570228418) (lf 117661570228418)) (node (lf 136905372803273) (lf 9076843004048964386842) (lf 136905372803273) (lf 136905372803273)) (lf 3539287)) (node (node (lf 1044931881915957384) (lf 1135009371148746780) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 122609439694991) (lf 1062940780652232742) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007157) (lf 107763280003110) (lf 2007157) (lf 2007157)) (lf 107214867136528))) (node (node (node (lf 95118293082253) (lf 1144006675268616232) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287310998) (lf 8855419052257054507084) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976533143) (lf 9076545759876487626766) (lf 122609976533143) (lf 122609976533143)) (lf 69827243728959)) (node (node (lf 1252047979033067543) (lf 119859855179866) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325167) (lf 11141128230) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 7748524306153106620438) (lf 6376054815) (lf 6376054815)) (lf 3326251)) (node (node (lf 52228882882575) (lf 9372080975723843518480) (lf 52228882882575) (lf 52228882882575)) (node (lf 128106595131529) (lf 129753177604204) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 13288128554) (lf 15906726091) (lf 15906726091)) (lf 3178861)) (node (node (lf 1433647) (lf 900822190659272734) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 135253084668022) (lf 5436416017) (lf 5436416017)) (node (lf 1117027414004367540) (lf 9076897053841562697766) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 810737553325326360))) (node (node (node (lf 96216999387275) (lf 102266259660846) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639145) (lf 134151224172660) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 882790199426498582) (lf 5973385241) (lf 5973385241)) (lf 3219847)) (node (node (lf 101715094462601) (lf 954875282128011340) (lf 101715094462601) (lf 101715094462601)) (node (lf 2105535) (lf 2105466) (lf 2105535) (lf 2105535)) (node (lf 778273) (lf 115459056353306) (lf 778273) (lf 778273)) (lf 3506497)) (node (node (lf 8191210140627843104918) (lf 7896026202248525037592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8634004080183119200394) (lf 693636815114158102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399415980) (lf 999474) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3473785)) (node (node (lf 7583703087) (lf 9372080988917983051816) (lf 7583703087) (lf 7583703087)) (node (lf 185823237144659) (lf 11141218342) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775308983) (lf 1108015258624950314) (lf 136905775308983) (lf 136905775308983)) (lf 734173611149213724))) (node (node (node (lf 10035389090458612408334) (lf 918833290969448500) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1548349) (lf 141303083008108) (lf 1548349) (lf 1548349)) (node (lf 67626206978123) (lf 10067329046) (lf 67626206978123) (lf 67626206978123)) (lf 3522833)) (node (node (lf 102814874558611) (lf 1135023665269669972) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747322053) (lf 141303082745906) (lf 117111747322053) (lf 117111747322053)) (node (lf 2900074) (lf 107762474696730) (lf 2900074) (lf 2900074)) (lf 3391821)) (node (node (lf 161631833489447) (lf 837765198671888412) (lf 161631833489447) (lf 161631833489447)) (node (lf 1062963875027697804) (lf 1114162) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1974385) (lf 134153975529546) (lf 1974385) (lf 1974385)) (lf 3408255)) (node (node (lf 16174686353) (lf 7822338320538517733428) (lf 16174686353) (lf 16174686353)) (node (lf 5973385299) (lf 115461875400786) (lf 5973385299) (lf 5973385299)) (node (lf 136905775456473) (lf 115456908869682) (lf 136905775456473) (lf 136905775456473)) (lf 774708756708950046)))) (node (node (node (node (lf 900812294652559497) (lf 810740302842593320) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424633258023) (lf 1144034164602814554) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 91268994875406) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732019261) (lf 1107996567195795530) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 696345) (lf 981891933365026870) (lf 696345) (lf 696345)) (node (lf 8523341879) (lf 1098966829831716886) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 107762206261270) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 103914386186381) (lf 5829855753602429288464) (lf 103914386186381) (lf 103914386186381)) (node (lf 1477237858288402505) (lf 1157559258209747018) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 136355549880520) (lf 11140481062) (lf 136355549880520) (lf 136355549880520)) (lf 3440993)) (node (node (lf 1342130966160048171) (lf 9372026939125384740892) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 13893165199) (lf 127552476479530) (lf 13893165199) (lf 13893165199)) (node (lf 68727329169461) (lf 945863685028069414) (lf 68727329169461) (lf 68727329169461)) (lf 954852740864573456))) (node (node (node (lf 918828891648401546) (lf 102266125443116) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1515577) (lf 9372081008709192351820) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 8560181040999756775438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783967)) (node (node (lf 118208171548823) (lf 139650460311678) (lf 118208171548823) (lf 118208171548823)) (node (lf 516145) (lf 2105394) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 909809596288811030) (lf 14967070935) (lf 14967070935)) (lf 3522863)) (node (node (lf 86441664369572614550798350) (lf 7379400274593406222360) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 7969930299079227113608) (lf 78074721927182) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930605) (lf 15838576682) (lf 68727060930605) (lf 68727060930605)) (lf 3482023)) (node (node (lf 11142112670088899641358) (lf 963872585442574366) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16174948559) (lf 1107994369112064070) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511255) (lf 115461874925610) (lf 69827109511255) (lf 69827109511255)) (lf 107214867202072))) (node (node (node (lf 113811198713999) (lf 954858789453594670) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 141301338144850) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 9076491721079005593622) (lf 14564384981) (lf 14564384981)) (lf 3482023)) (node (node (lf 972865490711134344) (lf 1135019267223158860) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 2105533) (lf 1157536166049300518) (lf 2105533) (lf 2105533)) (node (lf 663585) (lf 135250265948186) (lf 663585) (lf 663585)) (lf 3260743)) (node (node (lf 270367) (lf 9372080980121890029592) (lf 270367) (lf 270367)) (node (lf 1495245659191222346) (lf 107762206965782) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 16175161551) (lf 16376168564) (lf 16175161551) (lf 16175161551)) (lf 3219847)) (node (node (lf 3288670225) (lf 7527172396562072010796) (lf 3288670225) (lf 3288670225)) (node (lf 118211795902611) (lf 13288702022) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144050661371822262) (lf 108864805060658) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 819744752848519196))) (node (node (node (lf 114908697059469) (lf 963869287243235380) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094009373) (lf 17248141326) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 7305658333195195957270) (lf 67626072694859) (lf 67626072694859)) (lf 3375385)) (node (node (lf 102815008776339) (lf 1080981569252753494) (lf 102815008776339) (lf 102815008776339)) (node (lf 116561924366530) (lf 141302815031400) (lf 116561924366530) (lf 116561924366530)) (node (lf 1990851) (lf 1107970178647736346) (lf 1990851) (lf 1990851)) (lf 3440975)) (node (node (lf 100066833784994) (lf 7822230220953321111580) (lf 100066833784994) (lf 100066833784994)) (node (lf 12322848423588720623630) (lf 14093975634) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 111225898279994892218925104) (lf 135254024044626) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539327)) (node (node (lf 20535754803) (lf 9372080995515052818484) (lf 20535754803) (lf 20535754803)) (node (lf 134704738771155) (lf 1108019658147938420) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641238713) (lf 945864786552963142) (lf 136905641238713) (lf 136905641238713)) (lf 819744752982736926))))) (node (node (node (node (node (lf 1335443) (lf 927831144039825438) (lf 1335443) (lf 1335443)) (node (lf 12617973941) (lf 1117004870257147980) (lf 12617973941) (lf 12617973941)) (node (lf 134154915848402) (lf 7453160223793056235534) (lf 134154915848402) (lf 134154915848402)) (node (lf 9445854497302812229816) (lf 115461875253330) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7674566190327676371080) (lf 1116991674574110772) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685107357) (lf 1157536164438687758) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 9002758787979561713686) (lf 122610245066907) (lf 122610245066907)) (lf 3522841)) (node (node (lf 6862900449933387776138) (lf 1144034163059310682) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 179225630408775) (lf 141303754555510) (lf 179225630408775) (lf 179225630408775)) (node (lf 66528037642313) (lf 7453376403172240179226) (lf 66528037642313) (lf 66528037642313)) (lf 3277139)) (node (node (lf 1333122668064800809) (lf 918836589034569756) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 14027448519) (lf 1114234) (lf 14027448519) (lf 14027448519)) (node (lf 16175145137) (lf 16509780086) (lf 16175145137) (lf 16175145137)) (lf 878288798419763216))) (node (node (node (lf 13624270987) (lf 927833893154439208) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669463) (lf 1144050657277231224) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631495) (lf 111060204470286) (lf 122609976631495) (lf 122609976631495)) (lf 114852675792886373586534460)) (node (node (lf 696373) (lf 109963646361672) (lf 696373) (lf 696373)) (node (lf 12819325103) (lf 141300398768154) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 82471559774230) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 1302559) (lf 7379400270195359711248) (lf 1302559) (lf 1302559)) (node (lf 128107132035271) (lf 1157560358258262098) (lf 128107132035271) (lf 128107132035271)) (node (lf 8255283307) (lf 127554489745446) (lf 8255283307) (lf 8255283307)) (lf 3162467)) (node (node (lf 130304007577741) (lf 7822194193255813709854) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 127552476479538) (lf 5436465225) (lf 5436465225)) (node (lf 134706483601589) (lf 7453376409769309945894) (lf 134706483601589) (lf 134706483601589)) (lf 734172511369134104))) (node (node (node (lf 43432789811215) (lf 963864889196724268) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639465) (lf 9150666044325327929434) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 9076743918260092289038) (lf 1777753) (lf 1777753)) (lf 1056893)) (node (node (lf 819742003801809042) (lf 963880282359513160) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 466977) (lf 14093533217) (lf 466977) (lf 466977)) (node (lf 17114587351) (lf 1107967979893473302) (lf 17114587351) (lf 17114587351)) (lf 3326259)) (node (node (lf 105014032031887) (lf 837756402310299672) (lf 105014032031887) (lf 105014032031887)) (node (lf 1486246157188956235) (lf 675618018558132238) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132507057873101) (lf 13288128562) (lf 132507057873101) (lf 132507057873101)) (lf 3211639)) (node (node (lf 11745419407) (lf 1144016570537721886) (lf 11745419407) (lf 11745419407)) (node (lf 16174948553) (lf 1108019657879502964) (lf 16174948553) (lf 16174948553)) (node (lf 1684412239320891446) (lf 1044946171204288554) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 954870333587488792))) (node (node (node (lf 927828394321764490) (lf 1116988376039227438) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9150418326558640242840) (lf 1146913) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885013) (lf 13154566166) (lf 16711885013) (lf 16711885013)) (lf 3260687)) (node (node (lf 50029859676187) (lf 1135020366734786638) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105521) (lf 141301337702442) (lf 2105521) (lf 2105521)) (node (lf 1826977) (lf 7748380193164053757978) (lf 1826977) (lf 1826977)) (lf 3490121)) (node (node (lf 1319069) (lf 7600770212876601507868) (lf 1319069) (lf 1319069)) (node (lf 130305886871749) (lf 1107967980832997398) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114685615) (lf 129755660517446) (lf 17114685615) (lf 17114685615)) (lf 3391869)) (node (node (lf 11879702673) (lf 981886985025830958) (lf 11879702673) (lf 11879702673)) (node (lf 133605361344659) (lf 16509927542) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950943320) (lf 1044943972181000242) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 927831143905607708)))) (node (node (node (node (lf 110511187435657) (lf 981891931754414110) (lf 110511187435657) (lf 110511187435657)) (node (lf 16376103093) (lf 981902378993926230) (lf 16376103093) (lf 16376103093)) (node (lf 65426781003847) (lf 693632410759413774) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979483) (lf 909835984567877702) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10403111059) (lf 900819991971561526) (lf 10403111059) (lf 10403111059)) (node (lf 16980091061) (lf 88520216494094) (lf 16980091061) (lf 16980091061)) (node (lf 122060489244826) (lf 107762206195734) (lf 122060489244826) (lf 122060489244826)) (lf 3293467)) (node (node (lf 8043618171440365453450) (lf 1144046257687216240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 963883583378350274) (lf 1157552660871446598) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1621361844068098120) (lf 9076707896060143026202) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3424599)) (node (node (lf 128105521160329) (lf 981886983817871388) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893198023) (lf 909818393321357350) (lf 13893198023) (lf 13893198023)) (node (lf 16443662547) (lf 1098969576328478758) (lf 16443662547) (lf 16443662547)) (lf 810737552788455440))) (node (node (node (lf 112709673787531) (lf 1080956280485314600) (lf 112709673787531) (lf 112709673787531)) (node (lf 135801968320663) (lf 9298239987019668127816) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 135249460641806) (lf 118211661586583) (lf 118211661586583)) (lf 140754468896956)) (node (node (lf 47832447000599) (lf 116560716128340) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 1157540563290570778) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 1107993270539960342) (lf 6376087583) (lf 6376087583)) (lf 3244331)) (node (node (lf 52228882915343) (lf 8043483056850111528976) (lf 52228882915343) (lf 52228882915343)) (node (lf 114912455598217) (lf 1157559260223012968) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255266859) (lf 11141070886) (lf 8255266859) (lf 8255266859)) (lf 3309923)) (node (node (lf 129754184654988) (lf 837768497341038622) (lf 129754184654988) (lf 129754184654988)) (node (lf 7583965261) (lf 115461875368018) (lf 7583965261) (lf 7583965261)) (node (lf 139104664330421) (lf 909818392381833254) (lf 139104664330421) (lf 139104664330421)) (lf 756694357796782104))) (node (node (node (lf 1216014782356914191) (lf 1144008874291871788) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8120639529) (lf 9372081032898448162936) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 6125012669280108625942) (lf 5973401625) (lf 5973401625)) (lf 2105597)) (node (node (lf 963870386419851410) (lf 1135017068199903304) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564857) (lf 16509747233) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 13154598938) (lf 17114587295) (lf 17114587295)) (lf 3408193)) (node (node (lf 122608365592727) (lf 7822230218754297856024) (lf 122608365592727) (lf 122608365592727)) (node (lf 129207314800843) (lf 891790800672309262) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091565) (lf 15838576690) (lf 139104396091565) (lf 139104396091565)) (lf 3408249)) (node (node (lf 3288719405) (lf 981886984623177768) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 1062931984827645974) (lf 1728595) (lf 1728595)) (node (lf 136905775538359) (lf 111058862293034) (lf 136905775538359) (lf 136905775538359)) (lf 1116982327987077144))) (node (node (node (lf 1187857) (lf 878301994975412276) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 13154656396) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711884953) (lf 129752439291926) (lf 16711884953) (lf 16711884953)) (lf 3440913)) (node (node (lf 87421711769747) (lf 981901280086278228) (lf 87421711769747) (lf 87421711769747)) (node (lf 1630403) (lf 13153746977) (lf 1630403) (lf 1630403)) (node (lf 2105553) (lf 909811792090578970) (lf 2105553) (lf 2105553)) (lf 3260747)) (node (node (lf 1368103) (lf 9371657643955939688476) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 84671522553882) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957100495022) (lf 115462277578826) (lf 131957100495022) (lf 131957100495022)) (lf 3539325)) (node (node (lf 16174686381) (lf 7822239241346715402292) (lf 16174686381) (lf 16174686381)) (node (lf 8929206032956583854226) (lf 13154484266) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554793) (lf 1107996566926999602) (lf 136905775554793) (lf 136905775554793)) (lf 981874339434151964)))) (node (node (node (node (lf 109961364504713) (lf 774711505823563816) (lf 109961364504713) (lf 109961364504713)) (node (lf 34638307680295) (lf 1080983769819512922) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151126) (lf 7748326143371455447054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084845) (lf 9076743951245441122378) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3557007385) (lf 963870386754863158) (lf 3557007385) (lf 3557007385)) (node (lf 1564735) (lf 891795194289332246) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 1098960780235456534) (lf 6241869901) (lf 6241869901)) (lf 3408159)) (node (node (lf 6241361947) (lf 1144052854756982908) (lf 6241361947) (lf 6241361947)) (node (lf 1646665) (lf 1157540566511796298) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 1062934182642941978) (lf 136905372803241) (lf 136905372803241)) (lf 3318163)) (node (node (lf 1044936279962468488) (lf 1144016570403504156) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13893197967) (lf 1107976776926019622) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867093) (lf 891803990382493734) (lf 68727597867093) (lf 68727597867093)) (lf 900809545336029200))) (node (node (node (lf 112710479126669) (lf 783720904101576748) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107986675685179542) (lf 9150666036628746534988) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804653068439) (lf 107761669390350) (lf 135804653068439) (lf 135804653068439)) (lf 115457138711704186634616894)) (node (node (lf 1252047979033116695) (lf 131953878917232) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325151) (lf 17248337958) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 9076689879462610255894) (lf 8523604047) (lf 8523604047)) (lf 3506477)) (node (node (lf 86440483642843358226989070) (lf 5829873772398985314328) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 128107132035209) (lf 141303082860652) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925323) (lf 13556596778) (lf 1925323) (lf 1925323)) (lf 3285391)) (node (node (lf 26941189349415) (lf 918836589168787486) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965201) (lf 1044943974328762438) (lf 7583965201) (lf 7583965201)) (node (lf 1135041812513849524) (lf 13153746986) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 878300893584719896))) (node (node (node (lf 113809185431691) (lf 900815593925050414) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639129) (lf 10805583994) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 7305604289999667413014) (lf 8120901705) (lf 8120901705)) (lf 3252619)) (node (node (lf 119307280507017) (lf 963882481382768716) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548473) (lf 107763279904801) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 127553684439066) (lf 761945) (lf 761945)) (lf 3522881)) (node (node (lf 8191210140627843104910) (lf 954865385785163800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8634058123378647646346) (lf 10067443734) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080994218401956012) (lf 13289160774) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3506553)) (node (node (lf 3288703017) (lf 837768498280562732) (lf 3288703017) (lf 3288703017)) (node (lf 185823505580115) (lf 1146922) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310421719) (lf 129750560243754) (lf 140204310421719) (lf 140204310421719)) (lf 878288799225069596))) (node (node (node (lf 10035389090458612408334) (lf 927840490224205876) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4094074925) (lf 10805674106) (lf 4094074925) (lf 4094074925)) (node (lf 51133398212635) (lf 747680004334469142) (lf 51133398212635) (lf 51133398212635)) (lf 3211543)) (node (node (lf 120407060603027) (lf 1144030864524427348) (lf 120407060603027) (lf 120407060603027)) (node (lf 954875284611965122) (lf 17247977522) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1990891) (lf 891797393312727066) (lf 1990891) (lf 1990891)) (lf 3457357)) (node (node (lf 161631833538599) (lf 837768497206820892) (lf 161631833538599) (lf 161631833538599)) (node (lf 1062963875027648652) (lf 1605768) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577380161132188991568) (lf 135253487173706) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3441023)) (node (node (lf 168228903354419) (lf 7896161325630509187124) (lf 168228903354419) (lf 168228903354419)) (node (lf 6241820755) (lf 129755526561900) (lf 6241820755) (lf 6241820755)) (node (lf 136905775456441) (lf 1108019656671526962) (lf 136905775456441) (lf 136905775456441)) (lf 878296495940796446)))) (node (node (node (node (lf 9597722763) (lf 819747502097350696) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258007) (lf 1117024661466447984) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 9529802766) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366077) (lf 1108000965242306642) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5704687641) (lf 1080963977066709046) (lf 5704687641) (lf 5704687641)) (node (lf 4228243487) (lf 1157560354231730198) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 891795194289471510) (lf 6241820701) (lf 6241820701)) (lf 3522847)) (node (node (lf 87971467575436) (lf 837753103238496272) (lf 87971467575436) (lf 87971467575436)) (node (lf 114912455614661) (lf 1157560357721391178) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355549880488) (lf 13154697254) (lf 136355549880488) (lf 136355549880488)) (lf 3473761)) (node (node (lf 163834346438699) (lf 9372080982320913285148) (lf 163834346438699) (lf 163834346438699)) (node (lf 14966972559) (lf 129751499767850) (lf 14966972559) (lf 14966972559)) (node (lf 1675407239156768852) (lf 1062957275339915302) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 963859940119330832))) (node (node (node (lf 918828892453707914) (lf 900814494413422636) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825655861) (lf 9372081009808703979598) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 9076689875064563744782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783935)) (node (node (lf 118209782161559) (lf 918844286085726280) (lf 118209782161559) (lf 118209782161559)) (node (lf 516129) (lf 1605793) (lf 516129) (lf 516129)) (node (lf 14967070927) (lf 9076743922658138800150) (lf 14967070927) (lf 14967070927)) (lf 3195187)) (node (node (lf 86441664369572614550765582) (lf 7526974227183351070744) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8560262142083443769480) (lf 1147016) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722466349) (lf 16375513130) (lf 62129722466349) (lf 62129722466349)) (lf 3506545)) (node (node (lf 97318524477583) (lf 981886983952089118) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448465) (lf 1044946173352017994) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 13154336810) (lf 69827109511223) (lf 69827109511223)) (lf 900809545872900120))) (node (node (node (lf 96217938911371) (lf 963865988708352046) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622837) (lf 141302814539880) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 693636814174634006) (lf 14564384969) (lf 14564384969)) (lf 3514795)) (node (node (lf 972878685320454294) (lf 963883580894396494) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1515697) (lf 1062940778772611105) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 10335764506) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293511)) (node (node (lf 270365) (lf 6198817663272125448220) (lf 270365) (lf 270365)) (node (lf 12249124504285802504266) (lf 891795198718820374) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 17114734799) (lf 16510386294) (lf 17114734799) (lf 17114734799)) (lf 3244411)) (node (node (lf 7583703081) (lf 9371864818334892130348) (lf 7583703081) (lf 7583703081)) (node (lf 133605361361107) (lf 13557137482) (lf 133605361361107) (lf 133605361361107)) (node (lf 1117028513516011702) (lf 111063828348978) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 102265521405980))) (node (node (node (lf 97316511015049) (lf 963877534721294388) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107757) (lf 141296773971982) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 7453232285785140805654) (lf 50033349713947) (lf 50033349713947)) (lf 3408153)) (node (node (lf 120407194820755) (lf 1117010366271782998) (lf 120407194820755) (lf 120407194820755)) (node (lf 1630279) (lf 141303083466860) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 909834887203733530) (lf 1990819) (lf 1990819)) (lf 3457359)) (node (node (lf 100067236438178) (lf 7896017197248293535772) (lf 100067236438178) (lf 100067236438178)) (node (lf 12322848423588720590862) (lf 15570370664) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175177961) (lf 14093860946) (lf 16175177961) (lf 16175177961)) (lf 734170311808974864)) (node (node (lf 1482805) (lf 981886985562701878) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 5682272792713718054926) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641107641) (lf 945866985576218698) (lf 136905641107641) (lf 136905641107641)) (lf 102265521422366))))))
set_option maxRecDepth 524288 in
private def p29368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ca03ac1e1076e01d277cc44314893ba6328864d0bb53a3e2c685da938f193c32682e305aa271a501c2dd05d2280c090864f0c9a245c48c8a9f81ea28a2501c64f0c9a280c77c89fc951b093c12889d500262572501c64f0c9a267c2ca8651149e244432181ff04963c342dc809712ba2a3451882f51e0a280a546c3b30a0e115c77f4a039e1a0ba417184eb01c6193c32885b905ea003c78080411339271e11a8a030c9e193477489c71489288e2c6850293f70c9400d49c7815e2a7a34fc997138e039c50e46618cc21a7a4efc375133b194c327899d13bd278e747857c93a72444328864d144e14244e9499d8ab6278c53a495b808e2a323a7c281094a188c3a785e89223244417382e305ba0b5453449118c9a194c795895b1df227ec4ce82e905ba04843268653121e244407a8a229e77194432783ff1e73163c2d84f37811e3cd6010800a8d031d4c340499d812e2672799c6d105953cc61ce85709e5f194c328851c9e5b1a043a9866e9e573ca479686530c9a023c7954f2d8ca6193448789110016008432686531e570b7416a8f2a8d931dcc3644f2b84d2288a794c2e905c613ac06f46858eae1c8c3424f27804e002a792c6530c9a071c2b64f23817e3a62778c5991de13c8634a87189e3f137c34087530e39197632e86708d2b1dcc34a4f1d8b923c6e35f87478eba1d1a78cc6510c9e19342c685db0bba16cc206821303fe2cce1ea8e5d03f12b3628e8192949b2c4c592840f1665278e329864f0c9a278c5668a4c9e2f10f42ed4ee98ca2193c3268a4f0b822912566c53f13c9278e329864d0a7615044f14a398ca6194427784eb067a14724efcee90c9a194c51c864f147a2b3429e8f0113bd2b367748acc9e2b0cd417c4f138ca619440c5851e9e23198433a430386063c3e71b84f49e1b194432784eb0b6616e42c784049e1713bc17482e700220232784c6530ca2147a393c72709e938b627a8e2d06893c1e04984069e0b194c328864f0b6613dc2a94f038cba1cea780c2e705ba06b277fc5ed1dfb0c74372c7550e7a1b9277dc6610d593be617182dd040d3bde047800a9deb120c58b4ef383c20edc2be4ef184f6189a3a7c74f0ecf1da43b34eef8b1e140a776c6610d0d09b616e82d504d93bae01281109dd3194c32785330aa53b9e13581109dcb1a840bb4ee384361952770c42f1da93b7e0498025001538be0d18e2e9dbb193426584f282030aa408081569db7145c305417f9d8205fa13fc97304fe265276cc649089a12a426f4ed7859617ac32d86d09dab0bbc18a40f581f203d40054ed3804200f2768c28d0d6d18de26f86371d5a1c62766c1671d993b3e0b38287054a0baa758c2771d611c8615687209c4f0b7c1678e269d9b12fc279410d88ca101a085c10d0002042a538c2ed077612fc75e84f30696119417e458b8ca60f1c2c54a6f94de29c41754ecb85ea0dca764c6530b153b1e1a583a08d9f1b3c1654e2f89ea38bc0ce4ebd87763af42794ec589220faa0bfc17f03213b0e17682fa9d5f3abc1654ec182da064275fc16d02fd3af619083a09d770eec2794eb9851a081a72dc02100711d4633087248e4305e411846779cb619da32dc65b0ea1197e32f872109bd1dc625985c30cc7137c38c86630ee23a4275bcd6b1d6b10446be41a584fe0692759c4e107411ade0b38120834b12842a081a506c21adc37cc7230df108fe11f85c31d630b2c7488eaf8d9a3ab63b987709d571d7433b4ea99afe11fc6bc4ea788d618223a4c0ed0d171c143a4868a9d4b146c3054a6994da29a41754ad395a62b5417540db82d2036a0a8c16502a13a8e15282689d430f64381c7030ced3a7e3468e9d8e6e1ac274dc5310339390e721819e81c305a423680e09d3305a40704e9785da140a74ac6ed0e091d8e07686110d1e1c5c3b1463b8c8a12cc31d430f85de0c3a749c645096e18ea748c6450c751a463b486909d1f0b2c39d873d0da53a363828e8b8e921d7a744c2ed06460c3a386c7730e191bee3b986fa8e6b1d6c39a4e878d4205ca394c72909e919e639b86789d0b12047384e779cee0c1a36fc7170dbd3a0e0dd81a09d031b8435ac1a10cb3196435a4e7f8a620d2473ece4303411bae37583068d4f196435346898d4e0c2c32c86e08ccb1a243ae86649cf710bc0674e6d86f639b232ac65502ed39e632986510a3a147c18b8181060e05cc73bc6df0e2e1a9273ac6db061539ce329864d0ad539c62078e6f86160f6436dc6db0e071d743814e6d8a5238fa376c7490dd939ae178836905f939a620683d89ccf08742078e5e9ccb07ec72e83d68e131c5c384472d8e5a13d2731c4f507ae1cb639687078e6e1c1a730c3230a391a8627a86a10eba1ca272fc3d903fa397638487170d89396e3ae86be9cb30874725c4f51c9607f232ac6a10caa1afc0fe4e57843a07f272ac72d09e9394e72584f49ca3081c2d94e2d9c5a1bb2727c2051c9b13d40fd8e4b8e5a392639b86c29c8f38c40cf4e4586b6390271fce3f0691390e35986f18e2e1bc2720c3471c7f195c37646eb9c6a1baa71ec01f00f601a271dc01f001538e627a830b1c6f1ca471ac75d0db538ce27a8e2f03411abe3a486ae8caf195c395c72b09e938c627a8e2f8d5e38b63a4872a9c571d743504e2985ce0b54713c16d039538961d981df0a1615ea711c1790325) (q (ReplayFast.packedGroup 6 0x193c315495d82d625723a8c2ed1e2919c60b486708da30b2c36886ab8ea61aaa361c1fd0d86067a36bc2cb09be1d4436b4efd88fe0d2277cc317060d1b3636682ca9deb0b2c36c86d69d3b07f40d086c39d3a1b0a774c14100cd3b6600f807b00790c5617783149cef023c0a08eea862b0e7418a4dc98a5a14bc2938dc8947b009451e4a39881e39da3b9cf1314711ae63b986b89d8f2c7c2078b169d7717741178f169cef11f47374e37812208d2334c7170cd138c624083d89c5f17942e347118dfe1cf43884b3b8d7e395a3a5c7370e951d8639b8760955f2c545578b3a967338c47414aaf881e2caa556caad1dea2aba556c48108fa2ab2597c4e50922024c2464b278ca6285a587c47307b1285673b81769427193c3268a0f142a183c5094ab195622c6454fc52d09060d223afc6130caf195c3af4a9189021cb2546c1b51c6529963098e8d07b129760478141019d294e1098e4a949f103c396c72d07b1292e2978e32948b1a840ba4a4184263b9251fc21b1c9528f60a0806c94631a240bb4a2996722c9c79d8b068e631cc427a4a039c5e15524fec5311c5927962a989df86b638b24eac52d1c81273627a8e37060d271e2d28502933f07b4044495d879607d4045495b852a18c249ac3b91d8d24661e084f28af7192c2bd491787920222356c5af0c5d04960b381248ceb0a0431246738d2a19f2338c0bf04ae03da1f1c4e306e90ba622f84c51d75082e29985728267145428b801882470eb41b0412189be3c8409f411980460d4a07bc46301bd00c6327864d122e246417482dd0062267c54f8120806300c4501864f0c9a13ac17182dd081629040528132806300c4021864f0c9a244432986510c860ba427782e705ba03dc2828119003e00940138123133e057c105808d126a07841db83e30a723bcc39f87230ce601da1f1c4ef05ce0b740d889de84170cd428e41198c9e193448b8919001603dc327864d05d213ac17182dd02320cd4071895d0416290404c899f0ce20492105ca0309d6101c1f183dd01223ba44e341199e5e03de501864f0c9a1944527891109de13ac17182dd01ee082c52081190a0e142451889d5067e004c4ae809f02650466326864f041629043288a4f14060464597420b9596279407b80310086280c327864d0ca2293c48b8919122213bc27585070a1228c44ea833f05ea00445488a3d001624d41d7816300ee19d436c8725080e0f741f08a451496125c76c40f78c9e193407b8a03122e246427589e505f6002c783864f0c9a0b7416a895a81ef00c4327864d122e246416e82d5064a03dc4e6800a81ef280c327864d05d213ac17182dd01ee023c04980df0416101c35640f79406193c32682e909d60b8c16e80e3024203da4f2c0310c9e193416e82d5139b00944adc26914511a1e32986511cc100c6018868712b60cb41918a030c9e193417484eb05c60b7410880e308161ab635689fc92b71a1c0188a030c9e19343288a4f122213ac17382e305ba084456589fd0a1227540cc83250026102c356c95d013e2902343c64f0c9a194452789111462141c7978aca826b1644774411985c60b742cd81328063280c327864d05d213ac17182dd023200c4071812501ef1ab44ae403386d2008c01d40318c9e193401882e9023213ac17180e3026a2572018c64f0c9a245c48c803301ee2734018800a81ef193c326891712320ba427282d502b23cdc0ab40338232280c327864d122e246417484eb09ca0b740908f37012603dc203843d1496297452083d1148900c6326864f09de0b9c1748119011624d4488865309ca008c0188033074227942ad8a3d147e14fc4ad46719406193c326891712320ba427582e305ba038c090895d0042002c049810d0416290404f89fc8233193c3268651149e245c48c891105d213ac27282dd05aa1a1c28385091462275454880130022257449a816104a2116c1db80790ce619d433887230db21cf436a87250d06034c0548159139a02b4522843d023204d4090873b81263cd209aca030c9e193417182dd0d5904ce10889fc8233193c32684e505aa0ba40548159139a190c16e8a65024a04cc09a899f0596046426f46ad8422267c04b89fc8d0f193c3268651149e1a1c546868715221ab419a8a530c9a193c77c873b0e7a1d543288a4f0c862c3c4ea801312ba116c77e85ec9df32444321857a961f06047844a539406193c326891105d213bc27582e7076e0ebc49a8a3d0112003c01b895d133e026478246ad8d0e2a44488864f0c9a190c17484ef09d61394173833b0d5a15ec1db83a9075e24d451f8a3d01120da41d046ad8d0e2a44327864d0ca2293c39d87410e7a1b643568a5312ba004c4ea824f030d294e341875514a62c3c327864d0ca2293c32184eb09ca094422d85eb01a616ec20a80a91df12a46488864f0c9a077c0f089d5002224d2343c64f0c9a194452789110c8628c41d984570d0e257418e86e70e461cfc2bd8e2503c2275400689348d0f2a44054864f0c9a19445278a3108ae24441d9816104a2034c34386d90dd20c7277eca030c9e19343288a4f09d60b8c16e8211081627f42cd8a40952319343278f2912ba139416a82e902b227345188a910c9e19343288a4f08ae244428383b30c8613ac2728251015a291422185bb1dfa17aa782c40b14813c0639f8eff8e46) (ReplayFast.packedGroup 6 0x281c7ed83711e7612322cfc2dd05aa09ac51345439cfa2baa0edcac50a5a141c18b855b0ca2193c27784e50a86076c29f8a3b06e23b0c2cf848d149211f4398872b0cb21bb47db8ae68b3f0fcc277855b0c9e194451d83710a5a3cec39887270e561c7c32c86ed0b3e2bac7dbc52d0ca619341a28fb586f23c667bf857083b70c5c2838ac51e32150c0ed86510c9e14b41d9855b09de39542bc872f0e7e3ed451d83711d863cec1f9859f16613ed637c855b0246167c5988f3b15fd1cd617c8afe8a87150c39a4f198ab6194432784e5164a123423e8a488e6b156c73e8ae88a8714b478c87350a853c661ad82f915c239f62968e469c5339f41a24b2b827a01dc32e869a95ef037c00b4a038a623a724f2c4e507b612324e9cb2b1e322bda2adc9d313ca3ed40da86530c9e2bb4298872b0d5e06740d1855b06b638b41bc86530c9a3eca4f2c9d31f6e2c824e9c9e50a5e3ed40da86530c9e14cc50149d193a2274a512c6530c9a13ec714839d0ad5274632986510c9e3f743078a21144a14244e84fdd964e3f6c28489ce9fb7194450c4a278ca219345134fd985ba0b5413549e58ca61934299856b06f23edc572852d0ca6193c4f24fd78a66140a763cec716193f567a3830a9fa7194c32682e705aa072c1cb856a9fa3103c1ec4fcf818205527e6c7670e313f2e7798fc99e0201d2579ce4b15e53f1e23e8e5e9f8b11f41ec4fc388fa1cb27e0ce5303f13efe1a5848c8e67183c3994abd83fa2af2289c7290e4a144a375c6eb06893ef63078e3e9f7714d4011836b06a93ee637f87789f6f14d4329864f05ce0b742aa855306d606aa7dac6530c9a14cc2b64fb38a6615aa7d8c53506a93ebe12c86089f5b0acc0ab4fab802609840714fa9855a3e9e12b82329f4b01b40338fa383ce02327d0c5e30b8d3e7e0da8f1494a706d45294f9d8ece1b3a7cdc04900ed294e5298ebe9807088c6014f99843e07f27cbcec905b218b239dc2f30e753b7e1798ede9f2b05540364f9388d2037a7c8c72b09ea1bb436f874e9e1f103c7874f8f881e0c227c6c3bd06213e2e75786389f1303f40054f878e5613d43768709068a0f541bc840d061d3e162b781f500d13e0e18b840d06253e0620685c89eff06d40d04f7d870e3d827bdc18b00353de612c86069e5f3de401d474f86f61d3a11dc3e9081a3cba11bc23b059e08da3a7c74f060d3de614881ac9eef087c7254f75881a0c227b9c3ff1d853c860da8f208a1f17942874f718a4214747b7c2630c0d3db61ad82fc9ed7157c28e47358e6a1c9a7b4c3ff05f93bc677883d89e1311fc7844f678cd21aca7b2c3351d853d8e1f983d69ec30c7c1884f5f86460c427aec22302ed3b961118ee49eb71a741654f5986f2049c0364f57837605da795c6ff0e393c3e7878f2b1d860fcc3ad4f559d8611742794f5388c2181a7a8c2331e9f095c0644f4d8b8e14340ba4f4b86b60fcc17e475b8eb613d27a4c2f905fa0c5c1f983091e8f1b6c1ea4f45828201927a1cebf02f6051c7a0c25504693cfe10281f89e7b0f140454f35852a0492797cec31e570c5c1844f29881e104c6344f17877a3c5a790c6330ae53c5e0f98ec89e2b084c75f4f138e6e0d24786c40d06f23b52784c3491d2a1cda77bc47f0e6e3bc674a8f049db7071c0bd4ec588fe1cdc3828e5f0d5e084c0d081b51d7d3a9601082ed00151da62f2875d8e521d1c2e345c58cbe1dea287c5c50a1e18cc2ba856a8eb71c241ea4753804a3bda3a7c345062e0d6c17c409d814e02740fc867701691d161778f368e8711fc1a4873d83fa1b1c379473788fe0f6211fc29d047d1cce323874e8e430954390472385e63b12091c49d024519d632386748e2f192477847138ca23b6a36cc6511d4917b632485ec8bd719242f545e78c92179a08dc15f023518e6322863880e3058c038407382c601ca2f4c6490bd101e60b180788aef192c2bb457d8c9615f2069c16101a5188e32386228c4f191c31346218c8e1882312c6470c4915e632585788d7b1b6435e46e78e461c4a365c7230dcd1a76391869c8d8f1b2c363468f8e2e1a3a33dc7170cf51bfe39e86fe8def1cf437b46bb8e7a1aea387c7530e1d1b8e3a986e28deb1da437a472f8e6e1d12346c7370d191c963ae87328e3f1d6c3a144f58e5e13d226fc72509bd1c7638f84de8e371c7426f47198e36137a36ac71909bd0b2e36a82ca8da71b4c1654f0785da38ea09cc15d027104ee0ae813a827b057409e413782ba04da03bc16300ed04fe0ae813e926b12fc49a46ad8c9e1ab2753c6511d4d256e327895a933f05ac4cf491782d6245a07bc16901ed0466178811880eb058c03a4ef38c963bca080c16502013b2e1e08eca811b05ac046408782d6021a045c16b01150be617682f8811305ac044411f82ce047a1aac2f106a905660b2815882ab05940aa42fd85da0bf21f6c2f307d90fae17983ea87d30bcc1f44f058a620d1a712c64b1c490bde17682f686270bbc189431185de0c421f7c2f307dd0fc617983f086a30bc41a8435985e20d62071c16901c503760b480dc81bf05a406f417b82da05ea1a9c2f106a50d5e17883568c171944305417d82da05f2304c6510c11181e32886068c0b194430246038ca2180a0a9c16502a5055e0b281568c83193432046318c9e18c2317c64f0c5d18b6327862c8c57))) (q (q (ReplayFast.packedGroup 6 0x27421eec1350a5a13941ee8491091a1cac376834906f213ac4e5873b09f639ca275c3dd018604d429684eb0e561bb41a483791daa27947b6459f86920de47348ed487bb19347ec83dd143913ae4ea813487bb04d4296872b0b3e3a2c308433d8e56067674586af033e1504308403180620de457e80c306220c9452f40318ab62cb409a852d0c9e0b7416a819d068a0d24558803108fa183c5398b230e7609ac45d419d8dda04d4296872a81870674061816f0ca6193427784e505ce0b541d081cb0ae109b62bd8f0100ed06760ce8acb05ba0b9c2ad81ad018605bc329865109de0b8c28f851d03220cd41b88ed914d9030e19e826d09d62adc3b98a6d09de13941d08f25038e3afc1ef8fd90186084c27b852506f204d4328864d05c60b5411a85db12220f7417e835b068a1bbc7248abc81872cbc00480070ca2193479b8091018608bc5568a1315a228742de8a1889d70cf427784e504da0e8455b816d0ee63c1c536426d84da0cf60ce8aca84db2adc32986510a3a0c5c28f81350c9a15c473981b5038e05e429284f70bba09b4571864314fd09b60b68a6d07be2b4409a8ac304da28e44ee8ac90e762a92136cac306f629f209ac26d026a3afc109855b16362b942958af284db2b940da855b163614ac7194135826a2734508839d1ce614940da8add067a2c7c1368ee11dca2a62136c135139a2844590839d1ce614945128ed505de06d456e86530ca213ac272848d087e3a1c0c0851f163227443a9826c867b04d44e68a11073a39cc27b8525036a2b74328864d1482177209ac9cd036a284456e86530ca21394586819d1632147c28e8e7903020c5c1bc81731ce61a9427b84fb0dbe0c2430d840d026a3b1c54c809107e20cf42488a1f804a3ba24e6c55b1636194c328864d143e2c340ce8ae5163214ac28e83170ae20de44e64a1f9422194c3268f30826b10342088415162e04d458f433d89de13ac0088f0b1e0e0cf2508cadd0ab62c6c5438ae50a562ce2504c6170caf195c3084a07885e0fc24eec4831cfd274e559873b1649272e17382e305ba0b54537499b8cb61c6a488c6510c9a13ac2728eba8063244429d80308cd319a427a49998052122c1ab405183423d9c028475d937a26c405789468e6b008c005469180460da41aa45438a7e14f450443d38a5e392a0edc1ad007106760ed819d07a6150a321c37b139918761bd86ea8a8719343298571036a14a47198aba87a72b0c53683d303b6067429480f90a0a13bc27283790742150c1ad86ea8a87007c2ad84ef09d60b9c16e82f9067e01ec0d6803c87a7076c0ce80f909de156c1b884eb0a0a0cec1e9854315c214a472345438ca6193c2a143d38ab60b9c16e83d30c3906762ad819d1662076c57485311c9e2bd231ac20503f506760ed855b033a2c4c57486351e76190c2ad86510c9a10347478a4c8c87156c79d8b251e920d6c778847d166d18d62ad819d15fd18760d689dc833b067455d45438a7e150451743d38ca6193c515853d145906760ed819d0a52194c32685430a52194c32782dd05aa09ac716853f0a822882182c6530c9a13dc39586af1efe15b20cec1db0a52194c326830509ee1cac357819d036a15b2182c1db060a3cec73e8b08860b194432785b107e6076c29480f90ca6193439587291cfa1abc71a819d036a15c41bc8b15060a2c241e98aae83b7156c58d8ae50a56076c1bc86530c9a15c439586af036a2b942ad8b1b0a56068230dc6510c9a3dd42ed41db81f2076a181c5bd0605076e572855b163614ac4e68b0c81f303e418b8b2103b62bb42ad8b370a52194c326872b1c5a1abc7da43e5843e1d721efc2e705c60b7416a8ad287a73cec4e9426f824a041a0edc35b05f22c2207cc3170ab6194c328864f09de13940ed89110e6a149c503860f0c2e03e413783d306e228d424683df1c823ce458e43df8ca613bc2ad837109ca28d424689110ca219341ef89e50bb628cc2de8e41163d0f4e761861b07ca395438383f31e76187420683d31c822c5a30ec9110ca619443268a430b7a3a3c1eb8a288c3713942468f3b07cb390458e426f8ab6194c32884ef09ca291c4858a37165e12441ba8ea506e103e60ed86530ca203e47ec8a1e81f3281c0ed89110c1e139416e82d501f20394248826f164d03e618b81db06b6281c39a82f90a4e244407c84b712223ef457c40f98e6a0c5c1ad8a0705f22a9c5288457075a186c321871901f21a440ed87351222281c307861b0c3a0f9430b84e5091a244432986510c9e1934581858f0b62046c4f285db133216f458343e58ca6046c4cd40f98e6a281c30d84570c860eb436a86950cbe0d6c30b81db1222183c18b865309d6139452480f9091a2c9c17c80f1160e272c31a85bd0276290c054843e81f3281c0ed89110c1e194c179809307ca03e407d890500150f961ad8735140e185c0ed89110c1e0c5c32986510c9e2c9c17c8b070b7a28441f289e50b622c0a524c7570ef624442dd85e905763a4251dc77b1d21281e327865303b6281a513c1d316551cd60ed86530c9e1cd4503cfd914411cd62ad8b1b03b62444574859f8a5a194c3268fbd0a871cc41bc86591e31076e562831703b6156c2a18ae90b3e0d6c39a459f8a5a13d437887310cb23eda2a1c5070a7a185c29d859f0c1e150c16e82d504d6156c32884ef09ca) (ReplayFast.packedGroup 6 0x7841db86d6861b139c16986410b760b6c318816502b605a423c848108f60b041ef8647061a039c2e2875d137a113c1eec71b0e1e105a186c16502ce258c4c1898d0156090c22784170e2a3bb406942bb86060c3427382d30c8216ec0b581670eaa0aec1ee85c501ce24941db83ab1322157c4c443dd8582116c12882db0c620f7c323847b08f205ac0ad816709e20b941ee865f0a0a1d5c76485e90c321b5c30680e7124a07844c8460d82d6059449881e113810aee16d863107be0b0427382d30c8216ec30682ba8eab05940b389c301ce264a1efc16502ce0f7a306c16b02ce1714073829f124a25d41db8561132117160b5816512620edc1d589c10abe26e2160c16502ce05a449d80e7128d0aee15e82bb058211ec23c816502b6059c27882e508b60f7432f85050eae1cfc76485e90c2e15e44e080e713210c3627382d3060619042dd82db0c6205ac0b2815b09e20b940b4830d1d9218344df89331436256450c8a170c8e0a04128845b03c20edc2e28f111dea04b403a460d82ce263a2e2c7590e8217a430b8578861b139c16983030c8216ec16d86310a0a0c321eec64904a2116c4cd85ea861b05ac0b2815b02ce05a44df89331436263c4ac8a190c8e1294128845b0bd61d543ab8f031562285c2af8a0b09720eac32f430385b618c40b5816502b6059c27882e502d21a7c3228b03137e24cc50d898f12b212ec252830303c207740e98a17139e0f7476485170a32158c50c8a051416116c1da80470e3a1974039430382ce263c16d8631143612941408165137e12ec151816912b205ac499864502b613c417285c505963bd43be87591d2216ec5868a171d9214141818a190a2a28141da84590dad0c0e0b3898f05b618c450d84a50c1a05944df84bb02d225640b589330c8a056c2de845b141e197c2f683b50756185c502830314160c345884b0d82b63bd43a0816912b205ac49984ed05c20edc55886d70a0a116c3048a188b8b05944df84bb054605a44ac816b1266191427682e102b6093412182510492273c4ff8a1913e22c2450b83b7161a182457585bb0baa28347488a0f08921712586c5050a3615ec502873f08b2197a584c4f105ca145c7644b078156090c7ad813e960705940b3860f07bf0f7c4e24aff86d21a441ab8a7d09de0be20edc2e505b6059c0b581da95fb0fe46ae496582be058c0ae8921001e259257cc4bd08792bd623480e28ccb057c0b1815d033603a4332804c95e70314264815495db006c0454aeb84be16b43054401880209ca574c36706ad2b9e1178a3495cb0c4c1dd8ed485170a2c1034ae38526078c0d547499c6212043a44ae186ae0ee41ac4add864a0c4a420c1af10812b56267864085f73b0c1e082fa89ef13dc1f8435386d20d4a569c53706b12b46296847d07ae3a343084acb8ca612fc1ab4ac986461482562c4110436397a561c3170302148a560c16b02ca0e440334abd9e0a14c47214abb89760a8c09e4ab78502188a0d9c32d062106be0d782d903652ace00d801508be0f241394ab183c20edc2bd444584a2116c0698f2d00ed110622284e108812abe17982ef08be10ea556c045053e04fa553c3b1093a1c6a552c2510bd12a662678158950f12041eb4a7f88ca117418946ad851e1ab253ec02707220d5253aced50bb215c2539c58b1f1a3b22538c537072e0d52114c2291d7d29be20883d494db0f240454a5f856e133c0ab4a51899629361588640949315ac2b981e91d910bee25e827308be117417d4a4786223b54510c4bd1441290e2648fac94833f343114a3788fa0f5a51ac1c71d7d28ce2ee85e108c2182a1ecc47d07b128be2368faa945b12fc26283f0945713043204a29881e3c22368c6d1030528960c5817a9443117c27943d986923a541ec4a1d9f5e173c2814a13850e03ec35b4a11864209ca4f5c2af018a13240ac49e9899a133c2b949e583d60a1413849d3882239ba4e8c4c902a527362628272939715b42b98f1702f526ce15484c3020a05524cec01f00f63b6401d891985221ada488c56b00ba15b23b9c5d51ef11bb623086088db30244218859107d91a9613186d88d2702ec06f45d9898e1762343c06b00d2132406282af004a05522ecc2b10bb21902329c3671f611946237826501c5193e22f846d0195193623780de8c8710e476a463788de182a30dc36f05f1156e2bf8543056a15aa2a1c57f0add14462bf8556806300c47aa44f380622462174c03105d113be0188a7089d700c476644e580623b3a175c0311d7909ce01884f284e300c4175420f84e20b34139420d841e0b5c10643058252087c4d940319576139456a8527060a00c2272c03109ee194c326856d036a2b542ad8a4b15d10f7e0738994806300c417886530c9a14dc2b6850302da3f4a1eec9e913d6183c4f3430786f20c1a018c03107bd0b9e1fc8e6285c712ec151863685bb12ec15186d685ab3ab431c41b180f6005a08dc11b00ea197434940c3836a3a72018c03101861a1c560413584a2116c2f580f98af63c0c3aa4031957600c409a83dd08fa11cc171848301f214b439587290d5e1bb4392819f03623f644e881810a220b5429f8fb685ab156c4e941b187ba156c277837505ce0b740d8899d05ba156c277837505aa183c135855b0ca6193c510854314e90b8e17382e305ba0b540b6826b0326)) (q (ReplayFast.packedGroup 6 0x286c252865f0eda189a26bc6d3058b197403b4249826227fc08a816b126605a408580cd0a7213b4170815b1536092452a860b0a0a26c450b87130a2a0074530424982162a6c09889ff022a05ac499816912b205944df88b3116a033429c815b02ce25d434f86450492285c0f080751dea135c22a876f141a189c2d48a1a8493033445988b5131904c60b4895904a2092450c89f1026216b4531413182d225641288a19049a273c16284ed05c20b6c3898a170c5e04c450d49ff8b2a0c0a098c64702d624cc0b4895902ca26fc08580cd0a7213b4170815b02620edc50c860b0a0a278e77989c78e7e3bfc03c430382d22564181809713e1045608a810a937b189c1d88fcc936307841db89e2932b1534581435f87621c6437a835e8257059408582d501ce04ac16042d582160b0406685950a7205940b387df0fc225d434f82d50b5216ac4c5809f12ed0b560b2816712c60a8c25783df1606126431082d50ec926363ba84ed05c218242bf80cc92eb139c16986410eeb14cc511475d821605940b389ff1362039c4c146d7843a2232367c02306ad18b6299857f0ad9188e2c8842d07e1187e1cb8ad28c3306d452545ed8d3a28ea2ebc5bf146113c60f0857888f714d4011836b06ad042e0b2816702162a8a171c5ef0a3903360b381650216033455142bb88fa390208bc25108b63b5a066c117057605ac0b2815b02ce0b6c16080cd12c624c43ae82e30eaa094423d84d3076e0eac4e089b90abe158c318869f13520f7c15081d305023e2a23dc11705820b8c3aa845b0eba05940b380cd12c6126c0b589310576056c23d869f095a197c26f877b0c720af424f447b8eba045c16082e30eaa116c0b28167019a258c24d815b08f6137c788816b1262175c4dc84f10ac226a40e98f9a89e30594066875d022e0b04171875508b6059c4b1849b02b611ec26f816b09e224c22ebc75d022e0b04171875508b605940b380cd12c6126c0ad847b09be05ac498855f09e3183424fcf1100f111ee08b8165019a1ffc40084e705a612a425589bd1372159432085d70a050b8e3ae8165019a045c0b3849f08f60b8c25484ad137a186434f447b82ca03340b38963022e0b04276845508b226ec4da847b15d611e223dc47b0c1a05944e0849f02d624c428280791dfe1cfc2bd447b89e20b9423d449f82ca05ac49884f105ca0edc1da89c1136a11ee28a8ec885c7045c0b28167019a258c24d815b0cbe1db408b816502ce03344b1849b05820aec1718595060611e604b89ae86070b8416d821085c705940b3896305b62adc4e2862d025716a404c89ba819b05ac0b3811701ce24941718991076e07840b280cd0d3e191409584af05820aec27682e102b60b6c31c87790ef63c0c2bd85050c620f7c24c865f08b61d5430585950eea1d9c3bd815b02ce1264311865f04f611544bb85ad13150b8e0b28167019a1a7c322812b02d6045c07384af05820aec27882e502d23b24282847b0c720f7c3bb877b0efa126459a865b05c61d54584851506050b8e0b58167124a056c128845b0bda197c30f83ab1dea26240e9856312e903360b58167022e039c49282bb02ca03344c885610abe25d40358045151d03360b3811701ce0b0415d816502d20b8c24f875508f218640668982893f05ac0b380e7124a25d402283b703c2192c25782c102b6116c096816705b61264318899485c704ac08b816b02ce039c49283b70c9612bc160815b0ace15a44c48047093e0b8c3aa84790c32260c4c680ab089e0482171c45b05c5127e0b387e10fbe0b6c24c8495132a262c4e3862c85c705ac0b38925076e0784325815b025b137c7888076825705ac0b3811701ce24941608165057a0a8c096812b053e0a6c34f89751306158423c89910eaa0edc222411782ca059c4df8117142e0b8c151829f0d3e15844f342e382ce263c0b289bf022e285c23d8a1b050212940b4895905c6286422d82510eba05ac49982bb02b6127c34f84bb0c721dec3be865f1dea0eac0e98a0b0ac6279a24fc16b126605944df815b0ac2157c4f38a0b03a612e41d586d688f70b6c318411782d225641718a190eba059c4c7816b126605944df815b05b604c43188a1a80eb01d41db81e1022e1b5a03ac1e100e904c60f08251050211ec03ac131025e0b2c77f807488f70a0425283b703c2116c12886d709be04b4788807485c71d740b4895902ce263c0b5893302ca26fc15d84ed05c2056c16d847b0d9e09341218249139e27fc4f88b0908f2285c34f83b70976127c31686070d4a286c2dd8a05094a1164171449f82d225640b3898f02b616542d685ab141a286c24f845514811d7615d8a568d9f2a6c23d875d02d225640b3898f02d624cc15d84ed05c2056c16586cf1dfe0c343b38a0501322834507860b0a2a285c1db8078953705944df816705460a6c34f847913fd11ee0b3898f05b609e414089f108f6286a531c09914190c3677f830c941f16542d48a1b094a188a3aec16b126607740f089cf1612285a30cc4e705a61744320447b8b5618b223cc4e705a6174c320430d876a01e2181c01d14c5033606680ab15410aee27382d30606190415d85d30ba20c340b28169019a0b6c318816b02b6059c27882e5137e24cc50d898f12b2283c4ff8647094a0a04058844f096a090c14d8a9b0c2e2a742f78ec9142e) (ReplayFast.packedGroup 6 0xc224dac0db01be11b400c49b18d6e00e24d7c4bf092126a62178312934b0d644d0c4bd091d265601c8f3d007d264e141820885bb057416e49918c2e18424c7ce5d07a9263678d8e2e93130ad42ee498786e200fa4bbc36504e525d675f8f4102f525ce48c803c87cb17941f2497186b22b844e64959854e3afa499c2b10ae5249615985728fc3130c0a9477384ae037a3b7c03b052200f23b6c2b302b11d960f3808a80830a14020475d823a09c23acc6610eb106a60d481a704e11c0e38180b48eab0e3c1ac8a4706a91d0e23386028e2f13042b5471380460e0c1b283548d930c2c1bc8b0f06b11a9623e852d1cc51a7e10985e08d2717d42ed467583fa184c10986330bc1193620886378902397a312c1e903951886270848e85bb191416e460d82c22c1a0cec52b033908fe322823e822f058408b45c5854a08d22d7c5310e85042e120810a8b5b008c57f45ab82c62a9a17dc2ed05f5169e18f8a1085030ee4140424983c209222adc367159515462d58164819b116c06641978a6a2ba20cac19705be06522a5c45b1549151e0488a0686a7008c1a945438a66150a278c2570d2513b6299855a868b14c41a244df84c61c4a269c2af15e5127e0138ac089330adc56a4479856e2a621efc2650c6d0d7e2308772861b09943264303855628aa16ac40f1e8d0b0e13080de85830efc044428187760be213fc2d105be08c2124c3b700ee3c042784225882a0c22108c22f1d7d076622b85070bd50596147862e8263078c0e5412f83aa15ea096c1e5055a05e40e5412b85be0b64103410b8542113c05785c302e2034c11286c90cf9033612885ea80eb01d40b2816702160334097812d01ce1ffc40089750d3e12b40b589310936165409582c108b6192429c815b02620d6c1d8835f0cbe120c23f876d14ee2ca431080410b1e0f7c2a58502826301d4085812d01ce05940b380cd025e1ffc40089750d3e12b424d812b0582116c32489b70262151c04b89af0132140c2d389ba826305940b5893102b6270430683b7050104b60b281670216033409787df0fc225d434f807512c612bc0b589250b2a04ac160825108b6192429c815b026208444c8812d058607644b985510a9e261c4de83de825b059c0ad82c102d624940b28963095e08444c882a3025a0ec41248995130d08460f083b7025904c60b3810b025e01d41608499092a0f7c4c585af013625da097c0cd021601d4108813101ce059c24b8987092a262c0b58925025e26441db81e102560b04128845b0a7209fc09480d30d06197403c427f82d6059c49283b703c213b403b8eff0e7e3bcc283840b05ea2612108c16b02ce01d4085813101ce24940978991076e0784257812b0582094422d864902b604b2097c16700ea042c09880e7095e04ac160845b0c9203340ad812f04fe137c32f8f110eda084416a8972842304bc0b3853905c20b6c2a783df0e2e084216ac16b02ce24940ec807884ff01d4085813101ce059c0b5892502560b041288649019a05941d883ab130e26242a889730abe076434f82a305aa0922097c1670932125c1ef854d130d04b6097812c849305ac0b389250a72056c26c83b1130e15442a6827f07be3bd43b78624826305940b58931019a092430681d903a626944d48551136e0ec42b08130849301d40b2816712c6126c0b589310256042c16082510c92033429c815b04921a7c16a813107620edc1d589b7138226e42a8854d0ac626941ef89a904fa18941508f9c8263042c03a816502ce1a7c16a84ad12c6126c09582c108b61924066853902b60b6c32f876d02610b5616d862f1605092603a816502ce258c24d812b02160b0422d8649049205940b5893102b61714140c49f09bd09260b28075019a14e426984ab1372157c4e0816502d624c44e384f0826319d431783de825701d408580cd0a7213b4170816b02ca0924073893113860b5409586a50c161c4c4da850513821834779830d0e7d04ae03a810b0492039c0b289c310021ffc24d80cd0a72059c2ca897502561a7c1ef84ad16060a0431387651d5a04c415e863882631654124810b00ea039c0b289c302560f7c140849b019a14e4313876d05aa059440087ff02d624c427682e1061a26d428d813085ab01d4085824901ce05944e18169128e268416a8099137616b423c42d5821601d4124816501ce05ac49881dd1386033429c84ed05c2182c16a807902ca05ac49882e109da182c16a850502d2251c0ee866f1dfe1b8c39f857d1382145418189b485ab0edc1da89c10a2a26d2124c075021603343aa82d504920b040b58167124a25c40ee824d05c213b430585050a7215fc4c88ef309af1d0477d8186842308444bb430388b20c72124c10b00ea1d5417084ed05aa182c28280cd0a7209240b58167124a26440f083b713c5092603a84ed05c2059c4c982d50e2501d60b38075131d04c63ba8608825f04a40978f1f01a504561db84f080eb042c06682e102d605940ad816705a605a445a88b3137e256449981150262092450c864908b60c0c4ba869f054612ec03a8a170a66135c505856313ce288c0e980450da62c1c35d875d037a05bc11944d782b6042c0b289bf02d624cc0b4895904922864324845b026204540b380cd060622cc45a89750d3e0a8c03a8a17097627fc29c83ab008e135c0ec89db0a9e)))) (q (q (q (ReplayFast.packedGroup 6 0x297c0ab81f303f313342b840f582ba05840fc894707ce05740b081f90f5a1eac07a47f783d606aa3c3c2ad138d0fae0f681aa83f3299c1f3816302ba07e43c2878701ea24c20fcc3e704ae04740ad815d00f600340078085006e139413882ad1002057455c802104ae084c0fc89bb08d2037c05c856683f305741f982f715020fac3fc8f3703f10fae0dd817b15ad07e60b0815d15262bbc05381f887cf0fac1f3816102c6057408f807b123a01943fb825701721c844da47f782c605743c28787001516e6405880900150fae1f3801f023d0f9e79e8adf001a246408f802b010a00dc1f383eb059a1ada2b3c7ff1002002a1f5c1b504ae139426e82c902b60574138829507d626dc0d289c487d7095c0ae87f50fee002c05c8ea887cf2b7c08f8037010a00ac79e800f1232095c0ae86b7059a0a5414683eb0fea1fdc4d1800b039602e47c989a705ee16e41f38afa87d71adc79e8adf023e00dc042802b001e1374164815d059a0a541f589ab034a26b21f5c257039605b41f5846901be02e400582f905e610121f5c6710626057417b85b907ce2bec4e4880b1cea02e458f8ac71e522b3a1f3c16d0ce2095c17983eb1cea0f9c05c830d046a140c2b385da8b7316e418680b91cea13f42db43eb87d60fa42c88e3695bf058c0ae8e0712612a2e56f81bb15153cf60ae81611c0e251a4cfc035133d3cb60448f2383ce15c2754c17b04612c061e58f2c95f72bec1fc8b009d4703c4703c2871d4537fe12b8dfe9c031d1c7158e35081e08747a68f8e845307141144677845e05f20fcc1f90cee02ca6ffc4631e45341626082729a03305c6208483189133fe67f8d0108fe12047004d019c0e120c6ff4cff9a0a340423e8cfe9b6736b466f8cd508fa334a6d6cea9090612046b74ceb9d6e31ca672cb211b66339c2418dac96432c84240847d19c92c865908cea9e770d2c2484ea19d4202da30bccd90c2e336a310c621080d36866ce83f91b4110fe220843f08be0c4252ac06514aa01a279cc125021d3cc635e877c9e5b07d40444f278b1e0fba112c1f90d7e38d41124f25855a07a41384f1f88d6180a78ec57f1e37155c2a982930c5d3c662c783ff07d93c5e22e89709e07117425e827291bb3c0c761484191ba210429e88da9e27148c28e81f31d813c462ff846f01960324785c2af04653c26107826b05520422781c2fd14420fba780c25503213be612d825f0a453bce4398877060221f2778c16d1a353bb608384c3021d3ba61b482f88c1b0a6c306423f896608fa772c16d14450bee17d82fc833f14bc0cf4b258a562c92097c3a9025d156e29a855a8e2714dc3894ed780f60062244c48906b13b3e1778e3a9c9714b47254ecd83e629ca763c38f1da93b162988ec49d7b06d41098a029d77062c0be4ea588fe387274ac0230ea93a3e0da8e8c893f009c24f4e8d8a5e068273ec16d1cf30bc47934e7582da002a739c3911da939a62bf851c9cbf103c6a04e5d86f23f52723c21b03f9171e2db85b103fe178c0fc8f1b0b8d263e207898f1cad390e668808f18d1390622e85de838708ac0e18ebe93730c5c4dc4e1b8a6e288a70cc52f14a5383e2c685ef0b612646293899095e739243b081fb15e618426e1c47f1b9d37066e08e0f0a62370a6e0c52f0a5a3702385c4811c1d1bce23f870b0de63c4a6ebc5310a5a326a6c2c57f0a4133a612a8232966f006c00b81f103251a1e343857f14e92cd6630808f19912cc6637808f19b12cbe10e8aa6962316345884b2d965637142968dd0965714bc2988e18965304a40764b27964a37246eb4b258a5e14c470d4b2384c23a62386c70d08312c8623f8dae963f08bc04a4b03843e2c0a588c40516212c762d8828f040d2c6e696858d1a552c6663a808f19bd2c5e2c68b10962b146c7534b139d22198609f86610ef92c462f785b4961f06ec74e4b0d89060d1a584c39d03652c1e10d8ae894eb0e740e38a751469294e398865914a51d5629b87549607317410d8ce895e718545794aff9f4216d2579c1ff0b6d2bae1028d68887310e418a46e58bd61b9418d4ae9840a3f0256ac42d06292b2e16b80de95830e6c1c482729437286c0fe4a0785a206b2350c6a11ead1a1e18a839d038e28d476d8ac1140e1a1a560c315073a071c51a8edb0d0e00441884ab786560c4a551c2ad0395127e53e8391093e2a8a553c1bb0ca9294e52981a0954b10841894aa3948e0d62550c2590c152a7654e80930122313254eccd5011e31b254dcd5b0122319a54cc35b1db12a3e633808f199d29de635808f19a5298e37b871c94c306d47ac4a579ade024c66946858d0a034a066c65b01990c1e1838e3c94ab13340aa46db93721b6c5374a4183e20b0251dc4811413149c504474183de3b22334ce25030a3bec3a0404f8cd2013a50dc0ed0d1e1b1250cc46508d206c24e6c001139a0d6250bc1bb1dc52846295852f1b090c1620a8304941f149c72549c386f2270a506c1b51eb9279e3948e631c6a0fcc4f34a0b9d7e09540bd4a0783e227c2502c07b002927fe03d80388dc31b8438586c893e305ec75f82550331279e77c82f693b7087c78e42c3858600624e7c9b50029273600089bf80f626fc2618066938f079c13849bf800226fa4e1c1b51c790c2e208830a9383104473a8a6e937f01ec71e8067137b0acc0aa49b98822) (ReplayFast.packedGroup 6 0xfb20b9c68902e5169e45f88c10a0500ce01988dc8b3f00cc3c340578066015a2aec0331e49156e0198f168a6b00cc4b8452b80663412279c0331e0513be0198ac089cf00cc4bb44dd80663a5226dc0330ea906a601981a8880300cc20044d58066291a1f3c0330b590f660198ab286ff00cc51042fb80660bea18dc03313c90c3e01985a6806300cc01842eb806613ca174c03305d10b9601984ee85c300cc76e42db80660baa139c03304e509c6019827081730c7c1b182f880bf3aec7bd80b900bd0b4e013861e8593009c2ad41db8192095c07141bf864a26a20b5c20d10e105a61768ee482cf14c41a4415b86ce14d42a940758f2205c43c6403382d60b2455f81670066056c1b780750002076a03ac16905922afc0b3816b00660bb403a8e7482d3296455f82e102d60b940b48015037e064a164c2e105b60b941698a6882b705ac0b3815a858f14c471442bf804e29c211cc52d07b107e629a8558826f19cc09b41bf82d605a419a801683130d9c17c41878ac601920bcc3231d85057e1ad8abc82b700ec03ac02109ce124403a82db05a609aa081c7090de2167a07bc26101ed040623480dc81eb018406f40ef804e01b2074c6090dda030623383ec816706240df817a80c3118c23483ec80bf11a43b9405788ba09ca029c2af0196054a027c0cb02a901362ef8640805b097406f402b8056341c3858e0a805700ac70984831a1100ae23f847d1a1900460088257009a0abc05d82310022013405d82af005a095c015800d01dd00ae008804d0176095c4da802b0022013405d825702c6057c1578781005a013c029800b1f2624ac0bc8069099a055476f80ff0ce224bc49683d1158d014e0b78011009a02ec157802d0086095c01584dd05920afc26a815f02c6017c030802500a6248c754892909a624b4009892706020dfc0de86bd0e01013e3c1800d00b205ea026c15f005605740088163124200344af802d0faa25943eb804309ba136c16482c709aa01344b580e90dfa013c07a85bb01663b6c060896700ae002c05c823681671f543eb804304ae0c6c3748efb030a05bc1bf896700ae002c05c8239054a258a027c2570166013c4b4896701fb0c041bf40f582ba057c0158011005a25940b189210faa1f5c26e84db058e03d44b3805700160c7405c86cb0eae03f207ac0e90dfa00ac0af815d002200b44b2804309ba1354060837e81d305740af802b002200b44b28163124200344af804d12d6137426d82c70cb61b8c080896701ea03a44b785bb0ba625b428685ea82031aac0af815d0faa1f5c0b1892105920b1c02b800b0172013c0c2810102de16ec11b404f8faa1f5c282850d009d040632d815f02ba136c16380fd8bd60c344b640f58dc6196c015815f02ba00440b18921001a257c01689650086095c26e84db058e0afc26a80e90b763a443bc86ff06fe0c044b480b30baa17ac4b640e981820c6c282850d12da11bc7d740c184ae0c044b480bf01ed00b6008802b02be058c0ae802d018224844b2800d1602257c4b5804d8a16013435587391c49013616482c7030d00b6008802d009a0abc05d84cd02b1013601680110056057c0b1815d12421f5c4b287d5001a257c02685050a1614344b5804f92da11bc2ae8a1c809b057c015815d0022058c490800d010a003c4b2802d06f22ae4026816f154625840dd8a890a4215fc545852b15021d44774835b1c5a2a12026c15f02ba257c16482c7030a1aa43558ead0d721ce40af815d12be0de416482bf09aa058c712896b0ac6157c4b0896f037a18e4297804e805b01340af815d00560044016867112d102ce282850d12da1754376404d881a3b54008802b02be0574060896512ce0c045418ab90022058c015815d02be248400680f50faa1f5c109804d0cce19e434680b31e6e03a455440b382c205740598a9681eb06d40dd817b15b10306008802d855e02ec1f3815880230584015815f02ba24dc07a82af0022054423c815909c61334016802102c2057c3d3815d126e1ea47c4893a805b057c0b0816312362c047964011805603d40af816102ba24dc4f58943055e1e9c0b1891b0f5203040058011127207b401680890582245c27183c512820c3c49e8157127e0c04014810316160d0c4a2401182c2057c01587a70f52057449b80c101ea002c0b1891b01fa0f240088b010112079c49d8101099e07e2008c15f02c2058c015891b01fa00443d387a902ba24dc0608ab901ea002c15782131e6e00bc0118157127e130c266894512820d0c5428aab02b62bc43328e9c82b706d40dd817b15b503f60b0815f00561e9c3d4815d126e030407a89eb1286002c0b1891b127a006c0f8893b0202138c26184cd011225144a0830f005e008c180893f06862c2a07ac15f02c200ac0b1891b02ba24dc49d80530f4e1ea400580fd041d00ae0158a6681df0164754402b81ea0abc0ad802b04ae02ec3c080ef00f602143ae81508f0305b411840ef81ea00ac07780bb055e058c3c0815502b203c43ca8e3a8f0303d401583e7817613843b940ef81760abc07784f109c20552015c0f5055e05840b1802b00f6007c3c080150efe002c06080ef02aa13343908e3c805703d41f38ea3005605843de80ef0f591ef6157816102a203043d6c7bb0f7a002a1f3c0f5055e05840b1801504aa04b448f80f109ca)) (q (ReplayFast.packedGroup 6 0x21a434a8e2700b2010c409829b027d128600d801505ae0b7c13d871b0cfe1f043e184a1074a189c29c853b0a82162c0d689488e37237c46b84a1074a1c6c313c6270ed61bdc1b0471b85ae0b7c29c853b0a82162c0d689e08cff05840b6823d05ae0b7c057844f04fa034c33f86810ece1c6c25084a5104a1f940b8812510b201ec713471b8c8e1c6c31385390b16222446983a911b522261d283af11c51c663dc88911146225c449816109420e94323827b089e1c643b386270a7214ec2a0858b035a2762085c007000613ec16b82cf097e1334265835704d6044435b890702161ee404b87dc8217001c001811102162222483c05d1c4d22263d980970fb120e600d8015079209cc49d89fb08091fa60b68ce511651b466d9889a821720840b6817119ca241c3e5810b11f10e6e00d8015079209cc11e886d0f6a2074444839b06761b4442887e91daa21f4265810b11151fa627d87db898a131c2b946d1879213ec16b82df1c4e017403d849f062a06ac76584c70ab229221cdc6470f6a058443684a7000e05b417a832507fe21d447084a1019621f4057844f01a61a0413e871b02e20e941d7885110ee158c442427d98fa32242078c8083370994131801502da097c12c823d05ae0b3c13e82fd073601ec71386d10fd224744368851103a1f6c0b880351de2365441c819b1c99247648e8971813e1ee248ec91d013e249e3d781710f6524760b68d1e8fd3001c001826b01321eb2368c01502da225443c88290f8a21740b081d102e20a6404b87e9006a211413b8ab50da10e6e2fe826504c6006c00a83c90bfe097c13e82fd067609cc49e84ff0b6e13ec16b82df059e245c0928a7d07363b5449384bd04d225c23f7c91d0fdd25c617e8cff116509f616b827d12df0494499c93310f2251e3e280970fd124ce4998099126e1f6a13ec01505ae0b3c01b826b115e1f7c04c893284f309f413c89d6926724dc3da48e18992031c220442b8b4618ba125c1f302da118c13082730b0a064a0a7c16d19d103b62cd824b0bd1030e061839f018612fc26684c51a82001c0b6800301da033c064814f04ae06ec11982a5022224ca076c0ed18e5053e003816d046e03244a0825704660a9442a40ed81863504076814f085623841cc8dea885706ec1cc8c3e829f03b40b680a9046e13fc00380c3098a12fc1f88d41029e086c470889703761044623414f81da13fc00380c3098a12fc1f883791a82251c61d8df303763a0418540ed873e030e6a9896f099e03b410d8d41128e13ec061857281db053c4b7814d085603b24b7c42b029e000c036894118e6000c0a7806d036a23846a9442b829e000c25e84c900da06d421588e112d2001c001811112dd23866a0894704363a72215c003029e132403684c9097a001c0018969022223846638d190856387c23f88b292d3001c001820f054e1ba2470c4c9097a001c001811111ba317421588b308fa344a0a7c00702da000c27d88e1029e12f426484c712d215ac0f48aa303960a9c088897112ee2374685843518b925de70a8435198d25c60038003022225ac4b7cdf911ba33f24b5c21b111925a60a784c712cf13ec2b9414f91c2350427f800709f63b5461f81bb029e15cc2608e1507e2218423e8e10829f238476a8deb09c205b4713814f046e32dc10d889712ce130c3fe80ad01be1ee24b3c4ff000e0fc444d8e1108fa3852470c4ff000e25a40da88e102da001c00184fb097a1324263856b03d2072c153811112660dec45649339896237460c48e1985e0dec46f896b07e223844b3847d0822331c0a7c16d09f624cc267814f12db18942b549679a82251c4b38933024e01424b3cdf302da08dc4b38cbe92d70dec0da8d4108e639fa4b4cd4109fe001c27d8969037630ec2b989e9098e13044998c4b07e23024623847d158925a627f800709f6216c1bd8573098e130462583f110c211f4623496189fe001c4b049678436224a4b2c8970602223a4b1c1e503952586232845f07d9257e1c38272928f14c46a0494586de0bf2499c00702da13ec06480cf1282095c49982329283001c0b680c91f52033a49ec4ff000e0fb425e83ee927713fc00384271daa12fc1f840ed824e326429884ff000e130c0a483f118ba32fc23f80ed0d1e13d249cc16d032a000c006826101ae064c13981eb077200f249bc0a5013e1e9a498c3bf007523d648988f50b362222497c4ff041a097458e492d800e000c45980e70acd24ae1e083c30a3920c641788310a0e208a494c1eb1d81014e0298156924f001c001814900da041c1538923851209aa490cd4f040a360a48fc20519b5247600380031b661f54087491b95fa356a46ec48311652306359868f01d522fe14281aa90170984001803f007607ac0068ec090030a4c2a787d783de06b23eac00700063c223dec3a506860df23d4c285021d1e562988e528f0f370c6e8478399de11f46784779800e000c1418f088ee722ec45c8597115d1d7627f816d046e08c415885da8eab2e4c5e1821d174d093e12785090bd51c2e2ec85728e033b5457284bf04e51bf60a080c88dd30424143826a8d9739ac34883f31cb91af614a86b68d732dd41028b828d53131417c83b9006119ce4d783f08ce3163c1ff80328ccf11f471f4665964a372459385291b9d187e0dd80508b5b0dec11c40338066) (ReplayFast.packedGroup 6 0x22d24dbc2f305e226ae260848c92933f2455848ed8012133426280c891c3098c13848918a2a3a9a434c1f51e450cc61988ec2907716a430542e38c820b8c31548398bea1902330c5a90c0d114e055824301a503b622980ec89530f4425483dc8c2312e4090460d84ca11bc74c42a985520562301c0bb0c03133c0aa4041850e010207ec4b101f917e62e88f528bef118c139457b8b2210a41f844eb877213aa26bc283054e09c21b9ce490e0e1d840fd83d70b3a184213dc57f1f65065e329819705ca0622136c3fb04e509a673584f306a508664ed8f988217184c0d08633036a082a03ac21909c2042c12c8075099613fc26285e10c06099438c84cd09f6098c13480150036241c28a856c84d305b4134827916e109a631387b8843301d410c825f88d60eec139421984be096410c886d04ca042c1318976843301d441c810b04c6097c132821904e60e8c1df83bb077a26b429086b90f1e2214134850b10e509a60ee816d172609b40b888508433001c131825904ca17e4230846b0196006c0c2cb5702da234c5ba4075800e05b412c82650432061403a8b7504d209cc2fc846111a6032c5ab426980ea2dd40c2816d04b2099438c8b5704362dc203ac18500ea086441c810b09fe098c12f825904ca0b5c16f8015003611ac78f82730b76129c19685751d9218f410585e11c4e0164214804300f606ac13d82690f8623a442188070c8a09dc0eb860c84d308f41b9840b02c202ac134440b8fa61ec43d58645053a3a4c13b81d702ba3aba1b9c04304e6129c11e89ab02c20dcc134c8150fea191414e826886e70a6c09f869d0ef63a4c04f840711ed09ee3da887711161fec14e8e93015619820c2c26504b21ee40b0825f10da01d410c88390216098c0c28015003611ac78f827304f60cb627d863d0ad509ee2dd8893047a0b5c16f8ec90c7a082c4528e2700b2191403d87fd03560a8c41d82699d2609dc0eb8eae830b096412f894910d901d610c810b04c6097c12c82650c0217dc1398719030a01d428a801b04f204be35c886c80eb0614132825904321804139871900ea17dc41c810b04be09a40978279936e21a2097c2df043201d4132825904be042c41c86010bee09a404582730a0a08f43dc886d1126227c097805904f509a67b882730e32129c27f8007000613ec16b82df059e0cd42b7856b1c4e131c26084cf008601ec1f883590c5e09ac0d5837302221adc3f7819b117609e42508647065a09a444d889118d60d0c449432d83be075c4254269938a1834408412f913e214c0ef84d7025d0616282883902da098c12c8265047a09a44498b710036145444f81df0752061435587390af509a603a82190c0209cc2fb810b000e098c12c826505ae0b7c167826900360cd4196851511da2384205893c91db09cc4e384ff000e05b400184fb0ad613041ac83f104d6100c0888ce51b4223b24e3c4fb138d1c6600380c70992032a134c00702da022c5c488d316b20534063407582da098c132801516e2099413180150432180413985f709fe001c00184fb04b20b5c167807500ce2724264814d0292130c28a8ed504d20d641f88767136e224c44788970e32226a4dbc16d11a6088c5d5407590720964713807504b220e471389d704ca098c00a810b04be26dc4298049169126de35c89b693af224c0b8885a924f249c3dc49c9800613ec03389c7899e15aa4d1c33f0da310cc76a427b8aea268c41c81df094e010c08584ff000e000c27d825905ae0b3c2b584c10c5e09ac1ac83f1022209ec36889c58c96001c001860d0acd09ee13d88ba9357010c003800305ae0b3c3dc87cd13561eb43e989c504d20a7474987ab01ca1dec34e8aba938b13fc003816d000613ec2648149098601641ac83f10f96249c67249ab8006133c2b0806c8433099413189ad1072097c4a489c510e608641e583c5110a148417c850b17610866132825f04c626b44a487b5138a21cc22c887704b221b427483a31072042c11e878f136e07747138043135601dc3018b750cd619bc77f85bb1d5a1a0439f80d31c4a08644428e930ac2222a4e2c26504be098c4d689490f6a096443684e9074620e4085800709f60f241e3878f110a07744db826d0ad6141430185d1019621f44ddc0af16ad26de3c7887702da000c428806902e201245a5426d9c4e010c13649ad802a0f2400d49ab8b0a14824d3c4fb0b0a15ba4d1c4fb098e15aa4bbc01b0d71252608586b8923b1e2400a88270f5e207c0038003018e1fcc03380ab008e2d1a46fc4fb0ad5235e64f840f1945209628a856a902f2094417800309f600f440b85570a7e2d12469c21f04362e5a444c5c318e521a65ba821d16cd17f616b82cf0bf920e613182d7059e09ac4104833813e2252409c16d16e11d560b687548fcf0b5c3f1c2cf04d51dae4138823060220aa3b3cb6916c223745aa445588aa1164462410b821617cc12c82d7059e1c6e135816d111a2dd45c2821d16e11c66180802a8cff132421d467d85f22dda313cb570943128444b80ab101917f6135819a894302b405787fc87371f8c3f683010fcd066e00380030f59042e2f985fd0bfe1654003816d04c6097c12c8265047a0b5c16f801500360f2413984a7033616a41cd883906760bd41ff88e10196042c38c84a112021f4441980af089e09f406981710cfa))) (q (q (ReplayFast.packedGroup 6 0x154400e800908d611bc23082ed0c0a098c12c801b019625dc43f87b710de02bc5ae44378aa2007423784670be20bcc176862f052a246c3f587c7012e21ea205c6450cc500762a8801c87bf0e4c524423f8a9a0dc2052c851053e279200ec0a502da01d40c1801d047e119c237846b1d860d0e00d8b76847f01d4304863d04e503a623380719d862dda00ec0a502da01d40c184ff000e007403880d1068603a4233846b0be20fb4761801b0d72246c43c40e989fe00741a185e101a205b403a800709f6182c41d827301d207a411f827e81d3001c27f83ed04e6178400184fb1d92172c31482ad054a0abc2b984bf072603a21a1c075000e000c27d84610c1620ec13984c5099212f449e85cf0a6a18a42c185cb04160a9c074c1110d7a1fbc04b809910f101c6052801d01d211bc1ef830d04e610dc03840e9814a00740b6807503061ed407481e903ea00541a185d500e21ae21a1c01502da249c5b840e9814a1ed40b6807503061ebc123801d0b76200427f834301d228cc2f087b90be209cc26284c908161f0a074c7d30b76175407484b30f910d0e052801d068601d427f8719146617c41394343803a01d411682710512066a0c1c1f3032501c627f801d0bc216ec40080750be216a413984a701d202a411685cb03ea07a4038878f10fa21e444587b510a2112427882a10ff62ab44f2869910ee1c3c25f841707a22202038c5cb03d207cc0fa81cd015209cc2538801000601c4427883510d61e943e98277048e058c2788065102a0a7c55680450d2a29ec36640718c8a172c0f981f505b207340548273094e084c4008071106e217c40c885d0f1a1ecc13b8449048e058c27880e30ff20064151831705963ccc2d386e70d5604fc20c8183008e2852038c6450b9607d416c81cd015209cc253880105420d0c27880e3002201c412385a71d621fd4556878a8b4f091c322869d157a09ac41e407183e607d40e685a70f121fcc34d80450cba01c22e5cec90c5209c22d3c1f503e61e2455687f28687001c13984fb047f27a406440e980ea05b4186878104fe1ed43e987b1052e0ab415781930c8a09dc3d987ab0f5e073c0ae8e91048e3aba00ec80100ea13fc003816d0a8a172c37686090c0a224407484e11e2208dc00e856306861f243da87b90fa61ec43d985c304ee073c567823e868705b411b8ec3100205841a18895108a23ac43c88f710ba09dc0e7823e86870d0c04f887c868705b411b8343015e169a1a1c16d046e0d0c2d3c09f10d90d0e04f888b0b8632ba00ec16d046e13fc00184fb0b9e15341aa848d003a23242d388c5111e230c3df88c706860f440578cb8803b000c27d85cf0a9a0d541898ec3003a1f243e587c10f860d0c1808dfa8b9f13ec524401d82da08dc31485cf05a207d40f9801d0e35173e0b68237032609c4105801b0566189a2e6c1d11f35172e2d487428a8b11bc13286088857098c0c942f7893a114438e86f70245029621585bb0aa215142c685910b9a172c2e783df1f2e14e42a6862f05ae0a2414a860b088e119c23582f7129e252c49f80a5013e250a49fcafb014a26144a6809f127d253624e83ad132e19142598663053a260a4a5cafb052a0a244a5894c929f25444a789f692a3262c04b8956929b25fc04c89509297252c4c0897b12f2191425989ed16cd252e4a5809912a5252e32284b301322534531894a929f253c4fa897d13de27e44f9816109460a7432284b315152d9e24e8a8b875a198a31dc29d0c75168e5458416885710ac30285a30a8b140c2a28ec905b22d9a215c2df05ae3b242a2842b0a0527b614e89ec960b12cc322829d0b862c143314a63875a2bec091849d14c51dc6322877096cf18bc31885a31fad2d862a4863096ab117c2308e689697138c274843c968b0d8c1394b27897e130c036465387fe3c9a164c2c9004e10041c28652964b109c139497392e600ea58ec3bb0792019a585c4870af5199e296866695fb11a41394af18ca2177a4afc39912bd2bbe296837b0ccd2aae1df8aaa95c7106c139417d82fa3af40bd4adf897a124256dc48b07e1272e0e289cb05623afa56cc481090637124efc37b13be0bf23a7c4e91d65062e36f86f10e9d00be0c5802e84d33b547b0826895af130c2474ac789863eb2560c42d07e22afe1f68ed515ca12fc53f8272957b075c13b82ca95730a9c18d4a27801e289a55bc4bf077209ca4ecc4c50061017e191842d062501562338e40805f05ec17683351eca1d4402f8019078a39d402a802f13b12ad616682d903952ace2c883ed083a09ca3a4c12908221d22558ca7f1d852aae02e8764850311ec7dd84bf06d6062414082fd155311941394a9783ca064416781ca8a271794289443586223b54190843504e52a4e1e0833e95171c3c3bb4a8980ea089c2ef4a85803600541e4833a950715bc4eb856a950314b46ec4a7d88462ada538ca71197610bc7064a71885a10c4659455b8ab60fba536c08100cd29a676a8ae505c1299e49a82fc94b312fc2464a478ae63b543198f80944f079c5364601856e1802510c0bb02b113660f9825504e11346022829f09a213645134a1d801e038207ec3a701f927ee02d847893cb12ec0258b1293c33a4479881bc93b70a6c25c813e93b3079c04449d7856a19024e4c55315c6155a4e3c28904e1271617982f11b66) (ReplayFast.packedGroup 6 0x99a5c2c7eb16cf158c28e4b3784b6081a57dc24304a22282460c8c103412bae71382068c4b05b43124acf80ea1bb2312c2a70c492a1610385b48f5705740b087aa8b2f2a1447a8597110d2af67b58192955b0d2c1b8496382da258a3dbc38b0f6e27da4b1c2a712c52a2e1f7843e9513191c3248912950b167447a4943803220d4422c08110f520261df83b9077a250a13bc4bb027d045e422885d101222543e288f311ee09dc0e7829b0b7e192408b4a7b800e031c3fd886d10f21ed4536c0ab068517de00c83d9077e17da531c45f079209ca519c16d032a24a403a851c940f2e740dd8b509063243441849f990ae219c28688188faf117c230816d032a24a45aa851d05ae1f5a4fbc067073e1c3a4fac42104e5216e4868b508f370b7c07147858f0a201c3cd804510b51ffe3ff8793008a2152336c1af0cda154a4f9c27308c6022404381f107b1079e0b681e693df086c4f6c343115d19b614983ea80e701cc7e5866d119623c446d86f5024527962e88442938b3be47894801800620042a6803c909b14744264943802e05b428e83cd032a23bc4868942937b13fc2d8820c84cf065413349bb9142143444744ab88b612ac3de499783aa07843c6498b88ba01c24c2caeb1a8d1f3e10687c90f9e1ed43df87d10f8616641808aeb1bd11a160b68ec1032a07cc28e45e78bce0944342404f856e11bc2e9804e9307058c0b0877e909f086c4274981800613ec0e08f8489531254254497f800e032c327897d88d225ee06b807092f305b478549778b7611bc3e385c092af1ae4438494782da368445748298a3e05b448d882911e6217447885091a4e34ec0dd8c2a926f001c06584ff0bbe24dc4ab89470f69255e4ab8833906621b249bc8eb126e21f24acced502da09f43fa8957815e31ca3d8c8ff0a1223f229ec7cd0f6214f43e8495380b62bb24a3c937128d25462ed8236929f3b242b6494d82da21f443687f504f9252e1668a0692870eec00b8b7e927f05b427d856d0ad60e2c15983b907760efc0e581e5003219f2477c3bb077e006447747c782da0abc7d345c18b821f1c47f45c18b82240c2df8896922b0abc0a7490d921a242c28588cc921b142428688ca91df0ee440b48d98a1204d2425c18100322cfa2a0c5411095235e0b681f1001a0642464c4ff151114fe29f8248909b05b442648c5904e03f4411484d84c2005c0ca484b909614ec426488187962202461c79f0f361e5c454c30117b9220e00380cb0f3e1e444dd877e910313ec1df887b00b215ba43fc01901c5153e0f081710482153a43dc16d09f60efc0f3856e8f7b1ef424b8f2a90df0e2c00184fb00d20f2c2b740838716000c0e0808300d1218e10d8d52909f37ac2088df290930c34334483b82da000c0f2819114da072a3c2c83b0ff201243c2483b8096011c3c6483780ea05b441b4133879601d40b688350266060a41bc517030520d61e583c7003120b60b68c99191206ec60447e5800601941df806c8937126c24b87e4902b13ec1dc83bd0aa5079e0f381ca901f13fc23785df062631cc6b584ff000e018475a427d84fa203c6d584111b61203e20984151b511fd610e822311ad1fce0618c428fdf32fc10e8ca28fd705b459b47e3865629a2334c66909421eaa3e9c523078e147a3e5cc4f043a31722dec8bd0b7a22e21b6c32f06da0be22e0c5bd0b8222923e3c9150b862282380c31308d61c023e0c16d180630ca3dbc3cb0ad51ebe0618cba8f4b02c4458478b862611b43804743819e3d3c355c16d0d5511462248451118d1c7615685728e1b112c18083a70e1a1b522a0c53f0a82243238dc3bf00311146228844b11d51c3e1c582728def192c324890a8dcf24bc2da46ab854a08ca2e3c21f0b8d19a6093840d094202c43dc4663897a09ca31dc46b067518a6237830d019e130c1394627996e32ec1bd8c088b47170c2d182588c0b0d9c0c4846505f917fe2e98a4c8be716441f845cb9182067a2a7c50b0cd10f7e271853707bd14d600f807b14a913c6191851d08ce05e226fc067137a01a221bc2f30b223f5a205c0010ce1100e6bd82051a950d0e65683f919550b76638820518c909662e1863a847f13847df422b8052123a0f7c4b3081507167eb816d032500760f78289003a098c0f9842b04e20a944ac401d89e2007417682ef0676071411580190b4d08ae0f7828904561f8c304422b83ea09cc0f782890c5e18c400e84fd0be618f42e582a5054e1784262820a83df0d0c13982590686071400e82ef05da0cec26f801903ea08ac304863d0b960bcc201843705e208fc0f785510012001427c8535055a0abc2b984bf022217fc4318883105a236442488ef101e24240e88277048e0eb424e845105b9137e2d3801c845700741a181c5045509661a181c50c16096429a44038b52100a115c2650c09071613181f309be10ac30485cb038a08ac75f41ef83de153c7644535803a0d0c13986050a8a18f429a460585da0bbc54285a68bff0bcc17682f119fd14d6179800905da13f400282f10bc2132425e81110a6910de00e82ef05da0d0c19d88a8845709640f985cb045610aa1a1c01d08d611bc21b83428b4f0bb45bb4437886e17fc00e84e105e60bc40f985cb085612340e28ebf055e00140048111138914d667f88b489e30074237846b06870bb41a14437886e)) (q (ReplayFast.packedGroup 6 0x162c38084bf0706123c060c0c104e51c0645484db0b161c0449d800309f60d5455483c116de209431d4b6f86d22f62554c20f115a22c426d858b0e02229c1808d469153136c2c58701041e22c442a893b09fe001c00184fb098215a42478355115a0fb46258467114e139c454458b841e22c442a84db127613fc003800309f622e42c584c10ad2158424783551daa22b445b83ed1896229c28e83010a0e379a2c5c20f116213fc2ed85bd1aa50cee28a833b06ce162a30cc3bb1551136e10788b31aaa24ec2ad8ced0c3224ec2ad8ced09f6000c1ac8d55041e05b442a84db090236640dd83971871136e107885509b622c449d855b19da3b1c5b7816d19f6338420881bb18a636846084ced9aaa33b42408dba89b724ec0018cf109b62dba678c4fb000624ec1ac82e9098a2b84018840d0ab60de46aa820f19e233b42978e3899e322cc2408de096df24ec2ad8d55041e33dc6f284811165156e27f8007000613ec2ad83f0927724ec27f800716de19cc26284911c152dbe6aa8cf11c3624ec1bc8b6f1c7d33c6249820f19e12dbe297852d1b7124ee5b78d55041e13fc0b684fb19ea377c6ca88ad11ba124c24884c1097a138c270893b1162377418088a70ad60cec28a85bd0bb6030a5b7ccf916dd388e76182fd08be0baa5d2c0070006159c45887ad015a31925b7cd55041e001c5b78ba511ba124c24884bd1e3205ae35c816a9c3711f42418cfa9c2b08341078e13930a21c267ccd55041e001c67c8e0b08e6124c25e893b1e3235241068d471aa222b44388bd914120dec4908c211c1b0dbc4ce4e0b9aaa083c6a488dd199933e627f800702da124467c80330ca60fc41fd8057065e0be41e183c50032005c13080f708623dc40c982d103ca19042b84cf98922083c7058cf199f233c44594e0b999a355410788dc9c0f000c27d8ee906d21a441ab82e506660e126fdc4ff000e018420f8053019126860b689a09bf30dcc72a4d0d828a09ca550c5db15421782559c42f0122076a4ccc3c704e525ce2c88ab3090a0fba011c02312e513de04984f713310d4629b83510706341a1c2c3851a1937d61e580689bdb024473d4deb8046065a6f4c52b05ca15ca3b7c53706aa0d5c1c184d483b7076c06741ad835a1dbc0d7472384e6118423387228ecb0f143b24dd987f613521f4c3ff0b1e0fa2392c05b002d0c7e213841b168a1c9418f82f89ba30ba47744327864e09ca6d8cdb11d85373e0b6819493eb0c7c7614433886627d26d8c32f04e52fe626f808d1f460b447ca4bef9d1a3a7c5944bd3897a13141a84ae58bb21264063498d931a3cfa4d0c58f1fad13761f98a36871f108c139432988f22d2a115cae506520c4a05cc22b017236c476384f305f508ae11584db00462fba115c4dd04560e3c29b89a115a600a4763840d1b622fe45328bd29b630e3c76383110a6e0d441b38db093433b1c6e7822b079e26826e7c02909b52996240852f1c62299438286330d5e3a3c2b94dc98a323b325fac4c107bd2a0e32081cb0ae51c962138ae289ab1214139422b89aa1c941158367071e3eec5fa422b84561c961c7853706223b1c22f842d084e2a0c13944d589aa1c941c783111b623b1a392c38f0a6e37241aa8351004612141888ec708be10b43928a83878e2a0a6e4cec7071e0c44213841b09ce0f041bb44d5871e1354569802306223b1c5fa8db19b620c3c26383de89ab0e3c26a822b871e14dc1a883551d8e12f41154dc59f762d02392c27306ee12f41a8450f8e8e1c942874c379b6e30dc0dd8d949b872d745cd8a1716990ca619482729b630e3c7af432386463202164c3670c0a0bf416484068a27144c7c187689b5709440694da983ca388a470c1eb11c1368601382d3072e28f4036814d091d36766d2847d1b39360e29687309af72ad42b74a91881e2a42528c5d914a23b5251cc37b14712ce62978b389a7714bc693c21d161d1b8620786e09a33104405b4d13899202f40aa49c788c6198a40dc2a7138d1dc622587709033206c40c800a935700343da800a8e6b12e409d4511804a01b21f3c45f08790d161bc8344869f14cc288415f85e21cd201cc0390076068c0af4269893226ac088411986d239ac7748269023229fc18f838d04e509a61f3834f04d134361ca82729a170ff420e83e8868b0d6c1a243218642106c1894d0986d20afa683c39304e52a961908aa49a0b118c0d84cfd93a2054c2668ed499e333c46fa84831bd933c623f84811be133be75f8a0b13e20b4411a4ce998760062379c3791855196632c86f2997f3c540fe4cb3899a014a2c3c5870a3d14ae232852a995b0abc7e743e387c61242581c3c70a2a00724f0cadd064a3df44ec831089530a844f042e389820b8a224c449095120261dd880891df0ef447747cb96061f2a2d1c4b30b452ac61908ab0857714b415d4cab8a663c72581c0a91605165e1f985968b9b0eac2e64ca385e2386a13bc2a304ed11461f98450847f08fc55b4a21855e2882301c2af0c05198623386608dfb023c37e4c9f897e3cea640c39d062131f61448630989711941754b178bde16342d8828f162d310e2ef84c70bb930fe04780c8987706bc0f58f2e969717842ee8b4b099230ce2308272985700040e3806c833306640ca82551d7d300e25f834b091a024c79d4bab85660ab40634267841a) (ReplayFast.packedGroup 6 0x54413981e9070612420f4c04709fe001c030815104e6000c27d8ae1041e350c46e8d3682a313fc0038a2c81cf05b455a8aea808f07a4107800309f622b4073835506b2011c42a824b09ce05441b244e781ce000c27d8359008e13042b9436589fe001c247806104e5054676a800309f60d541b283c507820544461424b938e0d941e2879302a301245e4404789f6000c073835906aa083c45681e9008e15ac0a883c3138d011e0038003041e2b1c2b384ff09820ad424781e700c21e4c27380471791054610788b1000e000c27d80e706b22b1c2b384ff117a188c44685e1019e02c444440e7841e22b40f484ff000e000c0a8856701ce124456f878b098222c445e824b0c4622342f080cf0162170c313424b81ce1244260896681cf083c0a881e90b9e118c07384c704e61984231827309f615bc12583c3078e20d433e4661898e001c0018567115a389c2b089d7056a22dc2e881e7107622e449d879281cf07a42e78463041e22cc4568007000605442b384b9117a259c1518e270c46223431c877b0d3a039c06f4639841e22cc03484ff000e05b431c8e910c1e16ec10e85bf1176339445c866107dd039e054816d156a0a8c107873501ce1e0a2e7c00702a213fc1f885cf019e1c0431189668e031c0410788ad1162001c27f83f111663b540158301114e07a40a885cf019e095c001856702da174c45c8925156a289c2ae812d0f2622dc49dc821008e14244a449258e0207a410788ad1162001c27f83f111663b540158301114e11b427d856f0c7a2662380c1e9000e054427f83f10b9e033c12b816d128208cc158896682a3083c45681e900d213fc412870105d6249467e89d102a222c4157888d0652086c3fa8626924b083c41288b303d21c0452f88bd115a13fc05e80bb1daa22c42f0888d0056170c49d89251d4a387a49dcc1906f6343a492c8dd0902385a380c4ff000e1c0405e83f083d313ec0f4878711531f842b94825898612423f0c00702da13ec5d5896c8f0f001c52f80c90e17176406346bd8ae6188e0b684fb156a389c2ae856a83d307a41078007000613ec35e83cf0e021eb42b386231166124456f84c1116222f4056844f0ae61d942d1c5a31119188e10788ad000e000c38085670f0e215402584ff08e60fc43f0870b111a02ac31187e991ba301a385c00709fe0fc427d870a8fc322b442a804b09f6302c055870b11191e1e23980070006083c380856702da2ad43b2888d01561e1c311c069000e05b462c87cb17fe0dec3118c568f0f24b43c1c6b70fbd1dbe6488c510906326a3b2c16d04fe2a8a380c4ff000e1f844e883f08d7b07a427d85cf14be24940a845cf85d6124c034820f000e000c459856706d60f6c28b8483090232e450b8c408a2f145c23f8c490252330228bcc45025232f21edc20f092622cc1b582eb00d20f6c62f8a1718350f6e1ed8c17142e316a1edc47d18b2285c60a436b86761e0c679433b95b21e1a175c493041e1fa20f4c20f09fe001c0b6800309f60d64175848f134a13042618ed501920cec2f081e9069709f445841e986760d2c00184fb05d626940038359091e130c064806909b607a219dc00309f60bac4d2800706b2123c26180c9098205b413f8aa30ae507a600184fb134a3b541ac848f09821384271835509fe05b44b381b5156a389c2b581e90aba0cec2f085c11932292c663434b800613ec1758359091e13042b5800309f60d541ed801706b20bac24784e3069607c4044836906d6269400384c30192130427f816d0b9e145c2ed82370b82368c00380c902da08dc0348c7309b7128410d866912a90f6e1a5800309f60bac1ac848f098205b454b85728697000c27d82eb06b2123c260835500360d2c3b289668697006c00184fb05d626940038359091e130c0648ed5098211cc1a585230a4201d41ed8ee917923b5427f816d0f0a2ad42ae8bdd1026178413c837e8697006c00184fb05d60d64247834b032e37121edc06902da2eb45c58b5d158a2eba1a5c4fb00062fd41ac42eb89f6000c1ac8355090a0d2c1398b4505d6139c1e2801716810dfe4b288928697258418884fb00060d641078007114e1eb4456834b041a3854438830111620f6c04f88ae8697083c27f800707fa0fb445784610b621af404c87de80d3083c27f8007000613ec49d84db06fe06d41a580690e020d542b785730786130452f8273091e01846fd8ba48e0301a41a584db1276083c27f8007000612fc64f848f0ede01846fd8053174901a649d83970696001c27f84db06fe06d4380848f07da24ec27d849f041e000c1aa806918960f1445388ad116209cc18083fd1c291c060018b26869724ec26d870106960dfc25e848f07b606d400384fb0ade15cc1e189c712e6190416682cf040e1adc49947019276136c25e848f07b6001c1bf816d057e13fc0198c368cc7066c2ebc8af013e21c22c5c51d02da005c0ca8831174d0dfe26d893b000613ec2c584bd0bae0d541bf846109ce2f621bfc20f09b6162c001893b09f6175c1aa837f114e22e43808663078624ac45b85071a991c0626d858b097a123c107885502da107420f89d7046e22f444685bf1aa5175e10784db0b1612f424783db09fe001c019840d10aa24ec0b683790ad20e0c45e827312e6106c2308d951bba378c2eb88b88b17136c49d84ff000e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a5429781bb11822cbc18c43b3823e323a18cc4a307b9092e003811500a6083c12580ad800e000c05687ac849705b408f8047022a001c0298153049609cc18c838704fe1d9427d8003091e0d5c107885507660da416087ff17910ece00180070f5a16ec27f816d071e176c45c855f0c7e22dc11881d504a60ebc4538619115e16d41a143af8766141c09a438f88ce17c44f6438789fe01542ef807504be17d42f88ec30fd608341c0c6b914f50c662478319000e0454029811f00d2083c0b6823706c222cc44688b10f9609f43f7821d0902331a1b0c4a10cd21f2218ccec702a5047e08a8047000e0e1c0a98047098a047c1c0838e823f045402384c5075e0f64174840d02a60de40b6811f077a092c2908431159e20c45c98bb7140e1d54518411f875e011c2628115000e0d84063815705a20b3c17483190f0e13ec13989531bf61174230856d091e047a1d7c047098a04540038361018e055c16882cf059a0ba418c817f002e0efc13982070d6e0d9622e893286c3011c174840d02a604541bc836109d20efc1de83810496005c218836504aa3b04168814e86cb005c109816d0a423ebc4188b93176e281c5184361808e13141748319022a1e1c10784ff09f609cc6fd8423084a1174230856d06c20b7c12982550b6a2bb400a895686c3011c262848f04e6118422e82e913b2084c206811506f2083c27f816d04660b34168811f15da060410385b51c2a251c19dc68902e9047e0a984fb00060d5c08a816d002e06442918ec908f6153408f89bd12650c660a98115008e001c0b68e2707062eac1c9815704e6032406384250465054e08a8047000e054c18c84e31f5a0cec1b080c88677011c4d7811506320eec1df80170676083c0b68b9916da23745c743619c4e001c0b68bab018e04c411985d510110cee023815306320eec1df89af022a01a4107876512d60cea18cc153008e389c08a806906320bac1b082e9098a27641b2827308c22e146e1436186320bac02381530ad20454034820f09fe001c1b084cd01921d9426d85e10dae1eba1b0c31905d6011c0a98569022a01a4003816d07420d840298313128208dc12f84db033317046394153822a011c003815306320bac0cc8365070f32cc0644365898a0e3c1d04319808e13fc00381510ce62b8c1d041998332054c023811500d2083c18c821b000e05b400187ad111a08dc1b084c5099a02b645880ad0acd0d8627f83a10866176c12f83128633011c4d7820f10aa22cc3b781bb180e2ffc2418c0a8333054c02389af022a083c27f800700060b8452f87870e9e29fc1f782eb0332159c42a88b307b60dac28b81bb0fd1066627f8047135e001c0a982e10e9e29fc1f782eb0abe2ac4034820f043606642ec888c833313fc00383ef022a1e1c02384cb14be01a40b6831309b608ac12f87e304fe06643ae8253058f16d44144153808e26bc08a806909fe001c27184e9077e0eec0a982c70f0e257c18c85ff0676279433984db05d50cee00b820f0ecd0c6608a8047077e0eec00b83bd135e01a4107816d1012147451988310ece2e4c5a88a1717390b1e02383bd03d313ec2b64153808e0ef427d8a5f0ad9045602384fb022a133452f8fad02a6173c1de856c82a7045452f84ff008e13340a980bd144217840f4838304e611a423689771d86340a08ac1e9022a0b1c6654115822a07a4023806909fe05b42b483830ac60e4c139846308da11bc28e85db12821d943e588a10b82227c44785071a290b1e08a81e9008e0c64107816d10aa1ffc0dd83bf06ca0e4c2ad88b304e6339c2318469058d0c660f48047041e0e4c1c1836504e6156c459846308d2305c163c8b107a222ba08ac1e9008e083c27f8007000626bc08a8567116621540ae84af053e0cec60a8c1b027a29e423e84750d2a34040a88673058e173c1748c1307460efc1de88a70daa1e4c45b831912910cee19d8115041e215402387ff03760efc17581510b9d0cee1078047135e22cc08a81e9181e0dac3ff8151077e173a163c399070e173a08ac16d008e158c2b48ab5135e083c00380030ace22cc45e88b702ba0a8c1638497075e0cec2738793022a1cfc37c8360858f083c02389af116606d40f48379000e22ac1dc85cf098a054417583db06d6033c16382131a22305429786a089cf15a445e816d1c4e2ad41df8a270b3e173c453888d098a1dc4458433b8a7214ec31888ba83d3011c107816d03d20cec4d785cf077e139c49687df0a7e1ffc55a86b68a7f083c19d8047135e07a42e783bf077a22dc1dc88ab09ce24b43ef87930a7e246441e44e7808e07a419d85cf077a13ec52f8fad0ad90cee0f4804709fe001c19d8061070609ca19dc1e9041e13fc247824b116609cc223846308d211b423788b1115e3b0c45c83d1067624b43ef8ed110e216d42cd8e02867707a41078a5f02a6288445e80a90b4507a60f480470726083c0348047097e22cc0a884cb098a13fc175833b11ba12046208b2f154e1a7c70b433b808e054417580070006083c03484cd0ace12fc45984c50a2e033c1098aa7188a11fc68041e9808e083c0f484e7135e0cec45945cf84e60e84231846d0625139e02381e904960d9410788b31a0e07a4107846308d211b445888af1d860f446de4365897e0d92125c00309f6138c2478ae083d3011c27f800700c2) (q (ReplayFast.packedGroup 6 0xc425d88551d2207243bb877b0cb61a7413b80a90462095c12987ad10e208142a5402b80a6083c2e9802b1179047e07c8053041e13fc2f185db023e15a42af885503aa22da08fc05309fe178c2ed863f01f2011c107816d0006055408f823100da09542b0882103be22da0aac20f115a014c27f85e30bb618f4458844d01f216ec0238043000e000c054822703ee229c0aa813501922c74236827282ab07340b684fb10aa15bc0e888210a32064a09ac047041e158402c88b703c21e4a07cc0530b76083c003800302aa22f42ec85d3116222e407c86030c021eb411381d30ad2158445688b7075204d428285091b5220820e9c25102c218040548649089a014c31f863d0b76011c021820f10aa21bc13981d3115a2604258827104ea07dc453896108ca123c6d088af11660bac1e8836b082e06e477a871483ef12c418080fd0e2210620e9c1610c0202a432480530b76011c10783970abe016c4d788b70f2622cc1db83af0892229c23288ae81f3083c0298155117a174c45c85d911621134023863f0c7a001c0e98781019203e4437827308d211b44bd40f980a616ec023820f000615a42b088ad00ce22dc46b83a91042093c28480f883a7001c001820f0ace014c0aa88bd0ba622e432485d9116216ec023804300d208f412b825304aa1eb405688711042074c14f88550ad2158445688b7075223620e9c4b502ba04fc34a82010d99055602985bb008e010c034820f09fe001c0b680030c6619140188855039200ac45c85db09a6159c0ae84bb05463a443bb877b1d5a196c34e8277015208c411e825704a61b343d688710406152a015c047041e00c442a81c90426014c2dd8043000e000c03a85d50f0222c405484b3005605342b382a3162500ae319804709fe001c00184fb00560fc41f6849108ce0e141aa84d5078615aa015c047062a083c45880310c6605b400184fb091e22cc169802b19ca05dc3518e4902aa09cc1c587b7127e22b41e38301114d05560298069041e119c2f888af07a2100c0fb40318c66011c107800709f606d443785730ada0e5c1cf89af04e622cc018846104be20dc391846f08ce22c400d88af07a22df2018c20f008e0e5c4d788b3073e09cc02984ff0bb60ba4018841d19fd014e023820f09fe001c27d83190932014c2b98397135e22cc0aa888d09a619cc6d94155841e0c6424c88bd09f6014c2b98047072e26bc45984ad10aa016c3c981d302c627a44378273088e0a842b6864500d205b40aa821d042a05c474888210eee1df441b81f30cb63bd445c85eb0bd21414101819304b621c20aac20f0632126445e84fb00a615cc0238397135e22cc256885500b61e4c0e9886f13d2010c00384a905d616fc39188b880a70c640238069041e13fc003816d0566014c054823702aa223426484c3043622c418a83f104f9014e1078319008e018c45680590f260eac02180070006014c3e38979122a1eb403a8821117207742224053841e0c640238063115a016424c88bd0086001c001888d0766137c1ed82730c9e229c02988b104b23ee407e4053841e0c6424c805311790f6e1078319093222f414e804700c622b402c87930756058c25b84fb0ad619140218003078e0f0c45383551156209445984970f7a1dc422c88b1017a1eea1d9c20f0632126445e804709fe001c0b680030992130c0a688b1062a0fc456985c30f5e09f218cc069041e13fc003816d0006159c18c88bd076615a44eb82b509c2131c2608a691162054c4a083f115a6223413e80b1043a1eba1d9c20f063222f400380030ace011c42a806d00ca1f941cb839f0abe0b844d78a4d0c8222dc22388b3111a0b3c0ea84af037a02ac3d284630f7506f6107888d10aa0a7c023804300d2001c001813f0d321a6c34086bb037a08540b8882111ae034c3d64319800e000c107804702da18cc18c83b3111a08dc1ed806d0fca0e7c13983dd1162032423785bc87bb011c1cf8273041e0e5c4d788b3083e36ca1edc0070006083c2b38047008605b418c83b3111a08dc05482770d321a041568941046602fc03a87ad1172116c6d543b3800e000c1078567054612ec3198047008601a427d821f0b8616fc13b88b111721a7423080750ef604544fb87b700ba09cc25e8ad30c710c660038003041e159c15184bb008e010c034816d1d221dec34e8277015208dc446821b1a59092e234892e82a7001c0b68f51046d047e0b6823709fe180415785db00ea08c208ac00300da1f94262827280a7083c212841f08ba11842478e23117222cc2df8d031c1212047024047822a083c00180070f5a047c02989d10ace092c44680ab008e0ba4262815309fe05b41c1827308c20c6442a8e270ad22e142ee827916b10c661078053008e13140a9838304e6118417489d90006045400387ad023e27442b3824b111a02ac453806902da0c64416821d18f50c6645c84ff0b7617742af88b703aa0eba125c115041e000c00387ad008e014c17488a708b2047c4e88567098a054c0b685d90eca08dc2ea88bd10aa16ec45c82a1097609441c18e9104e61ddc22e865b115e17a407685950ee60594438405382a6011c1c9811f02a604540238069041e13fc003816d0006014c3d5824b079e156c1f68473193e186417c87ad1162159c45580ad114e113c25a83ad076632c462a8c7b180a) (ReplayFast.packedGroup 6 0x86c44788a1075e227a037c031098a01bc1398461011a1a1409ac523030a207c4dd8b75178a0f4c5ce411b809e081a08ac11d04e1027e4188b7e811b13140378031011a0b3413984630362081c139845d08c625ba046c4c500de09cc231801b00621fac0c6845d04e2023414182871265023601884c500de09cc231801b0fd60634138872508ba111c021802b01ca001c0018107051a1eec04681151065023600380030ff6027c2dc403180d206d4262802b000e000c16b87e700620234037827308c603f639281b104dd0236262802b000e21bc1cb827308c61074392848d1dd500c607c80310bf901be26284e90712110a018c03100de01d42918069036a1314206837909fe17742af886f072e20c4139841d177e2f1411c8bc080df2dd43f3888d02da09e44698b5880631f9c03a8069036a13146e7825b0a3a00c4139845d0bad01a6046806900de04d408d80fd0fce215208dc857098a001c0b680031032046c2308273077a2194290850b172503f60bf82d105b203f209ac16d046e09fc2ea8f01023705b429189f9172501be0468857008600ac072816d00de1c9400d87b30ff2116408a8853026a0a9412a8230822b0a6c055813708a501be262846304e60efc037406980d21314206837902e606042fb840d06f201a40b98a31011a215c07c87b3022a016c3fc80ab16ad045622c81610482010c015800300ca1e340a383b503ba01dc3378eff0d02034c10d822114b60b2c13a80fd84d62152046c069081a0de402e808d146205cc0c0801916ea086c5ab408d81fa11cc034840d06f200ac0b68ef1011a39fc5c7848b1cde2e42058c16d1b9e07945b38075032101a603480b101fa0e5c2398ef1098a0de40b6848d022a39fc6d34115883613ba07ec0630056001c07e8eea816301a4058839d02da2e3207cc4c508c61c3a058c0f90162215207cc069098a05b439287e5022a2764690816d09f6127c20d848d10c236746cd4069873a01a40468855016206c45ee40b18086131401580e508c609cc08a83bd07720efc0a3810501e221943c6826b10c21f6424d82750235023602e801700df03dc00c4069871601a426284fb04e6023407c849f083602c4246806f01fb018c4b440f9898a09cc22e808d08c22764034816d01f2065409f88531952088c5de40f989fe03f2046c4c504e6118c23089d900d213fc21985dd0ad2214c07c8ca880d305b411b8dff0baa02342198069023f0a9413582d70f0102361de838910121474519811e80d304d40b6827f046e175404085d9098a09cc223845d083a023409e806916ce04fe2b1811e827b05b411b85bb0056000c42b88670f6601943c68251028e0ed43c086e504aa27e2046c04300560394003800300ba016c046885710d61fe442e8eeb020e00dc55d848d10b21a5c1a083ad093a1bd41ae413582da09fc11b85d5010216ec2ec80430056039400387250036005c775872104aa064c1df84f310ce1ecc43587f90a0a11541288abb0eb217aa040c4c502da118c6ff825704e602041de8acd0031047e4188bb681f303e402e805b0f6602ac3fc40f9802e03e207ec9c516ce21442da898481f32e8c10d8b5e81631314015800702da13ec24f84ef0712106c219848d08c608dc77580630e4a01be13c885280d313fc2ed85dd084a1c82029c4fb0ad620e428e404f851e26f2023c4fb13d100c600183bd1be900ae023820f09fe001c0018053005600c431e863f016221bc1398069116e157c0368601084a013c0264069841e014c27f802b006218f402380b110de09cc02a88af088e223442a82990b76010c0348007000613ec2ba81d50ade0e5c4d788b307de0bac10d8171104201bc3c9805b0ace12bc09f81bd0d3201d412d865b117203b4438406f841e00ac4468069008e02c427d85750ade0e5c27f8053006218f4437827300aa001c4d783ef05d6086c459864b115e18fc2dd800300de058c1db8a550892109445840b180a600c431f863d041e00ac4468047008601a427f8007000613ec2b48561038222dc32580f9009a01d413882750162013c09a805904e61e4c0b180fd023e208412086d3042e04f428588a707820d5441283f105d504f610780470062158445b80b100b21e4c0218948823f05b40c98505129103f61078047016201643c98031026a15a44568561116e0ea402182c48163083c0188569115a03e445884b100a618f427f802b0c7e013444680470086001c0018567053602c409f869b0dfe03f4453846b163a09ca07cc20f006215a44568561116e0ea432580530c7a00ac44685bb008e010c00380030ba222e412280f90ace019c0ae84b90536298c45381d908ae1d343ab86fb0d2a197c1be813d068211dc24888b281f3083c02980310ba222e42b488ad0ac222dc1d4863f008e010c00380030c0204d402c8d1301521e4c22287ac8063083c015888d00a616ec02384ff000e000c27d88bd0bc217743228031053a01d442a81c1039209c413a80f900b2344c03187930f5a22b42b58e93106e20844c182430efa077477a40f9841e22f40188855005613fc02985dd0bc21184446829d0b76011c0218069000e000c27d856713ee1edc25d805d04e63a4445684290ef6269434e82eb0436276a015c0530b76011c0218069041e001c0b6800301f20af401588b9023e176426988bd0ace))) (q (q (ReplayFast.packedGroup 6 0x9cc0978161046e017407b80f8827f05b40b0823706c2119c2fd8ec3027d03e603781f102da056452081cb01f1058627f869280bb0b3409780b1077e01bc139816d0116018c0f88193032203040188313005613fc11b805d170a147423882b9028e0e84580857f1c0e18c4728840880bb05b411b812f01620efc03782730116018c0f88193018200c441b84670bf63b0c0f4805d0eda0d8409fc34318e623ac44a85c311ed04be05883bf00de09cc0b6808b00c607c40c980c100620c4c0158007000627ec088823f05f20234158838706c2157c28e84670bf60d0c4a388eb112a1fd4639408d89fe05b4118804d011a1902058c08b0182018c018802b000e05b400180171b9e02c4760868505a20b6413f826b00de04bc046886f0706056452c8110825f022c03180171d820b4416c826b02da09fc097408b80c600c427f807504aa1f9c2ef808b025f005c08bc1851119045600b818510d9022e03180e9006201d412a82cf0fce01bc27f85df0c82170416f8115031e022c02d80fc822b00c403a87e700de018c12a82cf09fe177c32085c1018205b40ca80f702b203f61b08c7281ef01bc015800700061c9408a40e980ea03f2060c063018203a407b80fd877a0efc42640f7818213fc018806301d209542ef825b000e0fc4015848b07da054418983a104e60ff407b8185025d03de3f382d70056001c00180fc81d30304003803109fe0fc4015848b02a2018c189816d0d0a1fac00b851d077e0e84392855f0bb608dc1b081988183018c018800309f601d441b80c107720efc17c80171d8224a416c8557007a18c40408bb2815b02b45ab40638062001c27f80f707da018c08f806f01d2006c1c5827307fa05aa07bc063023e01bc0b6823701d2006c018831306f200ac27f800701ee3bac0a3823100ea148c1c585db04e6157c238883107e62edc5b189c1178103de0748063023e01bc07b4115822203de1cb848c80c703a400d803100c6016c1b08b56818313fc00381510181023627f85e10bea0b82031c0e9003600c400180630a4614840c383bd005613fc0a4855f027d018e0748043003600c401584ff0006220c0318065028e052404685df0bc2157c43782730be2083435c886d103a21cc428854f110902364c1801b030a126440f8853111e22943dc81d1049a0ed432282a100ee3bfc165827504d62232031c0e9003600c427f856900c6158c2f08361030a02345b140e9803600c427f80e90ad21d942b185e10a420614046811481d3006c018816d01ee0ef408b80e90a4605841b08b5b16d22d6459c8b4682c313fc2668479027f09cc2f085fb030a083409740e9822e03dc1de801b0062045409f817f06c20614266881f137603a4139413f80362d5a08bc0f7077a006c0b6803109fe08dc08f806f04e6157c07485da81ef006c07b803109f6148408b807502c204fc27483b90c120be40b9817f0ba615b20bfc4ff0bc211e41b0417380362d720b0c07509fe1384265806f0c12055608f85e0827f006c07b8521022a045c01884ff000e13ec13984670ada0fb423c85ff070e061404640f780620c4c015800702da000c27d83bf1556022c4ae82d105b209fc135806f04e60e840ac856d02221904245838680df00ac0038003097e13340884031898a00c403780f704e611842318523003604fc4ae8831022904fe018806f098a03dc13984630036118429181170ac6045409ec9f9026f2dcc0b68b7103762d2208ac16d16a22e4c08a8ba6822f006c291816d0b1620c45a88b93022b2e7450b8b6281ef01bc1df86a900322dda037c0f700dd020627d85570a822102037c06f00621314015800702da000c0408273077a0ee41df8017152e373c519851d007a01d40bf82d105b20564135826e8103117401884c5010204541548159059a081c3314115898a118404086850fd614742af803109d2005c4f9818d0a0a2e1422e806f0d5213fc00380f9022a0b3410385b50c5e0d94509899f07de29ec08b85971ab904560158007000609c418d8287021200fc49a841b047d03e601580070006041c15c81148103020423084e900621aa4262802b000e000c16782df05ae1f9c0ac86410222041c09280f90116373c28e857f0fae2ab401e40f985ae117423084ff04b616d43178003000e00ac3f38107024a389c16f84e909f6005c0c7899f006e15644a7408188ba1184274806f030200c435484c5081a0de401584ff000e05b400184fb083a10842ee83290abe14740ca87eb002e0b5c3f3825b13e6041c2da8035006e18bc4a38a7b0aae2614490833b0a8214f44028a6d11a901be0c080310d52131420683790056140427f800702da000c10989eb046e09fc2ea811f04aa044408385bb0322064c282851d077a09cc21984f3088e118c20e8935002e39a44ad85b11d72251c19d898510e626ac4438875075a094437240318056001c0b68003006208dc13f85d5023e0204037825503221e0439281b101f101be0b68031046e175413f8081098a0e2c13980698036262a018c4c500d217dc03784ff006220dc2af85dc81f30b34137403180d200c426280f904e61184231851d0fd503e6034803109d20efc57b4069898a01a4230870e811b223c40f850b113d01a607c806f0b7600c403481b509fe05b42ee86850a46157c4188b93174e2e745b181b7124e) (ReplayFast.packedGroup 6 0x13a4018802b09fe001c00185df045a016c3a7816100362bb461f808705b207b4135816b126a00dc087416b8056000c27d835701e600fa0b0c4ff000e0184234824b1d860b1a02dc4e1006200ac27f80070006016c37e839700c21234374811081b313ec4888041006213ec06c80d702c10366018805d008203f406c851d09f61fac0b0caab0ad9036627482df01b22bb207ec05d0a3a0104018800702da13ec0ca80d7002e1fac4838255018e032c21284990ad9010602e803106f200ac27f8041024e050c0a0814504e60ef41df80e9017a02ec02685df0b8203f4130803100ba00ac020814504e60ef428e8379024e05041df80e9017a13fc05d85df028601342e080fd02da064c27d81e50ad903f628e88311b0103a628e816d002e373c4188b93178a2e745a88a070a5e0142020c05d0056001c00180410fce01bc083811104e613ac1de83bf01d20582020c05d0056001c001804100de041c088827309d60ef41df851d01fa058600c88310a3a0be45d840fd80ba00c40b6868503261fac16c89390249010602e8031000e05b407e84c504e60ef41dc83bf0a3a0104063887f0326054616882d904d502fe45f82d104d5010628e80bf054a005c1358dcf008220c45a140fd806213fc0038003019e0a94355826b0bb60a1c142828905c2157c40a83b9077e00ec07cc08117c50176018802b09fe001c17483bb00ba0b8413985db028a1d0c037405d8062001c327846500ba094c08d40ed850609aa02ec2e9006200ac2368c3f08ca0174078893281c313fc0b685691c4e176c11940b18b2e23d42cc88f280bb1194058403180ba05b411b84ff00620ba408f806f04be176c1588781077609cc2328253016311b4331405d80620ba427f805d0bc2177c265825e80bb017401882e90056001c00180b101c21384236896108d61704320849905560d841348ec718d2103c63640e1816200c41dd82e909f60b8413985c1097e13340378075112203b2058c05d00620ba4058825f099a212463940b180ba00c407080b112c231cc031832b030902c601883bb05d209cc26680fd00620eec05840e180ba00c41dd800301c2058413984bf099a054403780f9113625a43fe87e7001e214c032879102d601141e88c4682c300c44b0832b18e63adc02e40e180ba00c41dd82e901c203e4139846518e619a4446812f805604140788779126d03e601882e9099a03f2070c031077611b407082730fce01ba031c16d109e09f202ec03107760ba427f816d112e017448184cb0ad20b8412f885f08da177c02687c90abe126416782d10942018c41581910672064a031c16d030205c43d8851f1905017601882e909fe13ec31985e100ba018c2e0807504be2244266806f01db25a42b6406380620ba4031882b00ba13fc31985e1112e0eec0b6800301da0304236827300de13343f38969101a287442f879f00ca05c40228c3481db23e401580070006043c3ea82891202183c6c3406380ba13fc01882e90c66178403180ed0b8203042368013164503b603a8b14818322c447c84ad112e0a7401580e501e20d8440685ed0275018e1dd802b000e05b4001810f0faa04243f382d9099a06440c9833904e5017601882e9077612fc139846d08ca1f24475805d01321fb202ec02b01f622c2018c06300620be45ed403181820174130803080c701740608261025e00c606f80f900ba030413088d700c600c427f8007088e11bc03084690b8208fc497880f118e1e7c48188ff11d621f447c83b502c619140768495095a266a097c12f00ba030413088d700620c4c015800309f6202c76980f101f62ae403283570e9e037a097c12f00de03e402e806300620ee4139846f0b82203c458412f80c613fc01880f90bc20174060826111ae0c4c00382f9025e05841f9845107da22ac24e817f02e61e5c3c883ad160905fe0b6827d114a1fd46f1821b195d05ce228888d114e0a7425986450b561b8c1d88163093a13fc2f081730b8207ba0b9c5450a0a0c720b0c05d0182098403181611f2623da0b0c0f900ba0304130816102d73e4c44a4161825e00c407c805d018209842e1880f01bd04be01888b081f30174031803109fe05b411b830d0bb50306031803100ba022c06e803100ba018c0458019077e02c6139806f0fce037a045c4ff02da11bc29185db046e1704407882b11fe231c2868d8080c7017401884cb00c6022c16682cf056e0aac10380b108de11a476184cb000e00ac001811109fe018424685690abe0e5c27f82c6816300c402e84cb00c6022c16782730e363a62045c4ff01160134046c2570f01022e237860d128609ca031c4cb00ba00c427f816d04c2018c170846f011608c4026408b82da0b4455e406380ba098427480de80bb00c40b68063011602c41df81f10326017406084cb05560232060c05d02da018c04580b103e2064401580070006030425f84cd02120a1c07c81b1024903de0b680f681f3017408f8031018213341b084bf12d2000c0158007021213fc2f080b100c605b427d8a41006e0d5c2b688370b8203de3d78c888183017408f84ff006217840b6808b00c602c40f88193077e030413980f9055203da07cc05d023e13fc01885e102da022c03180b103e2064c0c880c10e4a03de1b0813f033101760b6808b00c602c40f8819303220efc060803100de)) (q (ReplayFast.packedGroup 6 0xc401580070006010413980451f26017408884bd0982033c156820a80bb0b3c166863105a200c440d82ab04150116166862f09fe1b9a020c4ff08d21b9a00ec121008216a40228631003a11ac139806f127a2c0c018802b000e000c02e826b04d23eca02ec01d00ea048475380450c6200c4276405b80620cb200ec04100620074237827300b617bc070405b803a0114318854500ba016c6c241238056001c001812280b7151403a803100b5048e155826880df00c4015800309f6122202ec651003b0114318804100ba049400e85fb04e601bc01b8035069d04560188311030a0dfc5af406f806218c40b684fb002e200406c8521152e15ba00ec1210aa2001c02085a9008a0174092863100ea05b430487eb0dda0074788806f046e04540c289711129048602080310be217bc13980e1803a0cb206cc0310056000c05fc14900cd01be27d8037006a155a02ec55101b2010202dc18d09da09c2022c0410b521544015800700060a541448107021e130c139846f126501062a8802b000e000c31782950512041c08784c304e611bc2338932806300ac003816d09f600c4020807500b6011402e80e100de04841398461017e1bf461f80cb0c5e18ac55a89790ba618b400e856c8243048402d804500ba0104037855109f60ef41dc855701b218aa090c05b008a0174020806f0aa20a4c31780d98b5224ca05fc0410062001c0b684610be23c42037c05d01c2016c022804100ea01bc05f881504e6119c1458932817f0174070805b008a010403a80310056001c0b684fb035e252c05f827308c21bf461f80cb026225e42e985f50e8215b205fc05d00060ee4498406f817e205403740bf80ba038402d8045008201d4018802b000e09cc2308467187e032c03cc97900e717c4106893280df016c022804100ea00c41bc802b000e05b41de83b9077e3b4c00b808110962fec5f88bed11de14bc06c8ec1187e031c16885d5029d0176037805d098a0104230827307720ef401584fb023a0a4414a85570102016c02283bf002e2e02037c05b008a0174262804108c209cc1df801707720ef43548075006200ac27f800700060494103803d14661484304860b0baa10c40638405028616dc0d4863080bb016c022804100ea00c40158007000613ec61f80cb028a03c4079897900ba2b8413985f50be201bc3f586b9041221c2037c05b008200ac0188045187e0514079800309f60174570827300ea001c06589790be203c437e82d9023a0a34160801712ad0176020807500b60114018802b187e001c06589790ba6051437e831307420ef449f405b80820ba402d825e808b010423780310056001c00184fb00de131405e8273077a0ee41df80450076041c02e88150aae0a2405f405d800600c403780bd0056001c0228107008211bc63e8003098a09cc1dc83bf00760ef43548160808b0104237806f098a09cc1dc83bd005613ec022811d05220a54040855717c50116020846f00de131413983bf077201d40018045024a00f467480e2808b049427d804108de01bc2628273077a0ee42ab805d0a7200c405e8121077e0e8c03a816d034e038c00c81930a0a1e4c0b180450ad201cc0f089e280e723c448788cb1022236c32284bb05ed01160398079102201144324121808211bc03784c504e60ef401880bd005613ec14380fb04d625a4155856c80df0104237812104e6016e037805b050e0382090c13d0056000c1de83b9077e00640b5812112b630ec76980f8824305ac09e83bf00320ee417c83bd09c60e8c018804108de02a401580e509fe001c27d8539102a155c02e82951e6a15441f6862f11c224e45888297028614144a080cf0562004403c88fd121e232c40888650f42112c32284b3008a13440904079932e15f439f8eff0df201e43cb879d02461e620b5c13d077e00641dc83bd000613ec01d816b102a155c14987f682d700c409e800307720efc01d801905f20ef4020802b000e05b427d81610c620b3416c82890856041c087814105c62ad42b64161835e02045fb413d8ca20102070c0310056001c0018145097e042206cc1270282187c5e5405d87720ef402084fb102a16a478d405b806200ac003814500de033c152826a8083036402d80e103ea010427084e900ba00c40158007027a006c53e816104aa096c0c780c701963b240a0845d13e61d3c23d80f3126505860208031027a017400d805b01c207d4015800702c2050c0a0855f04e2290408e816b01961174027893282e3165c058887882d713fc4f585db12290586018805d027a006c0c0804114fa0de401584ff000e30fc063840d0d521174212841f0426053c35582cd040e16d44a388710676261209ec0e100b6010402e8031005625744c586fc81fb095434240e18082038402e8463002e262a070c05b00820174018802b09fe001c18980d9002e1bf461f80cb08e21d3c0a180e107e6157c2ed891515b603a629184ff0bb60c4c0b6813d17262e9c5db8bc3131e2f0206cc04100ba25f4018405b8082017407e805b00320364234807081b3036402d805d00620de401586fd187e049c07440d980ba03f402d801910621474020803108c610942c58bc5173a1d541e9405b808200c400380d900b6118c2128ae480b7036402084e10062001c02d8a4d0932033a02dc05d062603642b480fd0082) (ReplayFast.packedGroup 6 0x16cc13980e100aa021a01ac291006a0faa070c03109fe001c24c804f01873b541f885c119d60302056c0311daa13fc2d987cf12b203a202ec0310056001c00184fb00ba04240888969050e09ac1558572810f0834331405d803a017427984ff0b620bec10681711ab9017601584ff187e017404383610bbe066427f85df0056001c00183030982041c02682cd0249021e01584ff000e05b400180c280bb007402e802b187e13fc003816d0006021c08f823704fe041c2ed811d056214ac1388255003602b2058c20d00623b5440e876b1309021e0158c3f09fe001c00183610bbe021c08383030331021e27f8361003a01740158c3f00623b5407d811d010e1304295804d059e081c2d98e1300620b74779408789fe177c1b0802b187e00c476a81210b8209cc65b8465115a229c18088b080bb00ac61f84ff000e16c41f6805d01620d842ef8087033200ac07d820d000e000c1348e6b05ba29ea058c4ff0b62083400383ed006200ac0b6800309f6047c11b827f020e176c08e84c1056212341388355006e019c713878510e202c4616405d805630fc27f800702da000c02e80c3823e08dc08385db024a0ac416b823080bb00ac61f84ff06c2177c0438125059a0172043c4ff0bbe083401580070006041c49b83030b8101766398a2b0b81015e018802b010e3e8c288404f806213fc003845d151501160b68237000e00ac001811109f600c41ac84c90b82030c07b402d8056001c0018eec803b00b4022804f12460074015800700060174087829500ae1ab410384ff04b60974129804d1c460f645bb4057800e0114491802b0006017408782950c5e256c00e802d009e09cc320805709fe16d423284011e6a038423481b116ed038601884ff09f6056421285df1192288413885830ade014c096813480bb0384022802d009e017424640e1803a0114016804f04e6190427f800712c2107403080e108e218bc31583fb05ae39a43f58b7680bb0074022802d009e09cc32080570056140427f816d00ba0b6416b828f027a0504118804d00aa117c23185b500d218ac5aa81c4827b017416c8003006213ec1aa8045005a013c00e82730c82015c2dd8447124613fc0b68159039602a4212856f0bbe1534510862b1d921654282819b0bce22e202ec045005a013c001803109f60d5400e82730c82015c27f816d0c6218bc302854d0ade01740ac81cb1c4e109409581e50b0e177c2da8a210a5604d63f5813480bb00c4022802d009e13ec2b786310c5e0074139864100ae00ac27f814113020164138805d0b6a015429584690e4239a400b813590622ec202ec25b04ba00545bb4057924600ac003800300ba041c14a862f01c2015c24640e189fe001c4b0841d00c20ff42384057852a256c0188fbb0249013e26784c100b900b600e8031005613ec01680e100ae04f4264827308be118c02781411151013e01884c909fe17740158007087e0fbc07981351266013c59b413589fe177400d8134827b015c27f801d01c2177401680451246001c1f685c1027a04ec0b1806f01861eba0b1c13d01c200742e08057000e13fc1f680311daa17740168045124600ac139816302ca16d40b580f318e60304031888c81830304481416b809e18c4018802b000e000c27d810f091a0d542a68fb282cb18bc0b28295126d058e0b6804108da18bc315808b05b20b5c7348192827b0384016802b028a25fc139405781c200b4015800700ae04f40a28afd019504f6070801d005a015c2e084ff0bba31cc070801d005a015c2e084ff0bba0114491816d018609cc23280e910c634b2061c02b09fe001c03784c302920fc409d87f3018637bc50b8dcc827700c476a816d069503a60188ed506fe35aa070c02d008a0074018802b09fe05b409d82d704aa095c070862f07e6015c2ed8237028a05043f0827308ca0ff400d80e880af132402b413b89fe05b41198781018a176a070c4ff05ae094c2da862e805b0114491801d005613fc003816d0006041c14a862f005a09cc07080570b6a04ec1298233084a1e0209dc003000e00ac4918107052a18bc0708e2308c604ec09e88b90b7e22f209ec923111904ee00380c709fe1774491805d08e6185409e813b111904f60b68da28277378c10d8cc7193214bc32b40e18b2a00c401580e509fe001c0b680030bb6054c06785c100820d846528c8911721eec458888d0ace22b42a584b1042e1d6409d402d8006001c01580451246041c14a862f12b6017400e84ff09f6138425e84870bb604840a980cf005a16d40808f351f26101430d800f01b2389c6f4405d8056001c001810902220a541354045803a011402e80e104e6053c09e4121805613fc0b68c3f0bb608dc090414f8056001c00184c10556044209ec2d1059e0b3401584ff000e05b4001813d054a044425e8c3f12a104f631880310056001c0018121097a044440d820a824313fc621871900de0d842e080f681c30174166862f0c620b4416780310056001c00184e101c20ff40908fbb091a044440d82ab12cd0486022805d0056038422e8c3f059a0b44167801d006213fc0038003024a041c40d82a5055601b402a83610b8202243c28c0881c30b3431782cf003a13fc542405d856e00c416686310566082a022c2cd0c5e00740158045029601041394045859a18bc31882cf003a)))) (q (q (q (ReplayFast.packedGroup 6 0x1aac30487190a420154312895d030a224c3c8885300922d3c3ed837e80ab014c0088075007e1aac38c8015003600c401581490a2225a402a804786c2045201fc053002201d4018802b09fe011c01f851100d225a42b08055187e055201fc01100ea011c00a801b00a600c402d862512ba1e145a4401580a600442358273002a00fc28a806300d300c4015800309f60524033851112d2130448840638022014c00a803f0a2a00c40b684fb00c635ec135406380a600c4039403f88d609cc03a80311346182200ac01108d609cc0298075003a00c400a80630c12182c368863b00d200fc039c2ab054e259a01fc4ff000609ac07682d9050e0a142db891705ea00fa034c01100ea11ac13980630c12011c305806f00a60074018802b09fe13ec288807b00fe135c4b488bf0b6e13045248ecb0ab1018e008846b04e6014c018802b09f6145419a80630292144438b896880c7004428a846b04e601bc029803109f6018c13582ab0ad5018e00e800309f60b641438285122e15544c34053802201d401580070006014c088806300e609cc26780470c1201e400d851500d101e6008805300c601cc03a80070056000c0888273008e18240a4814b021e146c0c6801704e204740444073800e00ac001811100ea00c427d846b0fd6006c2fa8837093215aa031c0070056000c0298111002201d40318273028a052c0238781022d01a601888de80c7001c015800300a6043c008801d00ea3ae423384ff0b6e255a029c01100ea00ac02a805301e6130c139846700c601e44bf40638056014c0798011098609cc233803109f6018c2b980730931018e233846b00ea0acc3b680590f02005c499820d0be206143dc889501321f72029c01100aa01d4018802b09f630fc031878100d213040294069802201540158c3f00ea018c3c0836104e611ac233805d00d2190409f87eb16ad018e015803100c60724288406385a200ac0088055187e00c427d806309820ac415a827306c211ac2b7883715da006c3c28b4680d311ac2338ec3071d018e015801100aa30fc01884fb009e0ab4029c0530ad5015625e8c3280a7004441b807509fe17841b0889100360452027c03112cd011e02780310da200ac27f8046809f00ac0038b0a808f05140a581490f020ca2022c5950022083402280470f8a026c43c404780221654022805d003a0834023804f07f2100c008805d00ea014c02a860680bb00ac27f800707de121c61983ec80ab1ed400884ff00a609cc02a84bd0982178202ac5bb006221dc03a802b000e000c02a84c90bf204443fd888b12d202ac052405589fe18f42f04053806211ac23083111d863bcc6fe40478b2a004403a803100560d7c0238c3f028225e42e987e112cd013e43688a30b3a2252022c075000e119c0228273080e15ec3034047802201d4018816d09f608dc11885d30e390116015846704e6121c2034011803a00c401584ff02da017402282af0022047c11b82310b76095412985b3008e0524139844700a605c422e846514fe006c05887cf0d72221c439850d009d014e27f85b30062198c22e846514fe006c35c8ef31775011e0b6823709fe27ac23c85da8023011400e84ff008e089c00885b1023605c45c18011003a01140238227023605c4015805d028a09cc062847109fe16c41998d5c80230174022802b028a031402382270b7609cc2238031028202a400e8a8908ca014c106812b01ce3ae414585950802015400887eb0a0a01a42f387c90f861efc3e880630f4d01a6544803111ca1fc447f88cd1226018e25884a50e19015600180fd138a265459e8bb1173627e40dd881280a7011402382270b7600ac02e814504e6111c01880c51daa0504157801d09fe05b42d987cf00a62ad40f3855d025a005c41886b9009d014e018804500ba031476a801d09fe16cc3e7802b028a09cc2238141015213ec2b78053003602c44ae824d01a61ae4341887710a21e3c32e85cc80a700c4022805d018a3b5400e84ff0b661f3c02382270b7600ac0a28273088e0504157816d01fa13640f98183002e1414044811d009e261404b839a809f00c47798877110e21cc12883a70dc9011e015805d028200c427d8046808b0174018802b000e13ec02281450282032c1398425008f1264454404580ba00ac27f804501e6130c1398047009e0154499404f808e017402284c304e600ac07989b3003a126402784f31265013e27f85b300623b542e0893708ca1f3c63980e9015e22c2023c05d008a130c13989b3003a13fc10689bd07fa13cc53f8055093217044468c7300c622c2022c05d003a00ac27f80070006011c10685b1008a09cc1fe845d08ca29fc02a84990b8231cc0278779021d013e2e080c11d72018c12d8ef91142223c00d881f0a1a2f0a022c02b09fe052c2678c4301da0112023c05d003a13fc00385b3008e138426784c918860fc42e08045080e04ba023c05d008e0acc00e84ff0b6600c400382730eda01640298499009e030c0564053806213fc0b685dd0bbe117c2b08069002e014c1338684808f007427f85b300ba021c0238273015a177c02a81711c463572056c44709fe16cc01880070932013c76a83f10b8224dc08687cf015a2bec47f890112061fb443e88f90b321cca043c05d005613fc0788087099e310c022408780ba00ac078801d09fe) (ReplayFast.packedGroup 6 0x2dcc2988b73003a38ca022c0811701010601884fb0ad60074007816d0a422d5c5ba80411dc62e4a020c0310622003c00884e909c6243402089e50bfe1f3444f80af11f901060188311001e004427484e3121a142c4f285ff0f7e223c05788c6807f00440418043006213ec2b5800f09d2138c1d1882f0f1207844a480770cd63bfc37d873f0af214e401f83c1062220c446289e5105500fe40b8037800606b200ec011036a21bc0da80110062269c00e402d801e00442748e990c1a09843e9401d836a00c427d81370ade0056008816d078e0f2c41a801704c2060a007c011002a0f2c00783c7002e0f0c33e401980220f1427d866c802b003c00884e3006200ac003816d000613ec2b5856f036a275c15a8643002a00640a0888106aa2ad40e58131079a09ac0f28ed30aae0c5c4d68631010200740658431091a3ce200ec213167a2ee4332801d1c663bc200eca1506f635ca00cc0310022138c27d856b0ade003c015800702da0f041e28a1f002e2a5c29080190196084c2ff88310b1600745c98bc5173a14bc587401980220f1400783c1006200ac50f84fb0ade05b400b8a970a4215ac27189d70ba2027a00ac00f0056001c3858c3e801f004401884fb002a00b406a800f07820f0c1e280190ad615bc15a883a801f005401680d5006e000c008803f163a003c018802b000e05b400184fb0ad615bc55a82b504d604c40838ed3024900fe01884fb00220f34006856b0ade0ad44a14037802205b441a8585030500b60168011006b0f0c1e3867c805b00d400a801109c600c40158007000613ec2b5856f056a19042188037143e0f141aa848d005900de01884fb0ade00442748e2701c500d600a801109d2001c0ed401d906200c476a885b0ed630f200ac01109d200543cd8015017a02ec27f8af10056050401f4015817a00ac0a180bb028213fc00a85e1007e004401884fb0b1215aa00ac0310022138c01584ff02da13ec0268133110215bc55a81cb026207944a183c1065e3b4c2ab863102c100460158007002200d40228047002a033c06b8d0c802b011c01880351daa0054008802b09fe001c00184fb061a177c02a804f08f20124139864100c211a42368041003a0b341558123125e3b0c4a6810706aa2614092803706fe251c3c2821d0f8101262708acb0091013e02a804e803b00d427f804700220c342ef801d02da11a42368041125e05c463980e91b6a086c6fb4055806a13fc0238011061a177c00a801d000e389c07380df1f2603d42d984e108da05c44eb808b1d8617044b1813b01d227bc6fb4053843a086c65d40498056001c001814f09823b9a023c03109f6011c00a86bc808f004412b80450056001c0b68003056208c406b80bb04e61304088810902a21392022c035002213fc02280470c1a176c2ef82b10119011e0228035002223240718047002211b40384047806a01144648af50021011601a80110056001c023846904e6011408040478022011c06d84ff003a0044023860d0b6205b411b8035059e1f9c12e805502e217045e34047806a001c008802b00e211b41398045828a076a01fc031005605b427d814502862a0a01ac011006200ac003800309f6118c13984c9097a131c08889690ae5005600880310056001c001801508c609cc26484bd0a2200b64b48110802b00440158007002a11b4139814901b2003c0ed80dc802b004400e80310056001c0018015008e01d42378273094e00b40a480d90222144446b84c1006a25041864035806200ac2888035008613fc0b685bb0bc20ab42cf823104ea0a3405480450c8e0124029803f114d011e00a8011006200ac27f800702da000c02385df0bb6095c15882311cee050451e8a1f0982041c2cf8273023a035c02b4047806200ac0018059008e051c036404780b20ab415a804680b300540088055008e095c4bc8152808f170402340558056001c00184990c8213040884047802a22c40158a5d002a00c476a8011000e000c407827300de052407b8111090e3ada00ac01502a21f9c008801d006200ac27f84fb008e047c2ef80550ae6170415384d704d616cc143828500b6052402c82731cb611a40b88bfc80b700c427f8015008e047c2ef80550fce0044001806711ae022c06f4055806200ac24c830312d21442023c0150062004401584ff028228f44a089690bb613044be8272802b05443f3804300220074018802b01ca11bc13984a700d2052441b8511054e25a42b084d704d609d41428015023e1aac05485bb008a191c0248053007e21cc40188d11046011c41f4053806200ac07288e9100e21dc41380471085012601580e5101a240c43e88471056011e0ae81390546091c0eb8f5a808b00c447388cf120200fe22581f6802b0044003862880230074018802b02da13ec0088075008a014c00a883702a206440c9851b036600fc0d88069117e09cc2aa846108ce17ec19885f50dfa01744c983770d560204490894d1c4100fe008801500a600c441b84fb12c615ba00ac053002201d4018802b0006005400d803f04e61184233805d1d86012402a8c3f00da047c02385f113260e0202ac04900560a9c4b480ed01f624ca024c02b01e204143bc8932808f001c008803f04e6118402980750d56032c00a801b0552011a01fc015003600c41888053002201d427d84e1007e)) (q (ReplayFast.packedGroup 6 0x1046114069969201060208c6500d231d4639852d1cb101a66308c750a5a01fc6314041821a00b40208069018a35546a98d4d1aa214b41118769081a2b745ba40c5942e03145b94069821a00b402080691a3a35546a98d4d1aa214b407c8a8d1a6101a6086802d008203f40348f771b0d01a61a081071a5a35045f380c500d233bc00381b509062fba083c341043e041c0038069018a2cfa086cd45021a087c6af410d868235840fe86c517b601a4347800709062ca2085c3d31ac1041e09481058906286a081c5310a5a36fa080c52d1ba503f629880e98a5a350a063cee1018e26a2069c4e1083608aa020c04102f2034c2c280e881a701042c280d281f71334114815681f33afc0bd82130302144a07bc5310a5a364a07ac483153e1bbc72487610ce903ce1bc8a9e81e312dc25440ed854e09aa074c3fb1649039e24584f681c70d9c0fc40e185e62682001c2f30005037e2968b0c81bb14bc08540db82ba184206cc73d153d034e744839904da05e2066c21f141d031e0df83211566133416d40c595ba030e1908f7d164903062878728813b27845be409b813a2ccc1ea809b0e0500ce03d89cf059e0b5c52a8033136102f623f8a030b5e298450d40bb80f6273a058c025015902be18a8a71197210e470b409f85da027a056c2ed001502ae2948010814b0b94774409f811e002a04cc0b91a6902361cb808c812f13d438486df081e1b22046c2f1139a01ba045c3d70d1603aa044c3690d221b3c17282f8810f024402b408388223f0a003cccb199a337c6698531000e01fe1e98f9f1c6501c620885ac808b320453a8dc91db500fe3338f0d1f8900ce0d181b51d3500460198e62800f001c664400f85da016a003c00719a6003c008403788fa1a94019c3f31c8a0bf2007c007001e333c2c682ed00aa14941e78cd3199a337c6d98ccb00fe013419e8cd8803311f408140118032336a003ccd5007e0044667800f19a6164401b804516d633346688cdb19be1c9c38f807119b616440198617000e0fcc48f85a0800f001c1f64071960e2a7201bc00f0b2200fc0088ccf05da334c20583ff00aa1b642928cd11ee60c5c0388037065e3da4005835b0c3a01e404083e908e60f8c60189bf13aa306a040c42904e500de01b80718b2213842488d0a807f333c00782ed19aa33342c8803f005a313466d805504361494574403386da00cc1fd8273085215ec2608aa080230044669800f199e0f3c6d98ccb199a337c29680711bf2336a038cccd0b1a01fc1ad875116d50046667800f19a6337c66a852d0b2233340388cdb123e013466c861700223f04397821b0b4231341f986d880e3164403883ff162e383c5b082fc80ff14b478286ef0e0e3d8c579400380063bba03cc003086d01de0018ca280eb000c767407380061dd2038c0031d2d01be0018e3a80d3000c39d406380063b7a030c0030ea50176001874480b7000c511405980063cda02bc0031e0d002e001800a80ab000c281400f9992003c66e404f85763d2c3524045809a0112023c0031fad003e6678cd319be003c296804f008e3342027c9e116d501065648e6109e23dba007ccdf19a614b4667804f199a0874020800319aa333466f8cd30a5a0bb42c7840b07fe00b402a850319a2024454e8ec313be003c7b484150b8e30341f483c1193e2dac2a489bf06e90136001804c80ab3c6456f8652809f334c66f852d199e333410e804119aa0ffc7b28b6a809b14cc74b403b881e00ea016c02d006100d63a38034809314b4023c40f1f85011629685291a2d01065748cda806b3e8401a403f885e151c0488abe807b031c52180ca80770dbc7a4403787fe3da45498ec2806b38d47158309158605d2018c3e91ed20c8455b8ed4805b109c20d83ff13ea09ca015c591158100762178314803300642968cde80330d041e78db305cd005e0018e78802b000c0af40118a523952003cccf1eca001c007ccd7199e103466e8ec3062e0c2466686dd043a003c3a5858f1c5e336a007c21d079e10340198ec305f62a7418b823b131a089436e8cdb03fe1d2c57f4007883a10a46d84003800e004400183c1078a005c00784e90585000e003800f002200c40b68003002a00741e68019066e14e40158981006e00f4040863105ae064c4da89ac8057007400c85390062005427d856f0ad60ad40b68003156a04c4318803d01010076018801509f615bc2b582b5000e211400840198062005427d856f0ad60ad400c81e3006e154c491816d0262010c45b82490f25006600a800309f60074007816d007a155c5f98bcf1dc62fb200ac0070022161400a4007802200d400884e3074600c4015816d000613ec2b7856b13ae16ec0038dcf152e0794282802d00863b0416b8075125614741e48b1d13060064769803b187603cc29c803f008215dc12487390efe03343d140418dee00441d180310f9a238c48584ab120900fe46d82490f31006600884fb125606ac4e4863101f1001e01884fb0ad615bc15a8011007e22041e2887b00fa00644e480450056001c001895b1246041a01fc011001e13a406e803109f615bc007801109c600fc3b68765123a05b401884fb0ad615bc15a803f02622ad40078011005601041e08ed30aae18c40408b5317522d945cf8a17172900fe0088031000613ec01f804706aa0f04020404796f6) (ReplayFast.packedGroup 6 0x84c06e8083004a34c40568e5f0c6d009607280c7090228d4109800b163e009402f80691aa5020e51a8213038e001c04780831a6e318c23e8125024e1bcc4e94083800e023c0b7808303fa1b1438480ef01360dbc17e83f3146e29bc53b409b8136001c0478bcc81df010c07880ee810714bc0418d4881e300040fe86bf0d8a1b0475586f101e2104468c8fc7024e043403240f194ee2cc423e819d1e0903be5ec852f03fa1b0c74e86c50d822f7c0e786f10e123a2c23e83490c263f4407840dd800235546bc8d431ada02f458c809b8822026a063c00b0167071c51a82d3072e14dc07780ff13d232b2034c52f1452103c1bc87371dee04847628a650a66353a012c0251ac5002e022800b1aca39f40058dc11ada34d46b1847d146a084c6a3800d83fa1b1436086f10d5e3a2c1a48f0506f2067406e8d66801702cc0068e7d00d2001c00580ad9a8634c451a8ae704261934631400b80d2003473e820f000e070c2498db3038e2b9c05688b50016007c5ec8bcd08223b12034c069016739f400684931b66083c45a806f17c101a6034800d199635046a18a35081e084c31b8d3080d3003473e8a35042601a2056cb7b0a6a2f7a034c007004a03f4034805f817a007c02f40699aa62a446aa405f9d8a103c5f340259a9235e46bb840f0c6d0036012800d015a356a006c00d018e34ca006ce7d0256003457380691a92355402f808381063192034ca35042602c4085400d838e282c76d8a35025a02cc00681290b8a0e7c034400d804a05040848065021e003437e412d9db6071c01289f119de07c47a2412b838e009451285a7001504a67a18510824b10447504109822213940844027891e009c27183951f49048e48d86a48243067438241078d1e1c2408380ea815702ac694406b80d635ba034c48d00d1047e6b1805116f5046e5bb8b3f02322de205bc0b71479045e23e80aa822b035c21286fc821f12f4246410d80f62dea083c0a3150d040e0378b40820301fc6bf40fb80fe31d207cc3c5156e287a07bc5311f2103d621885f281b335e469d8d7681a70dcc37740c5881e0d9c062409f8052027a066c0010592065a064ca911995031e02b8bd6818b062417e831707e60b5418440c1818235542978d308183352468e8d450e561abc0608c21018734245ec40c19d0634c205bcfa3143d00fe384803e815f3db41a34069804a39dc034406b803a00645be40458d0e0112028c9e100323562015c531064a0be476183f306b63e1a00cc9e1020600ac27a80191ac100c60188e8c808f34dc2978d78805b06ec746402b9ab60076015801d00562b54023802d00560c8c5848ba0808f00ac016832316122ed4028802b062a109c016839d00d6011c3328e5880a300ac0168b09018a2e5c015802d064603140288c7a80d7150c4eb827a80a300b40158b09008e03140288b8f00560c8c1ce80630a62087c7cc8e9d0d8a1b040da86f10a86338c6d28d9f0906067406f405180562c241918b9a808f00ac06983911ce60c442138326805b00b402380511939017e298852f1be1011e01680511bc6031401580b9005a011c0288d9500d637c4297805e80d70314015802d008e01446ca853100bf088c18a840d073a017c72a87310a6619e43a586a7016e17247ae81270c6606d4035857110d229ca02fc2231caa1cc43a586a7141a291a023c02d00a236da016c0c7005a011c060805f005602e41ce83cf05fe030c0578cc718ba33142988483149628243af81b5198618cc10540c3843a030c1e98cbc818714c472c40c1818e02e406080c30a6214bc70e40c3947e011a060c04700560c54206839d0182149406440c19cb2011a028c02b01860c52023c02b00c600b4063802b062a1034640831701720e740628047189e31fc6438c8b0906282406085331909011e69680b9043e3e643ca8050805b031405c82ef0b1e011c33280cd005a036472a8e491cae32ba06cc0b90cca28fa066c02d18f63ddc6d140c1817232246418c7f190e14c406040c78056018c06340c9843608647908654818f00ac18a840d0172031406380c9019a324464b8c99192a375c10e8768819b031405c802b062a103411b80c70192320478f821b019a376c7258dcc819b396406681011b8d033610d820f1cb203342f28a00819b2a046e540c99b12363c63b8d8b1b2203dc1f240c781720bbc2c780470cca031c0648e591931032610d8e591bb6283c6ea40c79b2631dc6c880cd1b190316015839d146a01140e38a51041501a611a81470221017e031802a80a336241e98dae806306d465f402b80be02e4028802b006235da02fc05100d20c7c02f406980a200ac0638d791a9231ac10f83d31a6d017e1898ed5071a0c3a028c02b01723562020c59100a900ae1778041085a1644018802b1daa01541bc8525012616441a080071a8a03d46b040318b2210b4177805f00622a9476a80550aca2a82020c04100d206fc0288c2280d301041a080c7169a01460208069037e03240628d330a6235140dd8655042637b4093805106f23b82064c041085e06fc048834106263b541bc80d900ba001c07d80c9145e05ec0da8d3313ba05f46aa40d9837e2f6a062c1bf1a3d01a60208341018e01a45b88ba117362cbc6af4069868201045a0805d000e10bc5d08ed501f60de46f68d6104260362020c06913c2))) (q (q (ReplayFast.packedGroup 6 0x9400a8c29002630741ff8c211cb228fc0144025801e009460f402998021b646174025801e30c40078c2d0a5e393c6104015801e308c0078015184a00940148c270a6e01dc617840f0d962f22014c00f183e30c4297800f006e30c2012c00f186200546128c2d004a309c04b8bc8804b003c60f852f004900560078c23001e27845a4400f801e00f400a8d5b013a3592007c013001e00546908d1f13c22dc2007c015005200ac6b68d35007e358c29b8d471a7600bc0078d6a807f34d429781bb08fa351c69d8e8d1ad61acc358858d017900ae00a802b0172047a015c0b90056001c023804113c200fc699404196e600fe32c8e82805702e40288b3f017201445ba8b7300ba285c5ab4029805200ac6b0803d024500ae014803f0082350c0158b868083013c014403f805200546b6852d00a900be05c8d568053005406380b901322ce46b64015807a004c00a80291a4a352c6ad8d7f005e35bc596818b0d6600b469c402f80ee35f469d8d38805300a400a80131a5e00bc68f8d2f1472165458d847d009a39b4694402f802600a400a802f1a5a348c68f8013018a34a42938f0e805f348c29b800f1a3d00a6014802f0682027a017caef1ac100a60098029005e0304064803f17b611ec7dd847306f239c406e403f80e2022472c8d40805f005401480771ab100a600a8041005e352429b8d551a62354c2978029007e3332017c0150082032402c8deb005d01660388f0f00e201fc6a0404180ee031a00ac0150026347c00a8d61167234ca00ac03d002600546928d7f167234e200ac0410026016402380151a3634bc6958d2306f611f40698166802b011c00a8b3915de34da02cc01300b2025c5ea405980b2025e29b83691bd61a44367807106f211cc4f3405997ae2ce45f44041807a004c6a580c115de355201ec013012e00f4020801d07fe34841e780a30db234d402c8a171a8d028e00e8d21014600746b68d6b1a7634d2020c01d007a35a40098d21079e35b40518d350a5e34ec50b8d6b00b23a0c03c809101ea1ac40208d66814700746a340418ec211cc4c8403d814614dc1798003008202cc0388013007a03647278d2a81b3036406ecd411672361a06cc03d016601c472c40b38146025c6f5806b167d00f6051803d012d028e04b8013014602cc2c8804d0cca3e4469180c79a6e2ce46bc40b38166011c06380c981b234da063c0c700fe350469f821d1e7e062c36240c787fe277a059cd1b01ee348a051c0971a9203dc698409f808e3e4204bcd330026347c0dd8a4b1ac10226038807f8376349c5258d8680b331b400e8c6880ab35a4012c47d05cd004e00980551a923554296802518423e446a240558026351401ec53701122f62009c013183e386461840138026358470c8d3280533a14207837914c9004e0098047004a3e44023801500fe34da00acf911af1004e00980a3002a01ac0388a5317ad004e01280590052027c0c4836700aa033417e831707e6025c33b80130079025e04b80b31c3235fa059c0b30db603ea059c52f0db631d204fc0250a6e00a40b4801500e202cc04f8a531a8634e469e8d3f1476332a059c07117ae040403f800d18e9025e6a18d3919961d246314029804a016400a853700520db4026860506ce015406682fd0b2610042d28bd30726038c0ad83510b06130426181ab0ae60b3416b81b5012e033c1098bd7005e02cc6bf4097846a00bc6be8c6d060a3352017c0c517cd00a601280710052027c0634029804a01640388537005e272c00a8975036a0324014809717ce040429b86b50dc1025e03885371a72025c6a040c980e20094063ca5300e2350c69c80c91a81028e01282ff00b22cfc051836f0c36038429982fd07f632ac78d8581067d028e0518665004a3e445bd40a380b2009417f8537167e0da438986910d9e376453340719422350c2938d3c80b32df459f82ed004a031c023807100b2001c6d980dd06f63bf4377868d0e0e03ac05183d681bb031c5bd4071818e01c401240c7802a2cfa023c0fd008d01c65c38b7b00e22d5a035c36d0c0a0d9c26a835080ab00a40cb403f8052025a018c53700a900960128d471ada34d42978a531a69009601880b9004900c60638b8702360074035811f007e1acc362803116e5031e05c8050807b0844117803c817b1c2426e8af2814b0da424580e71ba20d4a00ac0150a6e0292059c52f1d3902be4af8434814b00043488369014a0d5a04dc0af0136002c04981c7012202cc0e18bd90a6a2dd2059c00b015e0244000809b038e28d44ba8bd9055e019403d8b74815f026c00580ad85e601bc5ec409b813603f451a821303fa1b1c5298d831a85026e04d8d49015a026c0058a3501c2084c6ba8d791a6e14bc57440ad813619946a48a531a6d026e0598e7c804b01445ba400d882213d43ad86df0049002e04d80c7000e00340058d7f1a9635bc51a821303fa041436281270de203cc615409b801603940068d4b1a72071c51a80b31656084c52b81fd0d8a1b0c3788b7d17c2068c71e83451db1020e03d8b76808b01445bb400d808a0032034ca991e09003600680c7001600046ac8d451a66355c6b08a35042602f47e38411151d017e0fd8e650d8a0fcc37880ae804b0fcc4dc8ec2801b031c0058a35042603740128d471b8234d46b1847d0019009600580c7146a) (ReplayFast.packedGroup 6 0x391c00cc0191a890036004800d002100660088027009200640158d971a4604645f5402b80aa004200cc011079e002c0248d97009200645c44027801a0022008c011009200840088e470011004600a801101262dc4697800f1992002405480271a4601345ea4027801e2f5401b8d1a8023352c0048069004900260088009153500460178091002200240078d0917c10046004802f011e02440038d6f001e34e40088be1006e35fa008c02f01222df4004c02f001200ac00480450172002601d8009004e34dc0088d30804f0024699800f1a122f5a004c03b001200c4013800f1a3e34245ea4027807600240188d23166a347468f847f004d00260178091005200f402380091b5a009e01380a1014e022a013c1fb00be1b140208d78801302440078029011e002406682d30a6e342423980271cce017402d8be6808f00f4017808f000e003c6848bd0807b00bc0478ccf011e0244000800f007a3564169839715ae019c0418bda807b003c5ed8d61006e2dda01dc03b1a6a390c6b1800f1ada2de401b8bdc8077355c0078d0917b900c60178091001500be633802f002a3182017c02f02de00ec001803318e100be018809501ca00bc54e8c6b022e31d2018cc6f0062003a01dc03d18f100c6018803a807b00a4646403b805e31a40288b5680632f3401d803118e500ee01d8c6d012638345ab4031928a186c232800900f201cc203402f98ce003c6848bcc803f11fc00f402d88fe01aa011c0b91a45007600c8b708027104401e4003802a000c0248d1c80073da41ad80310006008c2c783ff0ce23b0c0488093062e117c1e080070026007400a8d22803b103400e802d0d7e38d41848d62805b07f404080528027120c038400387fe0fa417e800307fe163c17e83e908e6008c78c8c03012602442058491098601bc01680131a4500b602380650d6201ec016802f036a01b4613407b80d23242037cf190126008c1ff858f05fa0fa41ad847300de001c038c0df00ca1bba037cf1901260ffc17e804907d212442618c031a3a004e6158012809300a46984047805236e2011c0151a5e00746b683ff170e003c3388f691d863554048802306b60c5c63a8d79043601241bc8655036a38f45f44003869a000a014c0470051017e023805e80d7011c5274069808e28fa032c04715e5012602386ea807f011c173403d808e1d6a01cc0470ec500ce0238e4e805f011c0d0400d808e0032010c0471ca50016002806e803f011c396400580d20014007802f05e60bc4010801f00fa001a00fc115003d0016007807b005e0bcc00582ef0066035406b803d000a19fc179814105e20bb424c849319fe23ec484889d0b86357a002c2f300120bbc0028067019e131421d403380f60bcc0058009140a06c401c8aaf019600cc01ec06b046500e6002814d11da019a019c00901aa0954065402f805e00cc00782f309fa0bbc01c80710bbe310c21e83e71a0900e61318265140900ce179800b05de110411b803d006600f4179800b046e00fc6608039192500fe17982ef08820124634403d80ca0bcc005823705de110403f82f31af900be02382f300160bbc0178441046e003c01f8065010a38446f9821b00790216177807f9ad61044431889880cb0bb4657403f85e600bc005823705de11041768033007e32a4024c2f1081e226410e8ca10092329a01fc047001e0bcc01782ef196a1fbc01e403385e60bbc1118899082a104c6b2402f85e6002c27e82ef000a00fc03f800f00f638f4032814704622d2c179800b04620024002808500660e2c2af82ed09fa13e417882710176081c0f582e11db228641b88555005e18ba042c2f309fa0bc424689b7097a178203fc03f001e0bcc27e82ef000a01ec29a806500d618045a5403f85e6002c0438ab501da01fc179800b007e072c04281e5139d00fe179800909fa0bbc00282ad0c7e0acc01f85e10222118457c408780fe0bcc004800505e207040e4802104e200ce08e87a9006501fe178800705e6124c03ec20f1b5a22d2034c2f3001601a2038c25704aa2812035c005055a0abc032406985da347a031c0470e51016602384f480ab0f3c0054035806a1afa023c04700aa34cc02c807080bb0b4c310848f09823d941ef405985022f5a02ac04700aa01c42978b870a5e01ac6b04055808e01c42978d610592003a00fc07b003e05044fb401181d2350c02a8d3908fa004469940559a66350c0748e551c92015431a8d3e80ab1ca471a8e5507fe163c11d847315e5013e7008b3a807314bc72c852f005100de03d801f090600e2014c00f005235140618d4b1a9200dc6aa40398072044c07585cb0d1a068c37780688043124c010848c807b1ca45228e351c5606040bb8ed7036a0c5c1834029815a3514014802380460244049800105a60e5c15f83e1090a0d8c01e402980522f62018c58f05e600c2014c087003e35245ba80630051013629b808c80831204083403f855a2622010c02100f60e7c05f403d807a2fe2011ce6b07f602941b4838506a6376403e80228067007c4ff40298a621cac357899d00660d6c0c089fd13863a1a013c02905a62b5c013403d85fa3b0c1998b4480530e5c15f82d3005202da017c5f10b6900ae7be8ab1015d00a627480f8804b002c69240158136004a005c00b0025003e0078c1f001e308c0078c310a5e)) (q (ReplayFast.packedGroup 4 0x3ac05081fa8003003c00a800100222f52000c0030036005401280011a560fe400782ed003a004c01f8c6100c2005c59040018006006c00a800100ee348c0128d2f08fa0bb403980aa8003006c000801d001e278400c40018006003c010800517c20bfc00780210016006c00b802700460004003800508fe399c5f340278006003c00d80170002001c00a80251a5a00b46914023800635bc6bb840f043a07f402780228043008400dcb770036003a011c0351ae1007e699800f00122f5a00ec01d17b9002e001802700163484001800b002e009c0158d2d0006002c691840f0046000400f80068057009c001800b1b31009e0148027000a2dca013c02917ad00660088b3e8007003c00c8bd7000600645ed4003804e00a400c800300662f92013c019002a2f52011c0151a3d00661798009000a0062010c00f00122cfa00ec00f000a2de200dc00517b5000600080b08033000408140178002005a008c00100e900160008004801b010c007400980ae0006010802b0002008c000802b00420072000c021000200441e7800b1a41000600a8009001a0002004c00d1a3d000600c80090436009c0bb817500b206040da80090022104400c821b00021b7c33d83090616346405a831706f2049c02580d100da006c5a640279c56018a010c0210012) (ReplayFast.packedGroup 2 0xf8001005201a4001800f16ae00145e640038036003c1768061002e007c001801b001e00240008bdf000e02a40068be91b66002c37786b101be2a7c746819f074a06dc0dc81a517c229ac568803907ea0fdc06d400b803e0004014868d1c92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29368 : (runProg 6 (evenMask 217) (s29368,get4 s29368 0) p29368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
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
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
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
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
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
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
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
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h29 h50 h51 h57 h67 h74 h82 h85 h89 h110 h114 h115 h119 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s29368 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4212 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u10 Z1313 10),(R Z5660 u29 29),(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨Z2176,(R (R Z7054 u18 18) u82 82),Z2176,Z2176⟩,⟨Z3098,(R (R Z7747 u34 34) u125 125),Z3098,Z3098⟩⟩,⟨⟨Z386,Z4450,Z386,Z386⟩,⟨(R u32 Z1535 32),(R Z6129 u34 34),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z7325,Z2314,Z2314⟩,Z3434⟩,⟨⟨Z658,Z4686,Z658,Z658⟩,⟨Z1770,(R Z6557 u34 34),Z1770,Z1770⟩,⟨(R u113 Z2520 113),(R Z7446 u34 34),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3688⟩,⟨⟨Z989,Z5126,Z989,Z989⟩,⟨Z2004,(R (R (R Z6801 u4 4) u18 18) u82 82),Z2004,Z2004⟩,⟨(R u119 Z2869 119),(R (R Z7555 u18 18) u82 82),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4270 u29 29),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1377,(R Z5748 u29 29),Z1377,Z1377⟩,⟨Z2223,(R (R (R Z7084 u18 18) u82 82) u89 89),Z2223,Z2223⟩,⟨Z3179,Z7846,Z3179,Z3179⟩⟩,⟨⟨(R u10 (R u2 Z476 2) 10),Z4502,(R u10 (R u2 Z476 2) 10),(R u10 (R u2 Z476 2) 10)⟩,⟨(R u32 Z1581 32),(R Z6290 u125 125),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R Z7345 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4751,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1846,(R Z6628 u125 125),Z1846,Z1846⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7492 u18 18) u82 82),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3762⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u29 29),(R Z5197 u29 29),(R (R (R Z1068 u5 5) u17 17) u29 29),(R (R (R Z1068 u5 5) u17 17) u29 29)⟩,⟨Z2025,(R (R (R Z6829 u4 4) u34 34) u89 89),Z2025,Z2025⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7594 u34 34),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4034⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4334,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1418 32),Z5852,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2239,Z7145,Z2239,Z2239⟩,(R Z3260 u125 125)⟩,⟨⟨Z550,Z4556,Z550,Z550⟩,⟨(R u32 Z1631 32),(R (R (R Z6364 u18 18) u34 34) u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2430 112),(R Z7382 u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3557⟩,⟨⟨Z761,Z4913,Z761,Z761⟩,⟨Z1871,(R (R (R Z6721 u4 4) u6 6) u34 34),Z1871,Z1871⟩,⟨Z2754,(R (R (R Z7510 u18 18) u82 82) u85 85),Z2754,Z2754⟩,Z3832⟩,⟨⟨(R u119 Z1184 119),(R Z5264 u29 29),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2067 112),(R Z6863 u4 4),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3009,(R Z7652 u85 85),Z3009,Z3009⟩,Z4086⟩⟩,⟨⟨⟨Z341,Z4402,Z341,Z341⟩,⟨(R u96 Z1456 96),(R Z6018 u4 4),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R (R Z7307 u18 18) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3339⟩,⟨⟨Z616,Z4630,Z616,Z616⟩,⟨(R u96 Z1653 96),(R (R Z6456 u34 34) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),(R Z7412 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3651⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5059,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1950 u6 6) u34 34),(R Z6771 u4 4),(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨(R u119 Z2822 119),(R (R (R (R Z7530 u18 18) u34 34) u82 82) u125 125),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3870⟩,⟨⟨(R u32 Z1221 32),Z5495,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2116,(R (R (R Z6952 u6 6) u18 18) u82 82),Z2116,Z2116⟩,⟨(R Z3051 u115 115),(R (R Z7690 u34 34) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,(R Z4148 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4226,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z5723 u29 29),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7066,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3103,(R (R Z7768 u34 34) u125 125),Z3103,Z3103⟩⟩,⟨⟨Z403,Z4462,Z403,Z403⟩,⟨(R u96 Z1549 96),Z6145,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,Z7330,Z2336,Z2336⟩,Z3443⟩,⟨⟨Z666,Z4708,Z666,Z666⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6568 u34 34) u125 125),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2646,Z7454,Z2646,Z2646⟩,Z3704⟩,⟨⟨Z1021,(R Z5140 u29 29),Z1021,Z1021⟩,⟨Z2010,(R (R Z6807 u4 4) u89 89),Z2010,Z2010⟩,⟨(R u119 Z2876 119),(R Z7570 u85 85),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4286,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1403,(R Z5752 u29 29),Z1403,Z1403⟩,⟨Z2227,(R (R Z7088 u18 18) u82 82),Z2227,Z2227⟩,Z3202⟩,⟨⟨Z512,(R Z4516 u29 29),Z512,Z512⟩,⟨(R u96 Z1601 96),Z6313,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),(R Z7353 u34 34),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3508⟩,⟨⟨Z735,Z4760,Z735,Z735⟩,⟨Z1852,(R Z6650 u125 125),Z1852,Z1852⟩,⟨(R u49 Z2687 49),(R (R Z7496 u18 18) u82 82),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3767⟩,⟨⟨Z1141,(R Z5224 u29 29),Z1141,Z1141⟩,⟨(R u48 Z2038 48),(R (R Z6834 u4 4) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2984,Z7598,Z2984,Z2984⟩,Z4052⟩⟩,⟨⟨⟨Z310,Z4352,Z310,Z310⟩,⟨(R u32 Z1425 32),Z5866,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),(R Z7157 u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z560 u67 67),Z4570,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1639 32),(R (R Z6376 u18 18) u82 82),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2434 112),(R (R Z7398 u18 18) u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3572⟩,⟨⟨Z765,Z4962,Z765,Z765⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z6734 u4 4) u18 18) u82 82),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2768,(R (R (R Z7514 u18 18) u82 82) u89 89),Z2768,Z2768⟩,Z3854⟩,⟨⟨(R u119 Z1194 119),Z5292,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2074 112),(R (R (R Z6887 u6 6) u18 18) u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7662 u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4098⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4414,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z6046 u6 6) u18 18) u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z7311 u18 18) u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3388⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u29 29),Z4646,(R (R (R Z639 u5 5) u9 9) u29 29),(R (R (R Z639 u5 5) u9 9) u29 29)⟩,⟨(R u96 Z1657 96),(R Z6476 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z7421,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3660⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5067,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1957,(R (R Z6778 u4 4) u125 125),Z1957,Z1957⟩,⟨(R u119 Z2833 119),(R (R Z7536 u18 18) u82 82),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3875⟩,⟨⟨(R u96 Z1236 96),(R Z5540 u29 29),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2130,(R (R (R (R Z6958 u6 6) u18 18) u82 82) u125 125),Z2130,Z2130⟩,⟨Z3075,(R Z7702 u89 89),Z3075,Z3075⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨Z186,Z4238,Z186,Z186⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z5739 u29 29),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2204,(R Z7071 u89 89),Z2204,Z2204⟩,⟨(R (R Z3130 u29 29) u57 57),Z7780,(R (R Z3130 u29 29) u57 57),(R (R Z3130 u29 29) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4478,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1559 96),(R (R Z6240 u18 18) u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7335 u85 85),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3452⟩,⟨⟨Z670,Z4720,Z670,Z670⟩,⟨(R (R Z1814 u67 67) u115 115),Z6582,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7467 u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3721⟩,⟨⟨(R Z1036 u82 82),(R Z5144 u29 29),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2016,(R Z6811 u4 4),Z2016,Z2016⟩,⟨(R u113 Z2933 113),(R Z7576 u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4002⟩⟩,⟨⟨⟨Z281,Z4302,Z281,Z281⟩,⟨(R Z1407 u89 89),Z5788,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2231,(R (R (R Z7094 u18 18) u82 82) u125 125),Z2231,Z2231⟩,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z531,(R Z4530 u29 29),Z531,Z531⟩,⟨(R u96 Z1605 96),Z6328,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),(R (R Z7361 u34 34) u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3522⟩,⟨⟨Z740,(R Z4773 u29 29),Z740,Z740⟩,⟨Z1858,Z6680,Z1858,Z1858⟩,⟨(R u49 Z2700 49),(R (R (R (R Z7501 u18 18) u82 82) u85 85) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3774⟩,⟨⟨(R Z1145 u85 85),(R Z5247 u29 29),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2045 48),(R (R Z6842 u4 4) u34 34),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2993 u114 114),Z7616,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4062⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4370,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),(R Z5914 u34 34),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),(R Z7295 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z565,Z4586,Z565,Z565⟩,⟨(R u96 Z1645 96),(R (R Z6396 u18 18) u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),(R (R Z7402 u18 18) u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3616⟩,⟨⟨Z771,Z4985,Z771,Z771⟩,⟨Z1918,(R Z6742 u4 4),Z1918,Z1918⟩,⟨Z2776,(R (R (R Z7519 u18 18) u82 82) u89 89),Z2776,Z2776⟩,Z3860⟩,⟨⟨(R u32 Z1206 32),(R Z5371 u29 29),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2084,(R (R (R Z6932 u6 6) u18 18) u82 82),Z2084,Z2084⟩,⟨Z3031,(R (R Z7672 u85 85) u125 125),Z3031,Z3031⟩,Z4114⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),(R Z4426 u29 29),(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R Z6064 u6 6) u34 34),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2292,(R (R Z7317 u18 18) u82 82),Z2292,Z2292⟩,Z3395⟩,⟨⟨Z647,Z4658,Z647,Z647⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6501 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2485 112),(R Z7427 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3668⟩,⟨⟨Z941,(R Z5077 u29 29),Z941,Z941⟩,⟨(R Z1971 u110 110),(R (R (R Z6793 u4 4) u18 18) u82 82),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7540 u18 18) u82 82),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3880⟩,⟨⟨(R u96 Z1244 96),(R Z5603 u29 29),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2135,(R (R Z6977 u6 6) u85 85),Z2135,Z2135⟩,⟨Z3081,(R (R Z7711 u89 89) u125 125),Z3081,Z3081⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4258,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1372,(R Z5744 u29 29),Z1372,Z1372⟩,⟨Z2214,Z7080,Z2214,Z2214⟩,⟨Z3165,(R Z7802 u125 125),Z3165,Z3165⟩⟩,⟨⟨(R u10 Z472 10),Z4492,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1577 32),Z6264,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),(R Z7341 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3463⟩,⟨⟨(R u10 Z690 10),Z4732,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1826,Z6608,Z1826,Z1826⟩,⟨Z2673,(R Z7488 u125 125),Z2673,Z2673⟩,Z3758⟩,⟨⟨(R Z1041 u82 82),Z5179,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u119 Z2020 119),(R (R Z6817 u4 4) u125 125),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2959,(R Z7581 u89 89),Z2959,Z2959⟩,Z4014⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4318,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1411,Z5813,Z1411,Z1411⟩,⟨Z2235,(R Z7121 u89 89),Z2235,Z2235⟩,(R Z3235 u55 55)⟩,⟨⟨Z541,(R Z4542 u29 29),Z541,Z541⟩,⟨Z1624,(R (R (R Z6353 u18 18) u82 82) u85 85),Z1624,Z1624⟩,⟨(R u48 Z2410 48),Z7370,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3536⟩,⟨⟨Z746,Z4906,Z746,Z746⟩,⟨Z1864,Z6704,Z1864,Z1864⟩,⟨Z2734,(R (R (R Z7505 u18 18) u82 82) u85 85),Z2734,Z2734⟩,Z3828⟩,⟨⟨Z1159,(R Z5260 u29 29),Z1159,Z1159⟩,⟨(R u112 Z2058 112),(R Z6851 u4 4),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2998 u114 114),(R (R Z7635 u85 85) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4074⟩⟩,⟨⟨⟨Z334,Z4386,Z334,Z334⟩,⟨(R u96 Z1446 96),(R (R (R Z5974 u4 4) u18 18) u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z7299,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3328⟩,⟨⟨Z601,Z4604,Z601,Z601⟩,⟨(R u96 Z1649 96),Z6413,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),(R (R Z7406 u18 18) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3620⟩,⟨⟨Z775,(R Z5007 u29 29),Z775,Z775⟩,⟨Z1923,(R Z6766 u4 4),Z1923,Z1923⟩,⟨(R Z2785 u114 114),(R (R (R Z7523 u18 18) u34 34) u82 82),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3864⟩,⟨⟨(R u32 Z1215 32),Z5450,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R (R Z6948 u6 6) u18 18) u82 82) u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3044,(R (R Z7686 u85 85) u125 125),Z3044,Z3044⟩,Z4134⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z4442,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u32 Z1531 32),Z6111,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,(R Z7321 u89 89),Z2305,Z2305⟩,Z3427⟩,⟨⟨Z652,Z4674,Z652,Z652⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6540 u34 34),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u113 Z2516 113),(R Z7436 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3677⟩,⟨⟨Z967,Z5117,Z967,Z967⟩,⟨Z1977,(R (R (R Z6797 u4 4) u18 18) u82 82),Z1977,Z1977⟩,⟨(R Z2864 u55 55),(R (R (R Z7545 u18 18) u82 82) u125 125),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3884⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5637,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u10 Z2146 10),(R (R (R Z7000 u6 6) u34 34) u125 125),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3088,(R (R Z7732 u89 89) u125 125),Z3088,Z3088⟩,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4214,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1314,Z5707,Z1314,Z1314⟩,⟨(R Z2183 u110 110),(R Z7057 u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3099,(R Z7751 u34 34),Z3099,Z3099⟩⟩,⟨⟨Z389,Z4452,Z389,Z389⟩,⟨(R u96 Z1546 96),Z6133,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z7326,Z2315,Z2315⟩,Z3436⟩,⟨⟨Z659,Z4690,Z659,Z659⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6560 u34 34),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7451 u34 34),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3699⟩,⟨⟨(R (R Z1010 u4 4) u18 18),(R Z5127 u29 29),(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨(R u119 Z2006 119),(R (R (R Z6803 u4 4) u18 18) u82 82),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2870 119),(R (R Z7558 u18 18) u82 82),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4274,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,(R Z5749 u29 29),Z1380,Z1380⟩,⟨Z2224,(R (R (R Z7085 u18 18) u34 34) u82 82),Z2224,Z2224⟩,Z3181⟩,⟨⟨(R u10 (R u2 Z477 2) 10),Z4506,(R u10 (R u2 Z477 2) 10),(R u10 (R u2 Z477 2) 10)⟩,⟨(R u32 Z1582 32),(R (R Z6294 u18 18) u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R Z7346 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3503⟩,⟨⟨(R Z721 u110 110),Z4754,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1847,Z6632,Z1847,Z1847⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7493 u18 18) u82 82),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3763⟩,⟨⟨Z1095,Z5208,Z1095,Z1095⟩,⟨Z2030,(R (R Z6830 u4 4) u89 89),Z2030,Z2030⟩,⟨Z2973,(R Z7595 u34 34),Z2973,Z2973⟩,Z4038⟩⟩,⟨⟨⟨Z300,Z4338,Z300,Z300⟩,⟨(R u32 Z1419 32),Z5853,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2240,Z7150,Z2240,Z2240⟩,Z3264⟩,⟨⟨Z554,Z4558,Z554,Z554⟩,⟨(R u32 Z1633 32),(R (R Z6368 u18 18) u82 82),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2431 112),Z7390,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3559⟩,⟨⟨Z762,Z4915,Z762,Z762⟩,⟨Z1873,(R (R Z6725 u4 4) u6 6),Z1873,Z1873⟩,⟨(R Z2759 u50 50),(R (R (R (R Z7511 u18 18) u82 82) u85 85) u125 125),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3842⟩,⟨⟨Z1191,(R Z5265 u29 29),Z1191,Z1191⟩,⟨(R u112 Z2070 112),(R Z6872 u4 4),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,(R (R Z7659 u85 85) u125 125),Z3018,Z3018⟩,Z4090⟩⟩,⟨⟨⟨Z346,Z4404,Z346,Z346⟩,⟨(R u96 Z1457 96),(R (R Z6026 u4 4) u125 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z7308 u18 18) u82 82) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3341⟩,⟨⟨(R Z617 u74 74),Z4634,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1654 96),(R Z6460 u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),(R Z7413 u34 34),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3654⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5062 u29 29),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1951,(R Z6773 u4 4),Z1951,Z1951⟩,⟨(R u119 Z2823 119),(R (R Z7531 u18 18) u82 82),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3871⟩,⟨⟨(R u96 Z1229 96),Z5505,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2119,(R (R (R Z6954 u6 6) u18 18) u82 82),Z2119,Z2119⟩,⟨Z3052,(R (R Z7695 u34 34) u89 89),Z3052,Z3052⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4228,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5727 u29 29),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7067 u125 125),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3104,Z7769,Z3104,Z3104⟩⟩,⟨⟨Z404,Z4466,Z404,Z404⟩,⟨(R u96 Z1556 96),Z6149,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,(R Z7331 u125 125),Z2339,Z2339⟩,Z3445⟩,⟨⟨Z667,Z4710,Z667,Z667⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6569,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2647,Z7459,Z2647,Z2647⟩,Z3706⟩,⟨⟨Z1025,(R Z5141 u29 29),Z1025,Z1025⟩,⟨(R u119 Z2013 119),(R (R Z6808 u4 4) u34 34),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2892,(R Z7572 u85 85),Z2892,Z2892⟩,Z3990⟩⟩,⟨⟨⟨Z275,Z4290,Z275,Z275⟩,⟨Z1404,Z5757,Z1404,Z1404⟩,⟨Z2228,(R (R Z7089 u18 18) u82 82),Z2228,Z2228⟩,(R (R Z3205 u110 110) u125 125)⟩,⟨⟨Z518,(R Z4518 u29 29),Z518,Z518⟩,⟨(R u96 Z1602 96),Z6317,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R Z7355 u34 34),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3510⟩,⟨⟨Z736,Z4761,Z736,Z736⟩,⟨Z1853,(R Z6652 u125 125),Z1853,Z1853⟩,⟨(R u49 Z2688 49),(R (R Z7498 u18 18) u82 82),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3769⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5226,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2039 48),(R (R Z6837 u4 4) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2985,Z7603,Z2985,Z2985⟩,Z4054⟩⟩,⟨⟨⟨Z320,Z4354,Z320,Z320⟩,⟨(R u32 Z1426 32),Z5868,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),(R Z7172 u125 125),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z562 u67 67),Z4574,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1642 32),(R (R Z6380 u18 18) u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7399 u18 18) u82 82) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3613⟩,⟨⟨Z766,Z4981,Z766,Z766⟩,⟨Z1899,(R Z6735 u4 4),Z1899,Z1899⟩,⟨Z2769,(R (R (R Z7515 u18 18) u82 82) u89 89),Z2769,Z2769⟩,Z3855⟩,⟨⟨(R Z1195 u85 85),Z5303,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2076 112),(R Z6896 u6 6),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3026,(R Z7664 u85 85),Z3026,Z3026⟩,Z4102⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4418,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z6047 u6 6) u18 18) u82 82),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2285 112),(R (R Z7312 u18 18) u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3392⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u29 29),Z4650,(R (R (R Z643 u5 5) u9 9) u29 29),(R (R (R Z643 u5 5) u9 9) u29 29)⟩,⟨(R u96 Z1658 96),(R Z6484 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z7422 u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3663⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5069,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1960,(R (R (R Z6779 u4 4) u18 18) u82 82),Z1960,Z1960⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7537 u18 18) u82 82),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3877⟩,⟨⟨(R u96 Z1238 96),(R Z5541 u29 29),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2131,(R (R Z6960 u6 6) u89 89),Z2131,Z2131⟩,⟨Z3077,(R Z7703 u89 89),Z3077,Z3077⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨Z187,Z4246,Z187,Z187⟩,⟨Z1360,(R Z5741 u29 29),Z1360,Z1360⟩,⟨Z2205,Z7073,Z2205,Z2205⟩,⟨(R (R Z3131 u29 29) u57 57),(R Z7781 u125 125),(R (R Z3131 u29 29) u57 57),(R (R Z3131 u29 29) u57 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4482,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1560 96),(R Z6253 u34 34),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7336 u85 85),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3455⟩,⟨⟨Z671,Z4722,Z671,Z671⟩,⟨(R (R Z1815 u67 67) u115 115),Z6584,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7472,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3722⟩,⟨⟨(R Z1037 u82 82),(R Z5145 u29 29),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u119 Z2017 119),(R Z6812 u4 4),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2942 u89 89) u125 125),(R (R Z7577 u85 85) u125 125),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩,(R Z4006 u29 29)⟩⟩,⟨⟨⟨Z282,Z4306,Z282,Z282⟩,⟨(R Z1408 u89 89),Z5803,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2232,(R Z7096 u89 89),Z2232,Z2232⟩,Z3211⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4534 u29 29),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),Z6332,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),Z7362,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3524⟩,⟨⟨Z741,(R Z4854 u29 29),Z741,Z741⟩,⟨Z1859,Z6684,Z1859,Z1859⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R (R (R Z7502 u18 18) u34 34) u82 82) u85 85),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3794⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5252,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u48 Z2047 48),(R (R Z6843 u4 4) u34 34),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2994 u114 114),(R Z7617 u125 125),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4066⟩⟩,⟨⟨⟨Z328,Z4374,Z328,Z328⟩,⟨(R u96 Z1440 96),Z5930,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R Z7296 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z590 u4 4),Z4590,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1646 96),(R (R (R Z6398 u18 18) u82 82) u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2458 48),(R (R Z7403 u18 18) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3617⟩,⟨⟨Z772,Z4990,Z772,Z772⟩,⟨Z1919,(R Z6743 u4 4),Z1919,Z1919⟩,⟨(R Z2781 u114 114),(R (R (R Z7520 u18 18) u82 82) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3861⟩,⟨⟨(R u32 Z1209 32),(R Z5372 u29 29),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6936 u6 6) u34 34),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3032,(R (R Z7677 u85 85) u125 125),Z3032,Z3032⟩,Z4118⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u6 6),Z4430,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z6080 u6 6),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2295,(R (R Z7318 u18 18) u82 82),Z2295,Z2295⟩,Z3397⟩,⟨⟨Z648,Z4662,Z648,Z648⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6504 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z7433 u85 85) u125 125),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3670⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z5091 u29 29),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1972 u110 110),(R (R (R (R Z6794 u4 4) u18 18) u82 82) u85 85),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7541 u18 18) u82 82),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3881⟩,⟨⟨(R u96 Z1245 96),Z5610,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R (R Z6987 u6 6) u89 89),Z2136,Z2136⟩,⟨Z3082,(R Z7716 u89 89),Z3082,Z3082⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4260,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1374,(R Z5745 u29 29),Z1374,Z1374⟩,⟨Z2217,(R Z7081 u125 125),Z2217,Z2217⟩,⟨Z3166,(R Z7811 u125 125),Z3166,Z3166⟩⟩,⟨⟨(R u10 (R u2 Z473 2) 10),Z4494,(R u10 (R u2 Z473 2) 10),(R u10 (R u2 Z473 2) 10)⟩,⟨(R u32 Z1578 32),Z6274,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R (R Z7342 u85 85) u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3464⟩,⟨⟨(R Z695 u6 6),Z4733,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1843 u4 4),Z6612,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2674,(R (R (R Z7489 u18 18) u82 82) u85 85),Z2674,Z2674⟩,Z3759⟩,⟨⟨Z1046,Z5183,Z1046,Z1046⟩,⟨Z2021,(R (R (R Z6819 u4 4) u34 34) u85 85),Z2021,Z2021⟩,⟨Z2962,(R Z7589 u34 34),Z2962,Z2962⟩,Z4018⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4322,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1412 u89 89),Z5814,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2236,(R Z7126 u89 89),Z2236,Z2236⟩,(R Z3236 u55 55)⟩,⟨⟨Z544,(R Z4546 u29 29),Z544,Z544⟩,⟨(R u32 Z1628 32),(R (R (R Z6356 u18 18) u82 82) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),Z7375,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3540⟩,⟨⟨Z747,(R Z4910 u29 29),Z747,Z747⟩,⟨Z1865,(R Z6712 u125 125),Z1865,Z1865⟩,⟨Z2748,(R (R (R Z7506 u18 18) u82 82) u85 85),Z2748,Z2748⟩,Z3829⟩,⟨⟨Z1160,(R Z5261 u29 29),Z1160,Z1160⟩,⟨(R u112 Z2061 112),(R Z6853 u4 4),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,(R (R Z7636 u85 85) u89 89),Z2999,Z2999⟩,(R Z4078 u29 29)⟩⟩,⟨⟨⟨Z335,Z4390,Z335,Z335⟩,⟨(R u96 Z1450 96),(R (R Z5987 u4 4) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),Z7300,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3333⟩,⟨⟨(R Z612 u74 74),Z4606,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1650 96),Z6417,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2467 48),(R (R Z7408 u18 18) u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3644⟩,⟨⟨Z777,Z5053,Z777,Z777⟩,⟨Z1924,(R (R Z6767 u4 4) u85 85),Z1924,Z1924⟩,⟨(R Z2786 u114 114),(R (R (R Z7524 u18 18) u34 34) u82 82),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3866⟩,⟨⟨(R u32 Z1216 32),(R Z5459 u29 29),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2110,(R (R (R (R Z6949 u6 6) u18 18) u34 34) u82 82),Z2110,Z2110⟩,⟨(R Z3046 u115 115),(R (R Z7687 u85 85) u125 125),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4138⟩⟩,⟨⟨⟨Z380,Z4444,Z380,Z380⟩,⟨(R u32 Z1532 32),(R (R Z6115 u18 18) u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,(R Z7322 u34 34),Z2311,Z2311⟩,Z3428⟩,⟨⟨Z654,Z4676,Z654,Z654⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6541 u34 34),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u113 Z2517 113),(R Z7437 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3680⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5118,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1990,(R (R (R Z6798 u4 4) u18 18) u82 82),Z1990,Z1990⟩,⟨(R Z2865 u55 55),(R (R Z7549 u18 18) u82 82),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3885⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z5649,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2164,(R (R Z7030 u6 6) u125 125),Z2164,Z2164⟩,⟨Z3092,(R Z7733 u34 34),Z3092,Z3092⟩,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4218,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u10 Z1317 10),(R Z5712 u29 29),(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z7058 u34 34),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3100,(R Z7752 u34 34),Z3100,Z3100⟩⟩,⟨⟨Z391,Z4454,Z391,Z391⟩,⟨(R u96 Z1547 96),Z6137,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z7327,Z2332,Z2332⟩,Z3437⟩,⟨⟨Z660,Z4694,Z660,Z660⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6561 u34 34),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2628,(R (R Z7452 u34 34) u125 125),Z2628,Z2628⟩,Z3701⟩,⟨⟨(R Z1014 u4 4),(R Z5138 u29 29),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z2007,(R (R (R Z6804 u4 4) u18 18) u82 82),Z2007,Z2007⟩,⟨(R u119 Z2872 119),(R (R (R Z7560 u18 18) u82 82) u125 125),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4278,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1385,(R Z5750 u29 29),Z1385,Z1385⟩,⟨Z2225,(R (R Z7086 u18 18) u82 82),Z2225,Z2225⟩,Z3182⟩,⟨⟨(R u10 Z478 10),Z4510,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1599 96),(R (R Z6296 u18 18) u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),(R Z7351 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3505⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4757 u29 29),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1848,Z6636,Z1848,Z1848⟩,⟨Z2681,(R (R Z7494 u18 18) u82 82),Z2681,Z2681⟩,Z3764⟩,⟨⟨(R (R Z1121 u6 6) u18 18),(R Z5211 u29 29),(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R u48 Z2032 48),(R (R Z6831 u4 4) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2978,(R (R Z7596 u34 34) u125 125),Z2978,Z2978⟩,Z4046⟩⟩,⟨⟨⟨Z308,Z4342,Z308,Z308⟩,⟨(R u32 Z1420 32),Z5862,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2241,(R Z7151 u125 125),Z2241,Z2241⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z557,Z4562,Z557,Z557⟩,⟨(R u32 Z1636 32),(R (R Z6372 u18 18) u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2432 112),Z7395,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3560⟩,⟨⟨Z763,Z4916,Z763,Z763⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6726 u4 4) u6 6),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2762,(R (R (R (R Z7512 u18 18) u34 34) u82 82) u89 89),Z2762,Z2762⟩,Z3847⟩,⟨⟨(R u119 Z1192 119),(R Z5266 u29 29),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2071 112),(R (R Z6873 u4 4) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7660 u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4094⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4406,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1458 96),(R Z6032 u6 6),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z7309 u18 18) u82 82) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3384⟩,⟨⟨Z618,Z4638,Z618,Z618⟩,⟨(R u96 Z1655 96),(R Z6464 u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),Z7415,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3656⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5063,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1954,(R Z6774 u4 4),Z1954,Z1954⟩,⟨(R u119 Z2827 119),(R (R Z7532 u18 18) u82 82),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3873⟩,⟨⟨(R u96 Z1232 96),Z5508,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2121,(R (R (R Z6956 u6 6) u18 18) u82 82),Z2121,Z2121⟩,⟨Z3054,(R Z7698 u89 89),Z3054,Z3054⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨Z184,Z4230,Z184,Z184⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z5733 u29 29),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2189,(R (R Z7068 u18 18) u82 82),Z2189,Z2189⟩,⟨Z3107,Z7774,Z3107,Z3107⟩⟩,⟨⟨Z405,(R Z4470 u29 29),Z405,Z405⟩,⟨(R u96 Z1557 96),Z6152,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7332 u85 85) u89 89),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3446⟩,⟨⟨Z668,Z4714,Z668,Z668⟩,⟨Z1796,Z6572,Z1796,Z1796⟩,⟨Z2648,(R Z7460 u125 125),Z2648,Z2648⟩,Z3716⟩,⟨⟨Z1034,(R Z5142 u29 29),Z1034,Z1034⟩,⟨Z2014,(R Z6809 u4 4),Z2014,Z2014⟩,⟨(R u113 Z2921 113),(R Z7573 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3994⟩⟩,⟨⟨⟨Z276,Z4296,Z276,Z276⟩,⟨Z1405,Z5759,Z1405,Z1405⟩,⟨Z2229,(R (R Z7092 u18 18) u82 82),Z2229,Z2229⟩,(R Z3206 u125 125)⟩,⟨⟨Z519,(R Z4522 u29 29),Z519,Z519⟩,⟨(R u96 Z1603 96),Z6320,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R Z7359 u34 34),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3515⟩,⟨⟨Z738,Z4762,Z738,Z738⟩,⟨Z1854,Z6656,Z1854,Z1854⟩,⟨(R u49 Z2698 49),(R (R Z7499 u18 18) u82 82),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3771⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5233,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2041 48),(R (R Z6839 u4 4) u34 34),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,Z7605,Z2988,Z2988⟩,Z4056⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4362,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z5871,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),(R (R Z7293 u18 18) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z563 u67 67),Z4578,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1643 96),(R (R Z6384 u18 18) u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7400 u18 18) u82 82) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3614⟩,⟨⟨Z768,Z4982,Z768,Z768⟩,⟨Z1905,(R (R Z6738 u4 4) u34 34),Z1905,Z1905⟩,⟨Z2774,(R (R (R Z7516 u18 18) u82 82) u89 89),Z2774,Z2774⟩,Z3858⟩,⟨⟨Z1201,Z5312,Z1201,Z1201⟩,⟨Z2079,(R (R (R Z6918 u6 6) u18 18) u82 82),Z2079,Z2079⟩,⟨Z3028,(R Z7665 u85 85),Z3028,Z3028⟩,Z4106⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4422,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1515 u89 89) u125 125),(R (R (R Z6048 u6 6) u18 18) u82 82),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2286 112),(R (R Z7313 u18 18) u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3393⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u29 29),Z4654,(R (R (R Z644 u5 5) u9 9) u29 29),(R (R (R Z644 u5 5) u9 9) u29 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6492 u85 85) u125 125),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2483 112),(R (R Z7423 u85 85) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5070,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1962,(R Z6780 u4 4),Z1962,Z1962⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R (R Z7538 u18 18) u82 82) u125 125),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3878⟩,⟨⟨(R u96 Z1241 96),(R Z5587 u29 29),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2133,(R Z6966 u6 6),Z2133,Z2133⟩,⟨Z3078,(R Z7705 u89 89),Z3078,Z3078⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4250,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1362,(R Z5742 u29 29),Z1362,Z1362⟩,⟨Z2209,Z7074,Z2209,Z2209⟩,⟨Z3158,(R Z7796 u125 125),Z3158,Z3158⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4486,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1561 96),(R Z6255 u34 34),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R Z7337 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3460⟩,⟨⟨(R u10 Z677 10),Z4726,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6600 u125 125),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2671,Z7477,Z2671,Z2671⟩,Z3724⟩,⟨⟨(R Z1038 u82 82),(R Z5146 u29 29),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z2018,(R Z6813 u4 4),Z2018,Z2018⟩,⟨Z2946,(R (R Z7578 u34 34) u89 89),Z2946,Z2946⟩,(R Z4008 u29 29)⟩⟩,⟨⟨⟨Z287,Z4310,Z287,Z287⟩,⟨(R Z1409 u89 89),Z5807,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2233,Z7105,Z2233,Z2233⟩,Z3224⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4536 u29 29),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z6351 u18 18) u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),Z7363,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3525⟩,⟨⟨Z742,Z4903,Z742,Z742⟩,⟨Z1860,(R Z6686 u125 125),Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R (R (R Z7503 u18 18) u82 82) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3810⟩,⟨⟨Z1148,(R Z5258 u29 29),Z1148,Z1148⟩,⟨(R u48 Z2048 48),(R (R Z6846 u4 4) u34 34),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2996 u114 114),Z7630,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4070⟩⟩,⟨⟨⟨Z329,(R Z4378 u29 29),Z329,Z329⟩,⟨(R u96 Z1444 96),Z5943,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),(R Z7297 u34 34),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3320⟩,⟨⟨Z599,Z4594,Z599,Z599⟩,⟨(R u96 Z1647 96),(R (R (R Z6400 u18 18) u82 82) u125 125),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2460 48),(R (R Z7404 u18 18) u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3618⟩,⟨⟨Z773,Z4996,Z773,Z773⟩,⟨Z1920,(R Z6764 u4 4),Z1920,Z1920⟩,⟨(R Z2782 u114 114),(R (R (R (R Z7521 u18 18) u82 82) u89 89) u125 125),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3862⟩,⟨⟨(R u32 Z1210 32),Z5417,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6946 u6 6) u18 18) u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3035,(R Z7680 u85 85),Z3035,Z3035⟩,Z4122⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4434,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1519,(R Z6084 u6 6),Z1519,Z1519⟩,⟨Z2303,(R (R (R Z7319 u18 18) u82 82) u125 125),Z2303,Z2303⟩,Z3399⟩,⟨⟨Z650,Z4666,Z650,Z650⟩,⟨Z1749,(R Z6516 u89 89),Z1749,Z1749⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7434 u34 34) u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3672⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5104 u29 29),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1974 u110 110),(R (R (R (R Z6795 u4 4) u18 18) u82 82) u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2840,(R (R Z7543 u18 18) u82 82),Z2840,Z2840⟩,Z3882⟩,⟨⟨(R u96 Z1247 96),Z5618,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u10 Z2140 10),(R (R Z6994 u6 6) u34 34),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨Z3086,(R (R Z7717 u89 89) u125 125),Z3086,Z3086⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z4262,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1375,(R Z5746 u29 29),Z1375,Z1375⟩,⟨Z2218,(R (R Z7082 u18 18) u82 82),Z2218,Z2218⟩,⟨Z3167,(R Z7817 u125 125),Z3167,Z3167⟩⟩,⟨⟨(R u10 (R u2 Z474 2) 10),Z4496,(R u10 (R u2 Z474 2) 10),(R u10 (R u2 Z474 2) 10)⟩,⟨(R u32 Z1579 32),Z6282,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),(R (R Z7343 u34 34) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3465⟩,⟨⟨Z705,Z4734,Z705,Z705⟩,⟨(R (R Z1844 u4 4) u34 34),Z6620,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R (R Z7490 u18 18) u82 82) u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3760⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5189,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u119 Z2022 119),(R (R Z6823 u4 4) u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2965,(R Z7590 u34 34),Z2965,Z2965⟩,Z4022⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4326 u29 29),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1413,Z5816,Z1413,Z1413⟩,⟨Z2237,Z7139,Z2237,Z2237⟩,(R u119 Z3254 119)⟩,⟨⟨Z545,(R Z4550 u29 29),Z545,Z545⟩,⟨(R u32 Z1629 32),(R (R (R Z6360 u18 18) u82 82) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),(R Z7376 u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3543⟩,⟨⟨Z748,Z4911,Z748,Z748⟩,⟨Z1866,(R (R Z6713 u4 4) u6 6),Z1866,Z1866⟩,⟨Z2749,(R (R (R Z7507 u18 18) u82 82) u85 85),Z2749,Z2749⟩,Z3830⟩,⟨⟨(R Z1173 u55 55),(R Z5262 u29 29),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2064 112),(R Z6854 u4 4),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3005,(R (R Z7645 u34 34) u85 85),Z3005,Z3005⟩,(R Z4080 u29 29)⟩⟩,⟨⟨⟨Z336,Z4394,Z336,Z336⟩,⟨(R u96 Z1451 96),(R Z6004 u4 4),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),Z7305,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3335⟩,⟨⟨(R Z613 u74 74),Z4614,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1651 96),Z6420,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2469 48),(R (R Z7409 u18 18) u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3647⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5056,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1946 u6 6) u34 34),(R (R Z6769 u4 4) u34 34),(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨(R u119 Z2816 119),(R (R (R Z7528 u18 18) u34 34) u82 82),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3868⟩,⟨⟨(R u32 Z1218 32),Z5464,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2113,(R (R (R Z6950 u6 6) u18 18) u82 82),Z2113,Z2113⟩,⟨(R Z3047 u115 115),(R (R Z7688 u34 34) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4142⟩⟩,⟨⟨⟨Z383,Z4446,Z383,Z383⟩,⟨(R u32 Z1533 32),(R (R Z6116 u18 18) u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z7323,Z2312,Z2312⟩,Z3432⟩,⟨⟨Z656,Z4678,Z656,Z656⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6548 u34 34),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u113 Z2518 113),(R Z7442 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3683⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5120,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z2001 u55 55),(R (R (R Z6799 u4 4) u18 18) u82 82),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2866,(R (R Z7550 u18 18) u82 82),Z2866,Z2866⟩,Z3886⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z5652,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2165,(R Z7034 u6 6),Z2165,Z2165⟩,⟨Z3093,(R Z7734 u34 34),Z3093,Z3093⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4222,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z5722 u29 29),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2185 u74 74) u110 110),Z7060,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3101,(R (R Z7753 u34 34) u125 125),Z3101,Z3101⟩⟩,⟨⟨Z401,Z4458,Z401,Z401⟩,⟨(R u96 Z1548 96),Z6140,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,Z7329,Z2334,Z2334⟩,Z3439⟩,⟨⟨Z665,Z4706,Z665,Z665⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6564 u34 34),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2645,Z7453,Z2645,Z2645⟩,Z3703⟩,⟨⟨(R (R Z1015 u4 4) u18 18),(R Z5139 u29 29),(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R u119 Z2009 119),(R (R (R (R Z6805 u4 4) u18 18) u82 82) u125 125),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2873 119),(R (R (R Z7566 u18 18) u82 82) u125 125),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4282,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1396,(R Z5751 u29 29),Z1396,Z1396⟩,⟨Z2226,(R (R Z7087 u18 18) u82 82),Z2226,Z2226⟩,Z3184⟩,⟨⟨(R u10 (R u2 Z479 2) 10),(R Z4514 u29 29),(R u10 (R u2 Z479 2) 10),(R u10 (R u2 Z479 2) 10)⟩,⟨(R u96 Z1600 96),(R Z6312 u34 34),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2401,(R (R Z7352 u89 89) u125 125),Z2401,Z2401⟩,Z3506⟩,⟨⟨Z724,Z4758,Z724,Z724⟩,⟨Z1850,Z6648,Z1850,Z1850⟩,⟨(R u49 Z2686 49),(R (R Z7495 u18 18) u82 82),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3765⟩,⟨⟨Z1137,Z5215,Z1137,Z1137⟩,⟨(R u48 Z2035 48),(R (R Z6833 u4 4) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2982,Z7597,Z2982,Z2982⟩,Z4050⟩⟩,⟨⟨⟨Z309,Z4346,Z309,Z309⟩,⟨(R u32 Z1424 32),Z5863,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2242,Z7156,Z2242,Z2242⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z559 u67 67),Z4566,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1637 32),(R (R Z6373 u18 18) u82 82),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2433 112),(R Z7397 u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3561⟩,⟨⟨Z764,(R Z4926 u29 29),Z764,Z764⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6732 u4 4),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2763,(R (R (R Z7513 u18 18) u82 82) u89 89),Z2763,Z2763⟩,Z3852⟩,⟨⟨(R u119 Z1193 119),(R Z5267 u29 29),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2073 112),(R Z6881 u4 4),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7661 u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4096⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4410,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1463,(R (R (R Z6045 u6 6) u18 18) u82 82),Z1463,Z1463⟩,⟨(R u112 Z2280 112),(R (R (R Z7310 u18 18) u34 34) u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3386⟩,⟨⟨Z622,Z4642,Z622,Z622⟩,⟨(R u96 Z1656 96),(R Z6468 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2476 112),Z7416,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3658⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5065,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1956,(R Z6777 u4 4),Z1956,Z1956⟩,⟨(R u119 Z2828 119),(R (R Z7534 u18 18) u82 82),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3874⟩,⟨⟨(R u96 Z1235 96),(R Z5537 u29 29),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2128,(R (R (R Z6957 u6 6) u18 18) u82 82),Z2128,Z2128⟩,⟨Z3073,(R Z7699 u89 89),Z3073,Z3073⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨Z185,Z4236,Z185,Z185⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z5738 u29 29),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2203,(R Z7070 u85 85),Z2203,Z2203⟩,⟨Z3108,(R Z7775 u125 125),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z443 65),Z4474,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1558 96),(R Z6166 u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7333 u34 34) u85 85),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3447⟩,⟨⟨Z669,Z4718,Z669,Z669⟩,⟨(R Z1812 u115 115),Z6580,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7466,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3719⟩,⟨⟨Z1035,(R Z5143 u29 29),Z1035,Z1035⟩,⟨(R u119 Z2015 119),(R Z6810 u4 4),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2927 113),(R Z7575 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3998⟩⟩,⟨⟨⟨Z277,Z4298,Z277,Z277⟩,⟨Z1406,Z5784,Z1406,Z1406⟩,⟨Z2230,(R (R Z7093 u18 18) u82 82),Z2230,Z2230⟩,(R (R Z3207 u110 110) u125 125)⟩,⟨⟨Z522,(R Z4526 u29 29),Z522,Z522⟩,⟨(R u96 Z1604 96),Z6324,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R Z7360 u34 34),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3521⟩,⟨⟨Z739,Z4763,Z739,Z739⟩,⟨Z1857,Z6664,Z1857,Z1857⟩,⟨(R u49 Z2699 49),(R (R (R Z7500 u18 18) u82 82) u125 125),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3773⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z5236 u29 29),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2044 48),(R (R Z6841 u4 4) u34 34),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2991,(R Z7611 u125 125),Z2991,Z2991⟩,Z4058⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4366,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1431 32),Z5872,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),Z7294,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z564 u67 67),Z4582,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1644 96),(R (R Z6393 u18 18) u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7401 u18 18) u34 34) u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3615⟩,⟨⟨Z769,Z4984,Z769,Z769⟩,⟨Z1911,(R Z6739 u4 4),Z1911,Z1911⟩,⟨Z2775,(R (R (R Z7517 u18 18) u82 82) u89 89),Z2775,Z2775⟩,Z3859⟩,⟨⟨(R u32 Z1203 32),(R Z5368 u29 29),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2083,(R Z6927 u6 6),Z2083,Z2083⟩,⟨Z3029,(R (R Z7666 u85 85) u125 125),Z3029,Z3029⟩,Z4110⟩⟩,⟨⟨⟨Z353,Z4424,Z353,Z353⟩,⟨(R (R Z1516 u85 85) u125 125),(R (R Z6062 u6 6) u34 34),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u112 Z2287 112),(R (R Z7315 u18 18) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3394⟩,⟨⟨Z645,Z4656,Z645,Z645⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6493 u34 34) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2484 112),(R Z7426 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3666⟩,⟨⟨Z936,Z5072,Z936,Z936⟩,⟨Z1969,(R (R Z6782 u4 4) u89 89),Z1969,Z1969⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7539 u18 18) u82 82),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3879⟩,⟨⟨(R u96 Z1242 96),Z5591,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2134,(R (R (R Z6972 u6 6) u34 34) u85 85),Z2134,Z2134⟩,⟨Z3080,(R Z7710 u89 89),Z3080,Z3080⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4254,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1371,(R Z5743 u29 29),Z1371,Z1371⟩,⟨Z2212,Z7075,Z2212,Z2212⟩,⟨Z3163,Z7801,Z3163,Z3163⟩⟩,⟨⟨(R u10 Z471 10),Z4490,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1572,Z6257,Z1572,Z1572⟩,⟨(R u48 Z2350 48),(R Z7340 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3462⟩,⟨⟨(R u10 Z678 10),Z4730,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1818,Z6604,Z1818,Z1818⟩,⟨Z2672,(R Z7482 u125 125),Z2672,Z2672⟩,Z3756⟩,⟨⟨(R Z1039 u82 82),(R Z5147 u29 29),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u119 Z2019 119),(R Z6816 u4 4),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2958,(R Z7579 u89 89),Z2958,Z2958⟩,Z4010⟩⟩,⟨⟨⟨Z288,Z4314,Z288,Z288⟩,⟨(R Z1410 u89 89),Z5811,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2234,(R (R Z7118 u34 34) u89 89),Z2234,Z2234⟩,Z3234⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4538 u29 29),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),(R (R Z6352 u18 18) u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),Z7368,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3533⟩,⟨⟨Z745,Z4904,Z745,Z745⟩,⟨Z1863,(R Z6688 u125 125),Z1863,Z1863⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R (R Z7504 u18 18) u82 82) u85 85),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3823⟩,⟨⟨Z1149,(R Z5259 u29 29),Z1149,Z1149⟩,⟨(R u48 Z2050 48),(R Z6850 u4 4),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2997 u114 114),(R (R (R Z7633 u34 34) u85 85) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4072⟩⟩,⟨⟨⟨Z330,Z4382,Z330,Z330⟩,⟨(R u96 Z1445 96),(R Z5951 u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z7298,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3322⟩,⟨⟨Z600,Z4598,Z600,Z600⟩,⟨(R u96 Z1648 96),(R Z6409 u34 34),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),(R (R Z7405 u18 18) u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3619⟩,⟨⟨Z774,(R Z5005 u29 29),Z774,Z774⟩,⟨Z1922,(R (R (R Z6765 u4 4) u18 18) u82 82),Z1922,Z1922⟩,⟨(R Z2783 u114 114),(R (R (R Z7522 u18 18) u34 34) u82 82),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3863⟩,⟨⟨(R u32 Z1212 32),(R Z5432 u29 29),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R (R Z6947 u6 6) u18 18) u82 82) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3037,(R (R Z7681 u85 85) u125 125),Z3037,Z3037⟩,Z4124⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4438,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1530 32),(R (R Z6098 u6 6) u125 125),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2304,(R Z7320 u85 85),Z2304,Z2304⟩,Z3424⟩,⟨⟨Z651,Z4670,Z651,Z651⟩,⟨(R Z1759 u114 114),(R (R Z6532 u89 89) u125 125),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u113 Z2515 113),(R Z7435 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3675⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5116 u29 29),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1976 u110 110),(R (R (R (R Z6796 u4 4) u18 18) u34 34) u82 82),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2861 u55 55),(R (R Z7544 u18 18) u82 82),(R Z2861 u55 55),(R Z2861 u55 55)⟩,Z3883⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u29 29),Z5632,(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨(R u10 Z2143 10),(R (R Z6996 u6 6) u34 34),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3087,(R Z7730 u89 89),Z3087,Z3087⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z4266,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,(R Z5747 u29 29),Z1376,Z1376⟩,⟨Z2219,(R (R (R Z7083 u18 18) u82 82) u85 85),Z2219,Z2219⟩,⟨Z3176,(R Z7832 u125 125),Z3176,Z3176⟩⟩,⟨⟨(R u10 Z475 10),Z4498,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1580 32),Z6288,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R Z7344 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3467⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4740 u29 29),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1845,Z6624,Z1845,Z1845⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R Z7491 u18 18) u34 34) u82 82),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3761⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u29 29),Z5192,(R (R (R Z1067 u5 5) u17 17) u29 29),(R (R (R Z1067 u5 5) u17 17) u29 29)⟩,⟨(R u119 Z2023 119),(R (R Z6824 u4 4) u85 85),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7592 u34 34),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4026⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4330,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1414 32),Z5837,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2238,Z7143,Z2238,Z2238⟩,(R u119 Z3255 119)⟩,⟨⟨Z548,Z4554,Z548,Z548⟩,⟨(R u32 Z1630 32),(R (R (R Z6362 u18 18) u34 34) u82 82),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2429 112),Z7381,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3555⟩,⟨⟨Z749,Z4912,Z749,Z749⟩,⟨Z1869,(R (R (R (R Z6717 u4 4) u6 6) u18 18) u82 82),Z1869,Z1869⟩,⟨Z2750,(R (R (R Z7509 u18 18) u82 82) u85 85),Z2750,Z2750⟩,Z3831⟩,⟨⟨Z1180,(R Z5263 u29 29),Z1180,Z1180⟩,⟨(R u112 Z2065 112),(R Z6857 u4 4),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,(R (R (R Z7651 u34 34) u85 85) u125 125),Z3006,Z3006⟩,Z4082⟩⟩,⟨⟨⟨Z340,Z4398,Z340,Z340⟩,⟨(R u96 Z1452 96),(R Z6008 u4 4),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R Z7306 u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3337⟩,⟨⟨(R Z614 u74 74),Z4626,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1652 96),Z6429,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z7410 u18 18) u82 82) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3649⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5057,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1948 u6 6),(R Z6770 u4 4),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u119 Z2821 119),(R (R (R Z7529 u18 18) u34 34) u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3869⟩,⟨⟨(R u32 Z1219 32),Z5480,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2115,(R (R (R Z6951 u6 6) u18 18) u82 82),Z2115,Z2115⟩,⟨(R Z3049 u115 115),(R (R Z7689 u34 34) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,(R Z4146 u29 29)⟩⟩,⟨⟨⟨Z385,Z4448,Z385,Z385⟩,⟨(R u32 Z1534 32),(R Z6124 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z7324,Z2313,Z2313⟩,Z3433⟩,⟨⟨Z657,Z4682,Z657,Z657⟩,⟨Z1765,(R Z6552 u34 34),Z1765,Z1765⟩,⟨(R u113 Z2519 113),(R Z7445 u34 34),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3684⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5121,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z2002 u55 55),(R (R (R Z6800 u4 4) u18 18) u82 82),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2867 119),(R (R (R Z7551 u18 18) u82 82) u125 125),(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z3974⟩,⟨⟨Z1307,(R Z5658 u29 29),Z1307,Z1307⟩,⟨Z2170,Z7053,Z2170,Z2170⟩,⟨Z3094,(R Z7741 u34 34),Z3094,Z3094⟩,(R Z4210 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29368 ok29368)
