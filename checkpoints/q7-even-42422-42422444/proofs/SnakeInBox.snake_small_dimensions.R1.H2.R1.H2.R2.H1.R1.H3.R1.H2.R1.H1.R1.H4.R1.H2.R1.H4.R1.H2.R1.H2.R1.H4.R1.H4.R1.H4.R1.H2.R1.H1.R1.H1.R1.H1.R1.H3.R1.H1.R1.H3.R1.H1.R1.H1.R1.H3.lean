import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37719 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3260743) (lf 1126008766681628692) (lf 1204363)) (node (lf 61026049777679) (lf 7895918118056491204636) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 9371909859828724056118) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 16778535034) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394321764490) (lf 3277175) (lf 127553684439066) (lf 927828394321764490)) (node (lf 1107989974220062870) (lf 6715371534432717832222) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 981902380672499858) (lf 9372026965513663807564) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 141303753916526) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 963886881576763476) (lf 108864805060676) (lf 32437673631771)) (node (lf 4228243487) (lf 7822203205952626606120) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 1157554856002420748) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 891789699415851020) (lf 2072701) (lf 2072701))) (node (node (lf 8191075032088930599054) (lf 8043483061248158040088) (lf 9002956971651933814852) (lf 8191075032088930599054)) (node (lf 963883583378350274) (lf 7822239238048180518958) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587295) (lf 10805788698) (lf 17114587295) (lf 17114587295)) (node (lf 3293461) (lf 945833994456023054) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597722763) (lf 3359055) (lf 1108019656671526932) (lf 9597722763)) (node (lf 3288670225) (lf 7822203199355556839452) (lf 3288670225) (lf 3288670225)) (node (lf 100948774286038799349235726) (lf 8855364999165921312826) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091597) (lf 107762944950340) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403111059) (lf 3375485) (lf 111061815083046) (lf 10403111059)) (node (lf 12416622745) (lf 8043564129339985739806) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 9372026966613175435342) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 747674506507747340) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102815008776331) (lf 5829873768000938803216) (lf 137452242026566) (lf 102815008776331)) (node (lf 499769) (lf 7896107275837910876200) (lf 499769) (lf 499769)) (node (lf 50033349713947) (lf 1157559254183215118) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609204256956) (lf 6124994650483552600078) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1474728) (lf 7895963151853741735960) (lf 1107994367904038982) (lf 1474728)) (node (lf 14027399367) (lf 7600977388355065577518) (lf 14027399367) (lf 14027399367)) (node (lf 1777825) (lf 11140382753) (lf 1777825) (lf 1777825)) (node (lf 3391773) (lf 82470754238484) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112709673787531) (lf 3440993) (lf 10067230742) (lf 112709673787531)) (node (lf 1482805) (lf 7822257242551085383708) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 9372062984415078187066) (lf 7583965263) (lf 7583965263)) (node (lf 13503521126143666798638) (lf 1107994370789785670) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 47830836387863) (lf 878301992559493136) (lf 882796793812254758) (lf 47830836387863)) (node (lf 137451705696443) (lf 8855274911780210950174) (lf 137451705696443) (lf 137451705696443)) (node (lf 65427317907479) (lf 9150666044325327929434) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445950812216) (lf 9076473701182937939980) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237020685) (lf 6715398548333900709904) (lf 134155988795496) (lf 51129237020685)) (node (lf 1515681) (lf 9150566937645734903848) (lf 1515681) (lf 1515681)) (node (lf 1126021967331803290) (lf 115459526115348) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153061708849987774) (lf 7748380186566983991310) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1384489) (lf 9371765728147973521432) (lf 1384489) (lf 1384489)) (node (lf 1486246157188956235) (lf 9371909855430677545006) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1908841) (lf 1157562554328760358) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 1062940778772611092) (lf 3457321) (lf 3457321)))) (node (node (node (lf 43433863553039) (lf 3244397) (lf 9076861016248450646038) (lf 43433863553039)) (node (lf 65424633258023) (lf 9298086840443081441308) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027399313) (lf 9298140907827865796680) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 141301337931858) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782210711) (lf 1135014319756378152) (lf 9076843010646034153510) (lf 118209782210711)) (node (lf 12685107357) (lf 8043735266125826129950) (lf 12685107357) (lf 12685107357)) (node (lf 135804116066455) (lf 134151224172660) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827243499579) (lf 127552744914956) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882882575) (lf 9371900831738748370960) (lf 1107993268392067122) (lf 52228882882575)) (node (lf 117111747322053) (lf 8043699245025388494892) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087583) (lf 17248206870) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 909805195020877838) (lf 3482023) (lf 3482023))) (node (node (lf 59926672416781) (lf 9371927857734559154200) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 9372026952319524274228) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803241) (lf 17248698450) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 107756703334420) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 172045) (lf 3424585) (lf 1107996566926999572) (lf 172045)) (node (lf 105015105872015) (lf 9297870667660967264284) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062963875027697804) (lf 9298276005921082507318) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68727060930667) (lf 141302814277682) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187857) (lf 3408249) (lf 135250265948186) (lf 1187857)) (node (lf 8120639543) (lf 8043537107742221467678) (lf 8120639543) (lf 8120639543)) (node (lf 51132995624981) (lf 8855392031758801862734) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826975031351) (lf 1157562559563251828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1270064574955225115) (lf 1135039060579942512) (lf 129755526299716) (lf 1270064574955225115)) (node (lf 12819325103) (lf 9297942731852075089960) (lf 12819325103) (lf 12819325103)) (node (lf 16711885013) (lf 1157560353560641548) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366109) (lf 675618010907705358) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1318945) (lf 6198817661073102192664) (lf 8707773038774536716358) (lf 1318945)) (node (lf 1646665) (lf 7600896323561772761134) (lf 1646665) (lf 1646665)) (node (lf 761937) (lf 891801247240732698) (lf 761937) (lf 761937)) (node (lf 3293463) (lf 1107963581578461198) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13624270987) (lf 3277139) (lf 7231817313704694988822) (lf 13624270987)) (node (lf 11879702673) (lf 6862999529118679597084) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 8855392020763685584954) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135039063399416012) (lf 1157560357318737988) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1946361877) (lf 3473789) (lf 11140972582) (lf 1946361877)) (node (lf 16711622809) (lf 7822230222052832739358) (lf 16711622809) (lf 16711622809)) (node (lf 134154714497220) (lf 9371909876321398472788) (lf 134154714497220) (lf 134154714497220)) (node (lf 1144050661371592886) (lf 909804095509004300) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 6862900449933387776138) (lf 7379400270195359711248) (lf 13556891722) (lf 6862900449933387776138)) (node (lf 1056817) (lf 7822347321140702724136) (lf 1056817) (lf 1056817)) (node (lf 122610245066955) (lf 91270269943828) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243728959) (lf 675618016813301774) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1324087980348211239) (lf 9371720692151699734552) (lf 1062960570116702282) (lf 1324087980348211239)) (node (lf 14027399365) (lf 7896134300734210031662) (lf 14027399365) (lf 14027399365)) (node (lf 2900074) (lf 891803996489564198) (lf 2900074) (lf 2900074)) (node (lf 3359007) (lf 747682203089190932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 95118293082253) (lf 3539297) (lf 7305793441184017317910) (lf 95118293082253)) (node (lf 11363716799950966136882) (lf 9150422815860589019164) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436448785) (lf 9298077857433082495048) (lf 5436448785) (lf 5436448785)) (node (lf 62129722695729) (lf 945866983227408458) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1252047977422454807) (lf 900827138058944536) (lf 8560181054193896308774) (lf 1252047977422454807)) (node (lf 137451705688218) (lf 7600959365160463040542) (lf 137451705688218) (lf 137451705688218)) (node (lf 135804250415315) (lf 9372063002007264231514) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 7231871351402665394188) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 87971467575436) (lf 9371729694952907980816) (lf 135255768875116) (lf 87971467575436)) (node (lf 2105505) (lf 9372062974519473537064) (lf 2105505) (lf 2105505)) (node (lf 8389369947) (lf 129753177489428) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 107761669537806) (lf 1056889) (lf 1056889))) (node (node (lf 11879653543) (lf 7896107267041817853976) (lf 11879653543) (lf 11879653543)) (node (lf 113813212455051) (lf 9298239972726016966702) (lf 113813212455051) (lf 113813212455051)) (node (lf 66527500509225) (lf 13153894433) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457325) (lf 1125991174495322132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9961593105864873607183) (lf 3309935) (lf 747682203894595610) (lf 9961593105864873607183)) (node (lf 93696104730989123407855654) (lf 9371900838335818137628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1522266157846528083) (lf 9298276015816687157320) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768820) (lf 141302814326888) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 963870386419859607) (lf 900827140340645946) (lf 9224434977634488516646) (lf 963870386419859607)) (node (lf 16980091061) (lf 9371909846634584522782) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061472918) (lf 1157503178955145228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13946306040904549089338) (lf 135249326424076) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 86441664369572614550798358) (lf 9372062961325334003728) (lf 1107994367903711282) (lf 86441664369572614550798358)) (node (lf 116561924366530) (lf 9371900847131911159852) (lf 116561924366530) (lf 116561924366530)) (node (lf 8523604047) (lf 1044923634303172630) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 1125977980355887118) (lf 3211535) (lf 3211535))) (node (node (lf 11068532865974057410572) (lf 9372062965723380514840) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535388872717) (lf 7527172402059630149686) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465768) (lf 15838576673) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375425) (lf 7382384660) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 13490135185) (lf 3195211) (lf 1062977062656868372) (lf 13490135185)) (node (lf 104465417232526) (lf 9371702679952213475356) (lf 104465417232526) (lf 104465417232526)) (node (lf 61028197556295) (lf 9298059835337991585850) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 141304022384690) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 7453376403172240179226) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 8043555122140730982430) (lf 3825541145) (lf 3825541145)) (node (lf 64327672045637) (lf 9298122896727891165262) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204444672231) (lf 78074720927756) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 102815008792731) (lf 5756068777307456864272) (lf 137452107808836) (lf 102815008792731)) (node (lf 12819292319) (lf 8855256902879259574312) (lf 12819292319) (lf 12819292319)) (node (lf 16711884953) (lf 10805690382) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 78068681179150) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 7822131139562495524888) (lf 9002956972751445442630) (lf 270353)) (node (lf 57729796874311) (lf 9150422825756193669166) (lf 57729796874311) (lf 57729796874311)) (node (lf 1056849) (lf 1157552657918656538) (lf 1056849) (lf 1056849)) (node (lf 3473689) (lf 747680004065902612) (lf 3473689) (lf 3473689)))) (node (node (node (lf 3020038157) (lf 3424597) (lf 7305658333195195957270) (lf 3020038157)) (node (lf 16174686381) (lf 9371756723147742019612) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378728646) (lf 8855419042361449857082) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1135039063399170220) (lf 945864784204152902) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 5704458261) (lf 3383707) (lf 882796790993535014) (lf 5704458261)) (node (lf 67624059232283) (lf 8043600158137004769310) (lf 67624059232283) (lf 67624059232283)) (node (lf 48934106587159) (lf 9372062998708729348180) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 76973196083212) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 9371648630159615164432) (lf 127557442535506) (lf 8043618171440365453450)) (node (lf 1564849) (lf 9371873823335123632168) (lf 1564849) (lf 1564849)) (node (lf 122610245001371) (lf 1056788) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186097745982) (lf 7231817309306648477710) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 100617059377319) (lf 8855220865286147522584) (lf 1126029657402884204) (lf 100617059377319)) (node (lf 15638077641) (lf 9298086850338686091310) (lf 15638077641) (lf 15638077641)) (node (lf 15705358530) (lf 1044926383820439590) (lf 15705358530) (lf 15705358530)) (node (lf 3522847) (lf 1062934181702746132) (lf 3522847) (lf 3522847)))) (node (node (node (lf 774704907479523466) (lf 3260771) (lf 8560181045397803286550) (lf 774704907479523466)) (node (lf 16443220149) (lf 9371846795140289593372) (lf 16443220149) (lf 16443220149)) (node (lf 14027448525) (lf 9150539933640156676168) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279994892218925104) (lf 111061479833674) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 100615582834835) (lf 963877533110681628) (lf 9076689888258703278118) (lf 100615582834835)) (node (lf 8389107771) (lf 8855355976573503766558) (lf 8389107771) (lf 8389107771)) (node (lf 122609976631495) (lf 9372081028500401651824) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812229816) (lf 747674511339733004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302559) (lf 8043618164838932889616) (lf 16778215534) (lf 1302559)) (node (lf 1663171) (lf 9371729710346070769708) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 141303619682324) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 127552879132686) (lf 2105593) (lf 2105593))) (node (node (lf 12416524455) (lf 7896134288639582126104) (lf 12416524455) (lf 12416524455)) (node (lf 120410416439435) (lf 9372080992216517935150) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621361843598065704) (lf 13288128545) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162419) (lf 13556596756) (lf 3162419) (lf 3162419)))) (node (node (node (lf 113809185431691) (lf 3482023) (lf 7748380193164053757978) (lf 113809185431691)) (node (lf 105015642742935) (lf 8855419025868775440412) (lf 105015642742935) (lf 105015642742935)) (node (lf 185823505596499) (lf 9298086866831360507980) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028021) (lf 1157562558757945448) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330573015638421454868) (lf 981891933633462330) (lf 13556596786) (lf 10330573015638421454868)) (node (lf 1564735) (lf 9371927861033094037534) (lf 1564735) (lf 1564735)) (node (lf 5973401625) (lf 10805673996) (lf 5973401625) (lf 5973401625)) (node (lf 140204578791643) (lf 1062926485121548300) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 122606218076311) (lf 6420169582758764707864) (lf 1062964968028782642) (lf 122606218076311)) (node (lf 1468220762757857351) (lf 9371927868729675431980) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070927) (lf 88520753266710) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 9076680867865308987406) (lf 3408145) (lf 3408145))) (node (node (lf 12684992653) (lf 6420178592157042720796) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082885) (lf 9371864823832450269238) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 1319022) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 1044942872669356052) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 13423018128) (lf 3342667) (lf 129749754937364) (lf 13423018128)) (node (lf 3288719377) (lf 9297933718055750565916) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556239) (lf 9150503897146556252218) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057873101) (lf 945863684692525124) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114908697059469) (lf 3244411) (lf 945840591525789722) (lf 114908697059469)) (node (lf 12416639145) (lf 7379481342685233922078) (lf 12416639145) (lf 12416639145)) (node (lf 102762974726248130400632852) (lf 9298140911126400680014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775440055) (lf 8559928838321111941132) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 102814874558603) (lf 7600743184681767469072) (lf 129755660517446) (lf 102814874558603)) (node (lf 17114325151) (lf 8043618178033072422952) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905947) (lf 945844441963970574) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245757) (lf 1044913185855012878) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319057) (lf 9297870665461944008728) (lf 1062958371093446726) (lf 1319057)) (node (lf 114912455614661) (lf 7896107279136445759534) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105567) (lf 141297579835418) (lf 2105567) (lf 2105567)) (node (lf 3277083) (lf 909809593067159572) (lf 3277083) (lf 3277083)))) (node (node (node (lf 3020136461) (lf 3359067) (lf 111060741341206) (lf 3020136461)) (node (lf 32439284441139) (lf 9297978754052024352796) (lf 32439284441139) (lf 32439284441139)) (node (lf 999913480378695822) (lf 9150666026733141884986) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 62129856700463) (lf 1157554859894734918) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704687637) (lf 3539327) (lf 1125991174495420454) (lf 5704687637)) (node (lf 67623924949019) (lf 7600896314765679738910) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003847) (lf 9372026971011221946454) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 7231799293808627335180) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537051025429) (lf 8043492064049366286352) (lf 135254024044626) (lf 33537051025429)) (node (lf 1548465) (lf 9150548923247225389096) (lf 1548465) (lf 1548465)) (node (lf 138003407790235) (lf 141300398063636) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578693311) (lf 693632415322816526) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 100067236446375) (lf 7822239225953552613400) (lf 100067236446375) (lf 100067236446375)) (node (lf 58829979623499) (lf 9371900848231422787630) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781959) (lf 141298385141798) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 891803990382395412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 918828892453732493) (lf 3211625) (lf 8707809041183276679190) (lf 918828892453732493)) (node (lf 31339772796951) (lf 9298077833243826683932) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432137) (lf 9298122893429356281928) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 1157560357721391178) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 118209782161559) (lf 927848736225869854) (lf 9224281855247157641254) (lf 118209782161559)) (node (lf 8389107757) (lf 8043708244528061857822) (lf 8389107757) (lf 8389107757)) (node (lf 118211661586583) (lf 2105377) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979499) (lf 107761535320076) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 34636696870927) (lf 9371864802941729341456) (lf 891820483057057842) (lf 34636696870927)) (node (lf 5167980613) (lf 8043618180232095678508) (lf 5167980613) (lf 5167980613)) (node (lf 1826911) (lf 1157509776696098838) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 135249460641806) (lf 3285391) (lf 3285391))) (node (node (lf 1515689) (lf 7896161310237346398232) (lf 1515689) (lf 1515689)) (node (lf 8634058123378647646346) (lf 9371864822732938641460) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835915977) (lf 13557309514) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326259) (lf 901140) (lf 3326259) (lf 3326259)))) (node (node (node (lf 113810124955787) (lf 3277173) (lf 107762474844186) (lf 113810124955787)) (node (lf 1107989974287311014) (lf 9298239962830412316700) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410953375891) (lf 8855419052257054507084) (lf 120410953375891) (lf 120410953375891)) (node (lf 138555110105268) (lf 1126029660020228204) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 12416393367) (lf 963882483530252364) (lf 901170) (lf 12416393367)) (node (lf 8523341883) (lf 9298275992726942973982) (lf 8523341883) (lf 8523341883)) (node (lf 8120901705) (lf 1157532865769537548) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663316666) (lf 8707745985290935238668) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 105014031999119) (lf 7379400274593406222360) (lf 9002902928456405270596) (lf 105014031999119)) (node (lf 118211393167559) (lf 9372062976718496792620) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 1125988427595989014) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 9076689875064563744782) (lf 3522833) (lf 3522833))) (node (node (lf 1062952877965025420) (lf 7379409283991684235292) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 112713566560397) (lf 9298086854736732602422) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255299691) (lf 17248977012) (lf 8255299691) (lf 8255299691)) (node (lf 3293509) (lf 1107993268392067092) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 1597579) (lf 3293511) (lf 1062960569982205972) (lf 1597579)) (node (lf 61027123585039) (lf 8043492070646436053020) (lf 61027123585039) (lf 61027123585039)) (node (lf 130305886822541) (lf 9371927874227233570870) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250187) (lf 17249026170) (lf 16846250187) (lf 16846250187))) (node (node (lf 927837190414786698) (lf 3309943) (lf 129752707727386) (lf 927837190414786698)) (node (lf 3825655861) (lf 6862945487022662680606) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 9372062994310682837068) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 137449758998638) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50029859676187) (lf 1135023667417153620) (lf 111063828348996) (lf 50029859676187)) (node (lf 8523341871) (lf 7895990182247599030312) (lf 8523341871) (lf 8523341871)) (node (lf 16711885015) (lf 141296640311308) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 9224263826554996965388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191210140627843104918) (lf 8855139800492854706200) (lf 9076743947946906239044) (lf 8191210140627843104918)) (node (lf 1035941177416278210) (lf 7896026214343152943150) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 778333) (lf 17248239642) (lf 778333) (lf 778333)) (node (lf 3162391) (lf 9076743918260092289038) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10403029131) (lf 3162451) (lf 1126034055449444372) (lf 10403029131)) (node (lf 7583703081) (lf 8043564128240474112028) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 9298086856935755857978) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091565) (lf 141300398407748) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161207443) (lf 3391869) (lf 115459861659686) (lf 14161207443)) (node (lf 16711622837) (lf 8855220868584682405918) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771141) (lf 9372062995410194464846) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805189939383) (lf 9395404812) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 120407194820747) (lf 6420169578360718196752) (lf 115462277578826) (lf 120407194820747)) (node (lf 499761) (lf 8043681228427855724584) (lf 499761) (lf 499761)) (node (lf 67626072694811) (lf 1157562552718147598) (lf 67626072694811) (lf 67626072694811)) (node (lf 2089087) (lf 82472901722126) (lf 2089087) (lf 2089087))) (node (node (lf 1474732) (lf 9297915701458217795608) (lf 1126008766681956422) (lf 1474732)) (node (lf 14564270279) (lf 8855355985369596788782) (lf 14564270279) (lf 14564270279)) (node (lf 2105553) (lf 11141390374) (lf 2105553) (lf 2105553)) (node (lf 3440925) (lf 1098960780235292692) (lf 3440925) (lf 3440925)))) (node (node (node (lf 95118293049483) (lf 3473761) (lf 134150485868566) (lf 95118293049483)) (node (lf 64325255864371) (lf 7896044218846057807900) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465169) (lf 9372080998813587701818) (lf 5436465169) (lf 5436465169)) (node (lf 13503584176538449985582) (lf 1157560357452955718) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 47832447000599) (lf 954870333050617872) (lf 9002893904764476096550) (lf 47832447000599)) (node (lf 1126004373065261210) (lf 9150422816960100646942) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426780905495) (lf 9298239996915272777818) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445145505848) (lf 84671790792716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280084) (lf 7822203192758487072784) (lf 135255500439656) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 9298140890235679752232) (lf 2105529) (lf 2105529)) (node (lf 1126020317460381850) (lf 141301337702420) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105473) (lf 747675610851360782) (lf 2105473) (lf 2105473))) (node (node (lf 57727649128487) (lf 7822257240352062128152) (lf 57727649128487) (lf 57727649128487)) (node (lf 1486246157188972619) (lf 9298140893534214635566) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 66528037642313) (lf 409633) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506473) (lf 91266847391764) (lf 3506473) (lf 3506473)))) (node (node (node (lf 43433863667727) (lf 3211631) (lf 9224434968838395494422) (lf 43433863667727)) (node (lf 65424633258007) (lf 9371873816738053865500) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948497) (lf 9371927884122838220872) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 1157560358258262098) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 819742003801809042) (lf 1135014320159031342) (lf 9224416963235979001894) (lf 819742003801809042)) (node (lf 16980091067) (lf 9371900839435329765406) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061571270) (lf 141303753916449) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946306041455445885018) (lf 129751768203276) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 52231030431767) (lf 9150666003643397701648) (lf 909835981346619442) (lf 52231030431767)) (node (lf 954875284611965122) (lf 9371864818334892130348) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376054863) (lf 141297310908438) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 1062927584633176078) (lf 3514795) (lf 3514795))) (node (node (lf 59927477723149) (lf 9150666008041444212760) (lf 59927477723149) (lf 59927477723149)) (node (lf 42336231399437) (lf 9372080995515052818484) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 15570108449) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506487) (lf 111055640870932) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 565261) (lf 3457353) (lf 1126010965704917012) (lf 565261)) (node (lf 855780697969049742) (lf 9371657643955939688476) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062963875027648652) (lf 9372062982216054931510) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 68727060930637) (lf 141303082745906) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854093) (lf 3424633) (lf 137449289236506) (lf 26939175854093)) (node (lf 3825639465) (lf 9297915704756752678942) (lf 3825639465) (lf 3825639465)) (node (lf 64327135158341) (lf 8043744299713359953998) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684415537923153974) (lf 1126035157578367094) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1270064576834273307) (lf 1144046259834699888) (lf 13154238532) (lf 1270064576834273307)) (node (lf 12819325087) (lf 7379517376979811090472) (lf 12819325087) (lf 12819325087)) (node (lf 14564368537) (lf 1125988426924900364) (lf 14564368537) (lf 14564368537)) (node (lf 68727329366077) (lf 693632409685622798) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270367) (lf 6420178589958019465240) (lf 909835983762571334) (lf 270367)) (node (lf 44535120453701) (lf 7896044228741662457902) (lf 44535120453701) (lf 44535120453701)) (node (lf 729169) (lf 1157536165243994138) (lf 729169) (lf 729169)) (node (lf 3375385) (lf 1125977980356378638) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13624369291) (lf 3293523) (lf 9076491721079005593622) (lf 13624369291)) (node (lf 16174686383) (lf 7822230220953321111580) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 8043744288718243676218) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399415980) (lf 1157562556342026308) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 29139004497941) (lf 3506557) (lf 134151559610406) (lf 29139004497941)) (node (lf 1531963) (lf 8043591150937750011934) (lf 1531963) (lf 1531963)) (node (lf 134154915848388) (lf 9371927890719907987540) (lf 134154915848388) (lf 134154915848388)) (node (lf 1117028512710705334) (lf 945832893064839180) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8043492070650799079562) (lf 7600761199080276983824) (lf 134153975529546) (lf 8043492070650799079562)) (node (lf 96718788214909369626001440) (lf 7896134297435675148328) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356819) (lf 141298384551956) (lf 138003676356819) (lf 138003676356819)) (node (lf 69826975227999) (lf 9076473702282449567758) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 161631296618535) (lf 7600842268271616311320) (lf 9224434997425697816650) (lf 161631296618535)) (node (lf 128107668906181) (lf 8043708253324154880046) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925351) (lf 1157533967026012198) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 10334978068) (lf 3408159) (lf 3408159)))) (node (node (node (lf 112710479126669) (lf 3162467) (lf 7748515298953851863062) (lf 112710479126669)) (node (lf 93091568025198314593337364) (lf 9297996768450533867548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965257) (lf 9371864833728054919240) (lf 7583965257) (lf 7583965257)) (node (lf 62129722499121) (lf 1157540566511796298) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1252047979033067543) (lf 1135014318682636312) (lf 8707755006783841157158) (lf 1252047979033067543)) (node (lf 4094124085) (lf 8043681222930297585694) (lf 4094124085) (lf 4094124085)) (node (lf 119311441748119) (lf 9372081016405773746266) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456441) (lf 7305658327697637818380) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103364831715482) (lf 7822230214356251344912) (lf 137454792163436) (lf 103364831715482)) (node (lf 9445588753034933305504) (lf 9372080988917983051816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869853) (lf 141303082745876) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 108861181181966) (lf 1056881) (lf 1056881))) (node (node (lf 12416524455) (lf 8855355973274968883224) (lf 12416524455) (lf 12416524455)) (node (lf 129207314784459) (lf 9372026949020989390894) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621361844068098120) (lf 13154656324) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506477) (lf 409620) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1216014783430770703) (lf 3408241) (lf 7231871359099246788634) (lf 1216014783430770703)) (node (lf 93696104730989123407757334) (lf 8043744272225569259548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1522266157846528083) (lf 9372062992111659581512) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675405039931916340) (lf 1157559260223012968) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 963870386419851410) (lf 918841538850160698) (lf 1125991174495911974) (lf 963870386419851410)) (node (lf 12684992669) (lf 8855419026968287068190) (lf 12684992669) (lf 12684992669)) (node (lf 5973401685) (lf 1157509776025010188) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140459) (lf 137448349712396) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86441664369572614550798350) (lf 9372080975723843518480) (lf 945866977925742642) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 1157552657650221078) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 7305793436785970806798) (lf 3244303) (lf 3244303))) (node (node (lf 11879686285) (lf 9372080980121890029592) (lf 11879686285) (lf 11879686285)) (node (lf 59928551661581) (lf 8855337975369133785142) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110232232) (lf 15839010924) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3408193) (lf 135247849472020) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 13490266257) (lf 3244363) (lf 127550731649044) (lf 13490266257)) (node (lf 855780697969049742) (lf 6862963500321660567580) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 9371846811632964010042) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314408012) (lf 891820489163980868) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10035389090458612408334) (lf 3539321) (lf 7748524308352129875994) (lf 10035389090458612408334)) (node (lf 8120639529) (lf 9371720695450234617886) (lf 8120639529) (lf 8120639529)) (node (lf 51132995510293) (lf 9371909873022863589454) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204444672215) (lf 639588116256112652) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407194837147) (lf 5829855753602429288464) (lf 111063962566726) (lf 120407194837147)) (node (lf 17114325175) (lf 9150404808059149271080) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 17248141326) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 882783596853755918) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319071) (lf 7895918115857467949080) (lf 9076743949046417866822) (lf 1319071)) (node (lf 57730333745223) (lf 9297996778346138517550) (lf 57730333745223) (lf 57730333745223)) (node (lf 106390194915959185433296928) (lf 1062938033081122842) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490073) (lf 10066509844) (lf 3490073) (lf 3490073)))) (node (node (node (lf 24740957921293) (lf 3539285) (lf 10066739222) (lf 24740957921293)) (node (lf 11879653521) (lf 6863008536317934354460) (lf 11879653521) (lf 11879653521)) (node (lf 8191291231262545068174) (lf 9150566947541339553850) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574827) (lf 1044943976006484038) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801155093) (lf 3408255) (lf 891803990382493734) (lf 46732801155093)) (node (lf 34638576115739) (lf 9371765731446508404766) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641470535) (lf 9372081013107238862932) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440393833) (lf 1098955282677137420) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8043618172539877081226) (lf 6862900443329807499280) (lf 129756465823826) (lf 8043618172539877081226)) (node (lf 1564833) (lf 7896161319033439420456) (lf 1564833) (lf 1564833)) (node (lf 138003407855819) (lf 2105364) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711701987074490430) (lf 7305604285601620901902) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 127005338443943) (lf 7527082313574408159256) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262142083443769540) (lf 9371873826633658515502) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 1157552658723962918) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 1125984577425457172) (lf 3211559) (lf 3211559)))) (node (node (node (lf 918820095555379338) (lf 3309923) (lf 8707754997987748134934) (lf 918820095555379338)) (node (lf 134153036562613) (lf 7822338307344378200092) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027448521) (lf 8043744296414825070664) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856721) (lf 141300801060938) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118207768879251) (lf 981891931620196380) (lf 9224263840848648126502) (lf 118207768879251)) (node (lf 4094074909) (lf 9298077834343338311710) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068499) (lf 9372081032898448162936) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302006923448) (lf 9002758782482003574796) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 17044242358287) (lf 9371783738148436525072) (lf 135256305746036) (lf 17044242358287)) (node (lf 1728707) (lf 7822230229749414133804) (lf 1728707) (lf 1728707)) (node (lf 8389369933) (lf 141303753916436) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 129751902421006) (lf 2105585) (lf 2105585))) (node (node (lf 15637749927) (lf 8855364980474223640600) (lf 15637749927) (lf 15637749927)) (node (lf 8634058124478226456770) (lf 9371765743541136310324) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136905372803303) (lf 13288874054) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195187) (lf 14093533204) (lf 3195187) (lf 3195187)))) (node (node (node (lf 113810124972175) (lf 3506545) (lf 8560036932408750424090) (lf 113810124972175)) (node (lf 135802505322647) (lf 9150566931048665137180) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410953392339) (lf 9298113888429124780108) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 141303082762348) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252200188107210772) (lf 1135014320964337722) (lf 14093533234) (lf 84628054252200188107210772)) (node (lf 4228341815) (lf 9150666011339979096094) (lf 4228341815) (lf 4228341815)) (node (lf 5973385289) (lf 17248124940) (lf 5973385289) (lf 5973385289)) (node (lf 138004481663163) (lf 76973196328972) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 105014032031887) (lf 6641530511643681980440) (lf 129749754937394) (lf 105014032031887)) (node (lf 179225630408775) (lf 9150666019036560490540) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587355) (lf 1098966829831716886) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 9224254820455253835790) (lf 3440913) (lf 3440913))) (node (node (lf 15906349229) (lf 6641539521041959993372) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323595) (lf 7822347328837284118582) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 2105454) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 1062957271447273492) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 13423149200) (lf 3391821) (lf 1126029657402867732) (lf 13423149200)) (node (lf 7583703087) (lf 9371720694350722990108) (lf 7583703087) (lf 7583703087)) (node (lf 52232104501263) (lf 9298077849736501100602) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057873069) (lf 1157540566109143108) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11879456911) (lf 3277179) (lf 11140481062) (lf 11879456911)) (node (lf 12416639129) (lf 7600842271570151194654) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400518164) (lf 9371927887421373104206) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775308983) (lf 9076437672385918910476) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407060603019) (lf 7822104113566684741648) (lf 13288456262) (lf 120407060603019)) (node (lf 9371806279240076607646) (lf 9297996775047603634216) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 52232909840411) (lf 1157552657113350158) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067180221) (lf 1062927584632930318) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12148121769) (lf 9371657641756916432920) (lf 9076861042636729712710) (lf 12148121769)) (node (lf 119310502125765) (lf 8855337970971087274030) (lf 119310502125765) (lf 119310502125765)) (node (lf 1826977) (lf 1098966830100152346) (lf 1826977) (lf 1826977)) (node (lf 3293467) (lf 945838390622994452) (lf 3293467) (lf 3293467)))) (node (node (node (lf 5167620109) (lf 3318163) (lf 115458787917846) (lf 5167620109)) (node (lf 168228903354419) (lf 9371765730346996776988) (lf 168228903354419) (lf 168228903354419)) (node (lf 999912930287337614) (lf 9298239979323086733370) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69826438094895) (lf 108862456578118) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10182981059645553180693) (lf 878285499884830736) (lf 7305793449980110340134) (lf 10182981059645553180693)) (node (lf 138001394393243) (lf 7822257243650597011486) (lf 138001394393243) (lf 138001394393243)) (node (lf 47834326425623) (lf 9298276023513268551766) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 7748308127873434304524) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51129237069845) (lf 9371657637358869921808) (lf 137453047332946) (lf 51129237069845)) (node (lf 1548449) (lf 9298122875837170237480) (lf 1548449) (lf 1548449)) (node (lf 1126021967331868874) (lf 108862456250388) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140204310257855) (lf 9076491716680959082510) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 126455515512999) (lf 7896026202248525037592) (lf 126455515512999) (lf 126455515512999)) (node (lf 12175328519692063703115) (lf 8855401021365870575662) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16577781927) (lf 1157559255793827878) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 909818389160312852) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1171471) (lf 3309929) (lf 9002956946363166375958) (lf 1171471)) (node (lf 65424767508531) (lf 9371864809538799108124) (lf 65424767508531) (lf 65424767508531)) (node (lf 16174948557) (lf 9371909869724328706120) (lf 16174948557) (lf 16174948557)) (node (lf 9445818463007429755056) (lf 1157562556744679498) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 100615985488019) (lf 963877533244899358) (lf 945847188595556390) (lf 100615985488019)) (node (lf 8389107741) (lf 8855364983772758523934) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164759) (lf 141300398063649) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979483) (lf 108861046964236) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915343) (lf 7822347307946563190800) (lf 909834881834975282) (lf 52228882915343)) (node (lf 5704851525) (lf 7527172396562072010796) (lf 5704851525) (lf 5704851525)) (node (lf 6376087639) (lf 1157516373765963798) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 137448483930126) (lf 3350935) (lf 3350935))) (node (node (lf 15637881001) (lf 9371900836136794882072) (lf 15637881001) (lf 15637881001)) (node (lf 8634058124478159274122) (lf 8855364995867386429492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835915945) (lf 17248632906) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391797) (lf 16375513108) (lf 3391797) (lf 3391797)))) (node (node (node (lf 113811198697611) (lf 3309941) (lf 108861986488346) (lf 113811198697611)) (node (lf 1107989974287310998) (lf 9372026939125384740892) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 981902380739748034) (lf 9298140910026889052236) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136355885252788) (lf 1157562559026380908) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 14563877015) (lf 1135019269370642508) (lf 16375513138) (lf 14563877015)) (node (lf 4228309039) (lf 9372080983420424912926) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 891801246301208588) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034554964132026) (lf 882782500161093644) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218043535) (lf 7600761203478323494936) (lf 9076689904751377694788) (lf 122606218043535)) (node (lf 127007486189767) (lf 9372080991117006307372) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038111) (lf 1157562553255018518) (lf 14967038111) (lf 14967038111)) (node (lf 3178773) (lf 9224263827654508593166) (lf 3178773) (lf 3178773))) (node (node (lf 1433647) (lf 7526983236581629083676) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 9371873831031705026614) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960523) (lf 16509747233) (lf 7449960523) (lf 7449960523)) (node (lf 3162439) (lf 945864778902454292) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 1597587) (lf 3342663) (lf 111058056986644) (lf 1597587)) (node (lf 91277957943850287122137102) (lf 8855148809891132719132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062963875027697860) (lf 9150666024534118629430) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 137454793089226) (lf 107756703334433) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 927837191354318991) (lf 3342711) (lf 10335666202) (lf 927837191354318991)) (node (lf 3825655849) (lf 7822176178857304195102) (lf 3825655849) (lf 3825655849)) (node (lf 48933972369477) (lf 9372081008709192351820) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827109511223) (lf 141304022384750) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738724379) (lf 1135024766928781398) (lf 115461874925636) (lf 50031738724379)) (node (lf 8523341855) (lf 8855220874082240544808) (lf 8523341855) (lf 8523341855)) (node (lf 14564384921) (lf 1098966829160628236) (lf 14564384921) (lf 14564384921)) (node (lf 68727732019293) (lf 9076707888363561631756) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140627843104910) (lf 9150287705672744402968) (lf 1107993268392411204) (lf 8191210140627843104910)) (node (lf 1035945575462789314) (lf 9150404811357684154414) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 778329) (lf 882794047985975322) (lf 778329) (lf 778329)) (node (lf 3211543) (lf 9224317870850037137422) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13624254603) (lf 3195219) (lf 1126035154961088532) (lf 13624254603)) (node (lf 7583703057) (lf 9297942725255005323292) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 9371873833230728282170) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 1098986072023400516) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161240211) (lf 3416479) (lf 127554489745446) (lf 14161240211)) (node (lf 12416524441) (lf 9371729702649489375262) (lf 12416524441) (lf 12416524441)) (node (lf 118761551708356) (lf 9372081009808703979598) (lf 118761551708356) (lf 118761551708356)) (node (lf 1144050661371723990) (lf 76969169551372) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 120409073901723) (lf 6641530507245635469328) (lf 127556905664586) (lf 120409073901723)) (node (lf 466993) (lf 9371846801737359360040) (lf 466993) (lf 466993)) (node (lf 67626072629275) (lf 88521021014036) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243729007) (lf 7231799294908138962958) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1368103) (lf 9371702677753190219800) (lf 9224471024023693590598) (lf 1368103)) (node (lf 15638012103) (lf 9371864819434403758126) (lf 15638012103) (lf 15638012103)) (node (lf 1712289) (lf 17248337958) (lf 1712289) (lf 1712289)) (node (lf 3473693) (lf 1107967979624251412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112710479093899) (lf 3490145) (lf 135249997512726) (lf 112710479093899)) (node (lf 64325524299827) (lf 8043618171436002656284) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448841) (lf 8855355999663247949896) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 1126008769299300422) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 963877532305375248) (lf 9076680881059448520742) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 9297996769550045495326) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 103367511432038939215052822) (lf 9372026973210245202010) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955257345633878072) (lf 91268860657676) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280076) (lf 7895990169053459496976) (lf 15838593132) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 9371927866530652176424) (lf 1450145) (lf 1450145)) (node (lf 6241869909) (lf 127554154201108) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 9076545759876487626766) (lf 1056895) (lf 1056895))) (node (node (lf 10920940896786848227366) (lf 8043618169236979400728) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 120410416455883) (lf 9371927869829187059758) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 1318962) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522857) (lf 1098969576328445972) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1216014782356914191) (lf 3244399) (lf 9224480004834669281302) (lf 1216014782356914191)) (node (lf 65425170161687) (lf 8043735265026314502172) (lf 65425170161687) (lf 65425170161687)) (node (lf 1728595) (lf 9150666034429723279432) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1157562557281550418) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963857191877664914) (lf 1135014320695902262) (lf 1062940778907402278) (lf 963857191877664914)) (node (lf 12685058221) (lf 8043744273325080887326) (lf 12685058221) (lf 12685058221)) (node (lf 8191327264458147414166) (lf 141304022384673) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13946306041455445753914) (lf 9396142092) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 86440483642843358226989070) (lf 9372026932528314974224) (lf 945864778902454322) (lf 86440483642843358226989070)) (node (lf 112163609419970) (lf 8855364991469339918380) (lf 112163609419970) (lf 112163609419970)) (node (lf 8523604055) (lf 909815645481811990) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 78072707956750) (lf 3547567) (lf 3547567))) (node (node (lf 1351112876781576204) (lf 9372026936926361485336) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 59929625469003) (lf 8043618185729653817398) (lf 59929625469003) (lf 59929625469003)) (node (lf 136904835670185) (lf 15570575464) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522871) (lf 115454224252948) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 565269) (lf 3490121) (lf 1044950569250865172) (lf 565269)) (node (lf 104465417232550) (lf 6862945485923151052828) (lf 104465417232550) (lf 104465417232550)) (node (lf 1695823) (lf 9372080996614564446262) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 141303619682354) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898509) (lf 3449251) (lf 882790193923768346) (lf 44531361898509)) (node (lf 3825639449) (lf 6862963501421172195358) (lf 3825639449) (lf 3825639449)) (node (lf 46734814781461) (lf 8855401038958056620110) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684412239320891446) (lf 1157562559697469558) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1270064576834289691) (lf 1135043458626453624) (lf 134153572876356) (lf 1270064576834289691)) (node (lf 17114325179) (lf 7822239234749645635624) (lf 17114325179) (lf 17114325179)) (node (lf 16711885001) (lf 1157509776159227918) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419804) (lf 747675606019375118) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270365) (lf 6862900447727854010392) (lf 9076707920249398837318) (lf 270365)) (node (lf 48933166964805) (lf 8043618181331607306286) (lf 48933166964805) (lf 48933166964805)) (node (lf 1056857) (lf 1157540563290570778) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 9224480000436622770190) (lf 3408153) (lf 3408153)))) (node (node (node (lf 909811796654784651) (lf 3342675) (lf 91269531746326) (lf 909811796654784651)) (node (lf 11879686313) (lf 8043591149838238384156) (lf 11879686313) (lf 11879686313)) (node (lf 122609439694991) (lf 8855401027962940342330) (lf 122609439694991) (lf 122609439694991)) (node (lf 1080994218401956012) (lf 909835987185123398) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46731190542357) (lf 3539325) (lf 135251071254566) (lf 46731190542357)) (node (lf 33539064487963) (lf 6863008537417445982238) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761367) (lf 9372026969911710318676) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 1044912086343385100) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8043618172539944263826) (lf 7895909104260166680592) (lf 135253487173706) (lf 8043618172539944263826)) (node (lf 1564861) (lf 8855364989270316662824) (lf 1564861) (lf 1564861)) (node (lf 122610245066907) (lf 270356) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457138711704186634747966) (lf 84671925010446) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 161631833489447) (lf 7822203197156533583896) (lf 1108000964973805650) (lf 161631833489447)) (node (lf 14564270277) (lf 8855364992568851546158) (lf 14564270277) (lf 14564270277)) (node (lf 1892547) (lf 909818394999078950) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 84665750994964) (lf 3440927) (lf 3440927)))) (node (node (node (lf 112711552868493) (lf 3195235) (lf 9002893895968383074326) (lf 112711552868493)) (node (lf 11363716799950966136852) (lf 9371783744745506291740) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436416017) (lf 8855365006862502707272) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991998988336) (lf 1157552661139882058) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1252047979033116695) (lf 878288799225069596) (lf 891803993067012134) (lf 1252047979033116695)) (node (lf 4094124077) (lf 9371846796239801221150) (lf 4094124077) (lf 4094124077)) (node (lf 135804250415303) (lf 9298276037806919712880) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 7748380185467472363532) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 846764701413228684) (lf 7822239221555506102288) (lf 16375513198) (lf 846764701413228684)) (node (lf 1614019) (lf 8855220876281263800364) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 10805428244) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 111060204470286) (lf 2105599) (lf 2105599))) (node (node (lf 1384615) (lf 9298077831044803428376) (lf 1384615) (lf 1384615)) (node (lf 120410282221707) (lf 9298276001523035996206) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361844068098088) (lf 13154394180) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359023) (lf 13153894420) (lf 3359023) (lf 3359023)))) (node (node (node (lf 87420906365067) (lf 3441009) (lf 7305658335394219212826) (lf 87420906365067)) (node (lf 101717107859607) (lf 8855401011470265925660) (lf 101717107859607) (lf 101717107859607)) (node (lf 185823237144659) (lf 9372081006510169096264) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407238955171892) (lf 1157560359734657128) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1253401) (lf 927848738104918074) (lf 13153894450) (lf 1253401)) (node (lf 16980091053) (lf 9150566932148176764958) (lf 16980091053) (lf 16980091053)) (node (lf 5973401673) (lf 1157516373094875148) (lf 5973401673) (lf 5973401673)) (node (lf 139105067163867) (lf 882782497342373900) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 86441664369572614550765582) (lf 5829873772398985314328) (lf 111058056986674) (lf 86441664369572614550765582)) (node (lf 47834058006599) (lf 8855419034664868462636) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 1062938032812687382) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 8707745986390446866446) (lf 3293455) (lf 3293455))) (node (node (lf 15906250925) (lf 6198817663272125448220) (lf 15906250925) (lf 15906250925)) (node (lf 100344827939109294114947084) (lf 9150485880549023481910) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129196200) (lf 17248911468) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440961) (lf 137447141163028) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 13490266265) (lf 3260747) (lf 1108013059601661972) (lf 13490266265)) (node (lf 104465350049934) (lf 7527046286976412385308) (lf 104465350049934) (lf 104465350049934)) (node (lf 61029271330891) (lf 8043699252721969889338) (lf 61029271330891) (lf 61029271330891)) (node (lf 13429734148749316948012) (lf 1157533969039278148) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10035389090458612408332) (lf 3187075) (lf 9076689881661633511450) (lf 10035389090458612408332)) (node (lf 8120639513) (lf 6715398556030482104350) (lf 8120639513) (lf 8120639513)) (node (lf 64327672045589) (lf 8855419053356566134862) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204444672183) (lf 7231763265011608305676) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102814874558611) (lf 6420151563962208682000) (lf 115462009143366) (lf 102814874558611)) (node (lf 12819226783) (lf 9297978760649094119464) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978075) (lf 891801246435426318) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792886373586534460) (lf 891790796242714638) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319069) (lf 8043492068447412797464) (lf 9224317901636362715206) (lf 1319069)) (node (lf 12101532535098593321030) (lf 9371783754641110941742) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1827033) (lf 1157554856941944858) (lf 1827033) (lf 1827033)) (node (lf 3522841) (lf 882787994900283412) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42333143965709) (lf 3359063) (lf 107762206408726) (lf 42333143965709)) (node (lf 16174686377) (lf 7896026204447548293148) (lf 16174686377) (lf 16174686377)) (node (lf 936862535504150670) (lf 9298140900131284402234) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69826572574799) (lf 1157552660871446598) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3557007381) (lf 3441023) (lf 945847186716246054) (lf 3557007381)) (node (lf 67624193450035) (lf 7379535385880762466334) (lf 67624193450035) (lf 67624193450035)) (node (lf 65427317907539) (lf 8855419057754612645974) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440295481) (lf 1107962482066096140) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1286173) (lf 7822131135164449013776) (lf 14093762642) (lf 1286173)) (node (lf 2105535) (lf 9371900844932887904296) (lf 2105535) (lf 2105535)) (node (lf 120410684874907) (lf 17247387668) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578889951) (lf 7453178238191565750286) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 127005875314855) (lf 7822230218754297856024) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 7896161322331974303790) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1062940782329954342) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 11140382740) (lf 3227943) (lf 3227943)))) (node (node (node (lf 918828891648401546) (lf 3342691) (lf 891795196973989910) (lf 918828891648401546)) (node (lf 1499191) (lf 8043699236229295472668) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 8855401035659521736776) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011597586608) (lf 1157559258209747018) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 100615985504407) (lf 1135014318951071772) (lf 7748542329347709157414) (lf 100615985504407)) (node (lf 8389107765) (lf 9371864810638310735902) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631447) (lf 88520082333708) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854496202495295672) (lf 9224119711366920847372) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 34636696870935) (lf 7600959357463881646096) (lf 137455329034356) (lf 34636696870935)) (node (lf 1613893) (lf 9371765739143089799212) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 137449758998548) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 9530359822) (lf 3219847) (lf 3219847))) (node (node (lf 1450153) (lf 9298086838244058185752) (lf 1450153) (lf 1450153)) (node (lf 8043708269824413548682) (lf 8043618184630142189620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404873) (lf 17248600134) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277107) (lf 15570108436) (lf 3277107) (lf 3277107)))) (node (node (node (lf 113811198713999) (lf 3539313) (lf 9224119719063502241818) (lf 113811198713999)) (node (lf 135801968320663) (lf 9298140883638609985564) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211795902611) (lf 9371900864724097204300) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664330421) (lf 1157559260491448428) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330573028833030774806) (lf 963880284506996808) (lf 15570108466) (lf 10330573028833030774806)) (node (lf 4228341807) (lf 9298239963929923944478) (lf 4228341807) (lf 4228341807)) (node (lf 8120901717) (lf 141296639819788) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663447770) (lf 7748515293456293724172) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 122606218076303) (lf 6715317487938654404632) (lf 137447141654578) (lf 122606218076303)) (node (lf 179226167279687) (lf 9372026947921477763116) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070879) (lf 1157559254720086038) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 8707754993589701623822) (lf 3457297) (lf 3457297))) (node (node (lf 15906218125) (lf 6715326497336932417564) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082829) (lf 7896134305132256542774) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255283307) (lf 16375513121) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 107759522054164) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13423149208) (lf 3457357) (lf 135247849963540) (lf 13423149208)) (node (lf 3288702993) (lf 6862972507520915324956) (lf 3288702993) (lf 3288702993)) (node (lf 61028197523471) (lf 9371864826031473524794) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639725) (lf 1157552660737228868) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026940557) (lf 3309947) (lf 107763280150566) (lf 14026940557)) (node (lf 16711622839) (lf 7822203200455068467230) (lf 16711622839) (lf 16711622839)) (node (lf 119311307530437) (lf 9150666037728258162766) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310323415) (lf 675616911396077580) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 102815008776339) (lf 8043465042451602014224) (lf 134153707094086) (lf 102815008776339)) (node (lf 516153) (lf 9371783751342576058408) (lf 516153) (lf 516153)) (node (lf 67626341195803) (lf 88520216395790) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153060609606975676) (lf 78072707710990) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12081004712) (lf 6715371531134182948888) (lf 9224434995226674561094) (lf 12081004712)) (node (lf 128106595147973) (lf 9150485876150976970798) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777873) (lf 1157560354500165658) (lf 1777873) (lf 1777873)) (node (lf 3326235) (lf 1044917583901540372) (lf 3326235) (lf 3326235)))) (node (node (node (lf 42334217805837) (lf 3375457) (lf 127553416003606) (lf 42334217805837)) (node (lf 168229171789875) (lf 7379535384781250838556) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465229) (lf 9372026955618059157562) (lf 5436465229) (lf 5436465229)) (node (lf 13503584177088541573198) (lf 141300532625478) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1237015) (lf 878287698908119056) (lf 7748515307749944885286) (lf 1237015)) (node (lf 138001528610971) (lf 7896044219945569435678) (lf 138001528610971) (lf 138001528610971)) (node (lf 65426781003799) (lf 9372062999808240975958) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950943320) (lf 8707538819708075819020) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537051025421) (lf 9371702673355143708688) (lf 129757942218856) (lf 33537051025421)) (node (lf 2105533) (lf 9371909852132142661672) (lf 2105533) (lf 2105533)) (node (lf 999919527894007962) (lf 141300532297748) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445881521099733975230) (lf 91268994875406) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 126456052383911) (lf 8855256894083166552088) (lf 126456052383911) (lf 126456052383911)) (node (lf 1486237360290627659) (lf 9150548926545760272430) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15503777959) (lf 1157560355305472038) (lf 15503777959) (lf 15503777959)) (node (lf 3408169) (lf 945847186716147732) (lf 3408169) (lf 3408169)))) (node (node (node (lf 25840603766799) (lf 3342697) (lf 1044917584304865302) (lf 25840603766799)) (node (lf 34638307680295) (lf 8043708243428550230044) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027432081) (lf 8855419050058031251528) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 1157552661676752978) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 981891931754414110) (lf 9002956955159259398182) (lf 118208171532435)) (node (lf 12685107381) (lf 9371873817837565493278) (lf 12685107381) (lf 12685107381)) (node (lf 135804653068487) (lf 141300800765985) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979451) (lf 111060070252556) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431771) (lf 8043708236831480463376) (lf 945863679390810162) (lf 52231030431771)) (node (lf 5704884293) (lf 9371846803936382615596) (lf 5704884293) (lf 5704884293)) (node (lf 6376087631) (lf 10066599958) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 882783596854001678) (lf 3416479) (lf 3416479))) (node (node (lf 1908905) (lf 8855401009271242670104) (lf 1908905) (lf 1908905)) (node (lf 1679437) (lf 8855392017465150701620) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 14093533217) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424565) (lf 16509747220) (lf 3424565) (lf 3424565)))) (node (node (node (lf 113811198828687) (lf 3211639) (lf 111061009776666) (lf 113811198828687)) (node (lf 1107986675685179542) (lf 9372062967922403770396) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 963886882651390098) (lf 9371927886321861476428) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 138554908508340) (lf 141303619682414) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 972878685320454294) (lf 1144026468625399884) (lf 16509747250) (lf 972878685320454294)) (node (lf 4228309023) (lf 7379481348182792060968) (lf 4228309023) (lf 4228309023)) (node (lf 8120901657) (lf 1157540562351046668) (lf 8120901657) (lf 8120901657)) (node (lf 1135045110511911098) (lf 9002893890470824935436) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 122608365592719) (lf 7822122132363240767512) (lf 9076707919149887209540) (lf 122608365592719)) (node (lf 127008023060679) (lf 6863008546213539004462) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587343) (lf 1157516374034399258) (lf 17114587343) (lf 17114587343)) (node (lf 3195157) (lf 9076707889463073259534) (lf 3195157) (lf 3195157))) (node (node (lf 26941189316623) (lf 7600770212876601507868) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 7896161326730020814902) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255266891) (lf 17248993398) (lf 8255266891) (lf 8255266891)) (node (lf 3211591) (lf 1044943972181000212) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 13020315786) (lf 3375433) (lf 1098989367538040852) (lf 13020315786)) (node (lf 97318524477583) (lf 9150296715071022415900) (lf 97318524477583) (lf 97318524477583)) (node (lf 936861435992506508) (lf 9372026953419035902006) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941613) (lf 107760797122610) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354310794) (lf 3375481) (lf 134150754304026) (lf 927837191354310794)) (node (lf 3825655833) (lf 7895963155152276619294) (lf 3825655833) (lf 3825655833)) (node (lf 51132995625029) (lf 7896161339924160348238) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440148023) (lf 1157560360539963508) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738740763) (lf 1144031966183538774) (lf 127556503011396) (lf 50031738740763)) (node (lf 12819325111) (lf 9150368779262130241576) (lf 12819325111) (lf 12819325111)) (node (lf 14564368585) (lf 1157559254048997388) (lf 14564368585) (lf 14564368585)) (node (lf 68727732019261) (lf 1107962482066833420) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8191210140627843072142) (lf 9371648634557661675544) (lf 7748542346939895201862) (lf 8191210140627843072142)) (node (lf 1035945575865442498) (lf 9371765740242601426990) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 761945) (lf 1157532866709061658) (lf 761945) (lf 761945)) (node (lf 3277079) (lf 9076842997451894620174) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10403045515) (lf 3227987) (lf 84672461881366) (lf 10403045515)) (node (lf 11879702701) (lf 9371729701549977747484) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 8043735281518988918842) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 1157559257807093828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 115459056910483) (lf 3441021) (lf 129753513033766) (lf 115459056910483)) (node (lf 16711622825) (lf 6862999530218191224862) (lf 16711622825) (lf 16711622825)) (node (lf 134154915848402) (lf 9150548947436481200212) (lf 134154915848402) (lf 134154915848402)) (node (lf 1144050661371723958) (lf 891789696731086860) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 120409073868947) (lf 6862891436130552741904) (lf 129755928952906) (lf 120409073868947)) (node (lf 1056825) (lf 9371864816135868874792) (lf 1056825) (lf 1056825)) (node (lf 104576584825608357357895706) (lf 141297579147284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243728991) (lf 7305586271203111387150) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 30239724216359) (lf 7527046284777389129752) (lf 9224480031222948347974) (lf 30239724216359)) (node (lf 128107132035269) (lf 7822347324439237607470) (lf 128107132035269) (lf 128107132035269)) (node (lf 1153043564894748832) (lf 141298384650278) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3490077) (lf 1125982378402168852) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112711552835723) (lf 3514795) (lf 137449020801046) (lf 112711552835723)) (node (lf 64324987412501) (lf 8855274910680699322396) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965261) (lf 9150503904843137646664) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 1157562556476244038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1252030385236410391) (lf 878304192119652376) (lf 9224254833649393369126) (lf 1252030385236410391)) (node (lf 137451571470490) (lf 9371783745845017919518) (lf 137451571470490) (lf 137451571470490)) (node (lf 119311441748167) (lf 9298276025712291807322) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 747674507313201164) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736230924) (lf 8855220860888101011472) (lf 134156257230956) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 9372026945722454507560) (lf 2105521) (lf 2105521)) (node (lf 6241869901) (lf 141302814277652) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 9529868302) (lf 1056893) (lf 1056893))) (node (node (lf 1333122668064800809) (lf 9371783742546483036184) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 129206509478091) (lf 9150666020136072118318) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129453998121) (lf 2105394) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391789) (lf 1107976775717404692) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1216014783430656015) (lf 3285391) (lf 91269800181786) (lf 1216014783430656015)) (node (lf 65424633159703) (lf 9298113862040845713436) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033618231379) (lf 9372026963314640552008) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 1157554862176436328) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 963870386017198226) (lf 1144021519950659638) (lf 9003074048749571244070) (lf 963870386017198226)) (node (lf 12685058205) (lf 9298122870339612098590) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571222) (lf 137449759055994) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13946297033705294348346) (lf 134149814779916) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 86441664234464075638292494) (lf 9298275985030361579536) (lf 108859033698354) (lf 86441664234464075638292494)) (node (lf 116561655931074) (lf 9371873825534146887724) (lf 116561655931074) (lf 116561655931074)) (node (lf 6376054815) (lf 1157540563022135318) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 1107963581577969678) (lf 3383707) (lf 3383707))) (node (node (lf 11068532865974057410572) (lf 9298275989428408090648) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928551710733) (lf 9297996782744185028662) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117024664621465800) (lf 17248878696) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3350935) (lf 127550328553492) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 11342651537) (lf 3539273) (lf 1062964968028782612) (lf 11342651537)) (node (lf 96768768655502) (lf 8043537106642709839900) (lf 96768768655502) (lf 96768768655502)) (node (lf 44535523106831) (lf 8043681238323460374586) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722466349) (lf 141303753916466) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389081661512728588) (lf 3473785) (lf 7748515301152875118618) (lf 10035389081661512728588)) (node (lf 8120639541) (lf 7527046288075924013086) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158293) (lf 9150548944137946316878) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537855774774) (lf 639588114242846732) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 87421711769747) (lf 1144052856904466556) (lf 135253084520516) (lf 87421711769747)) (node (lf 12819292335) (lf 7896026211044618059816) (lf 12819292335) (lf 12819292335)) (node (lf 14564270233) (lf 9529729038) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658419772) (lf 9529622542) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270361) (lf 7600770210677578252312) (lf 9224281872839343685702) (lf 270361)) (node (lf 57729259987013) (lf 8855274920576303972398) (lf 57729259987013) (lf 57729259987013)) (node (lf 729121) (lf 1044923634571608090) (lf 729121) (lf 729121)) (node (lf 3424537) (lf 693636807732150292) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1155085) (lf 3391829) (lf 7231871356900223533078) (lf 1155085)) (node (lf 11879686289) (lf 9297969746852769595420) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 9371909862027747311674) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135037413930401964) (lf 1157536168196784198) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3556974613) (lf 3359103) (lf 137450094542886) (lf 3556974613)) (node (lf 67624059232307) (lf 7822239229252087496734) (lf 67624059232307) (lf 67624059232307)) (node (lf 48934106587207) (lf 9298276022413756923988) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144050110474928310) (lf 1062926485121302540) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8043618172539944263818) (lf 8043483056850111528976) (lf 137452510462026) (lf 8043618172539944263818)) (node (lf 1564857) (lf 9298086847040151207976) (lf 1564857) (lf 1564857)) (node (lf 138003676356811) (lf 1318932) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634616894) (lf 693632411296284686) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 161631833538599) (lf 7895990173451506008088) (lf 1108015258624966764) (lf 161631833538599)) (node (lf 15638012101) (lf 9150512897748741242926) (lf 15638012101) (lf 15638012101)) (node (lf 1925315) (lf 945847192018108454) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 945840589646282772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552966797) (lf 3228003) (lf 9076680872263355498518) (lf 112711552966797)) (node (lf 16443187381) (lf 8043681221830785957916) (lf 16443187381) (lf 16443187381)) (node (lf 7583965201) (lf 9371873840927309676616) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 1157554860163170378) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 87421443301523) (lf 878304192388087836) (lf 9002902911963730853926) (lf 87421443301523)) (node (lf 4094124061) (lf 8043699237328807100446) (lf 4094124061) (lf 4094124061)) (node (lf 119311441649815) (lf 9372063014101892137072) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360920) (lf 8560036924712169029644) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103364831715468) (lf 9371765723749927010320) (lf 16509747310) (lf 103364831715468)) (node (lf 1630403) (lf 9297942734051098345516) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 17247879188) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 115458251046926) (lf 2105597) (lf 2105597))) (node (node (lf 15637749927) (lf 9371864807339775852568) (lf 15637749927) (lf 15637749927)) (node (lf 129206375243915) (lf 9372062977818008420398) (lf 129206375243915) (lf 129206375243915)) (node (lf 1621357445551554600) (lf 17248583748) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522863) (lf 13288128532) (lf 3522863) (lf 3522863)))) (node (node (node (lf 96216999387275) (lf 3457393) (lf 7453232287984164061210) (lf 96216999387275)) (node (lf 135802102669463) (lf 9371909845535072895004) (lf 135802102669463) (lf 135802102669463)) (node (lf 185823505580115) (lf 8855365009061525962828) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028053) (lf 1126027460996972648) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 48929945346069) (lf 963877535123947578) (lf 13288128562) (lf 48929945346069)) (node (lf 16980091037) (lf 9298140884738121613342) (lf 16980091037) (lf 16980091037)) (node (lf 8120901719) (lf 9395511308) (lf 8120901719) (lf 8120901719)) (node (lf 139105067163835) (lf 945832893065084940) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 87421577519247) (lf 6198808653873847435288) (lf 1107996566926999602) (lf 87421577519247)) (node (lf 1468220762757857351) (lf 9298140892434703007788) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070935) (lf 1157554856673509398) (lf 14967070935) (lf 14967070935)) (node (lf 3375377) (lf 882783599672721422) (lf 3375377) (lf 3375377))) (node (node (lf 130304007577741) (lf 6346391615862070296604) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 9371846809433940754486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621220008) (lf 901153) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3473729) (lf 945863679390810132) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 11275534480) (lf 3293515) (lf 1126027458379579412) (lf 11275534480)) (node (lf 3288719401) (lf 8043555121041219354652) (lf 3288719401) (lf 3288719401)) (node (lf 52232104534031) (lf 8855355991966666555450) (lf 52232104534031) (lf 52232104534031)) (node (lf 13429788191944845393964) (lf 1157536168062566468) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 9731956877) (lf 3219847) (lf 9224263834251578359834) (lf 9731956877)) (node (lf 12416639157) (lf 6862972508620426952734) (lf 12416639157) (lf 12416639157)) (node (lf 64327135043605) (lf 9150566958536455831630) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775440087) (lf 7305550241306580729868) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 120407060603027) (lf 6641512492847125954576) (lf 127556637229126) (lf 120407060603027)) (node (lf 17114325167) (lf 9371765736944066543656) (lf 17114325167) (lf 17114325167)) (node (lf 52232909905995) (lf 909815644944941070) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067245805) (lf 909805195020632078) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319065) (lf 8855148807692109463576) (lf 9076843028238220197958) (lf 1319065)) (node (lf 12101532535098593321028) (lf 7600959373956556062766) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1827025) (lf 88521021702170) (lf 1827025) (lf 1827025)) (node (lf 3244315) (lf 891795194289242132) (lf 3244315) (lf 3244315)))) (node (node (node (lf 42334217707533) (lf 3424599) (lf 108861718052886) (lf 42334217707533)) (node (lf 16174686353) (lf 8043600157037493141532) (lf 16174686353) (lf 16174686353)) (node (lf 999913480378728590) (lf 9371927876426256826426) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826572574767) (lf 1062958374515998790) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 3506559) (lf 91266847490086) (lf 46732801187861)) (node (lf 67624193450011) (lf 7527109338470707314718) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232641470487) (lf 9150666042126304673878) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528306077785) (lf 82472767504396) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944730714125) (lf 7895918111459421437968) (lf 134154512400466) (lf 15944730714125)) (node (lf 1548473) (lf 8855401018067335692328) (lf 1548473) (lf 1548473)) (node (lf 138003407855771) (lf 107762944606228) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578889919) (lf 7748326143371455447054) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 127005875364007) (lf 7600878297068635340824) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 9298113871936450363438) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 91270270533670) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 882796790993436692) (lf 3260711) (lf 3260711)))) (node (node (node (lf 918828892453707914) (lf 3178857) (lf 9076707893861119770646) (lf 918828892453707914)) (node (lf 31339772796967) (lf 8855355975473992138780) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448465) (lf 9150548940839411433544) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011597390000) (lf 1107996569813041226) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 118208171548823) (lf 878304192522305566) (lf 909818391576526886) (lf 118208171548823)) (node (lf 4094009373) (lf 7822347315643144585246) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164807) (lf 10805583892) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 9395650572) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915351) (lf 9371846788543219826704) (lf 137455463252086) (lf 52228882915351)) (node (lf 46734412161093) (lf 7527109346167288709164) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 141304022384660) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 134149948997646) (lf 3252619) (lf 3252619))) (node (node (lf 15637815465) (lf 9371873814539030609944) (lf 15637815465) (lf 15637815465)) (node (lf 8634004080183119200394) (lf 7527172400960118521908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404841) (lf 13556596769) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309875) (lf 15838576660) (lf 3309875) (lf 3309875)))) (node (node (node (lf 96217938911371) (lf 3178869) (lf 10335174682) (lf 96217938911371)) (node (lf 855785096552431766) (lf 9371927859933582409756) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 120410819158163) (lf 8855401037858544992332) (lf 120410819158163) (lf 120410819158163)) (node (lf 138555110105300) (lf 1157560360003092588) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 10330573028833030774804) (lf 1135017070347386952) (lf 15838576690) (lf 10330573028833030774804)) (node (lf 4228341791) (lf 9372026940224896368670) (lf 4228341791) (lf 4228341791)) (node (lf 5973385241) (lf 882794047046451212) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663447738) (lf 8560172032700990390284) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 122608365592731) (lf 6862891440528599253016) (lf 7453376426261984362564) (lf 122608365592731)) (node (lf 179226167328839) (lf 9298276000423524368428) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967038159) (lf 1157560354231730198) (lf 14967038159) (lf 14967038159)) (node (lf 3490065) (lf 9002902898769591320590) (lf 3490065) (lf 3490065))) (node (node (lf 130304812884109) (lf 6862900449926877265948) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 8855364996966898057270) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 16375881844) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 1098986069003108372) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 109962438312080) (lf 3490125) (lf 137447141654548) (lf 109962438312080)) (node (lf 7583703085) (lf 7600842270470639566876) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330831) (lf 8043708259921224646714) (lf 61029271330831) (lf 61029271330831)) (node (lf 130307900154029) (lf 1157554859760517188) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674638256168252850316) (lf 3342715) (lf 108862791794726) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 7895990176750040891422) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771155) (lf 9298239990318203011150) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310323383) (lf 693631310173995020) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 120407194820755) (lf 9371630615761105649680) (lf 135253218738246) (lf 120407194820755)) (node (lf 516145) (lf 7527172394363048755240) (lf 516145) (lf 516145)) (node (lf 67626072694859) (lf 141296774529038) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606910140) (lf 1125977980355641358) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1409192) (lf 7527028270378879615000) (lf 1098987168515080262) (lf 1409192)) (node (lf 13490512069) (lf 9371846805035894243374) (lf 13490512069) (lf 13490512069)) (node (lf 2105561) (lf 1157562553523453978) (lf 2105561) (lf 2105561)) (node (lf 3375389) (lf 1062931982679457812) (lf 3375389) (lf 3375389)))) (node (node (node (lf 95117487743115) (lf 3408225) (lf 129752439291926) (lf 95117487743115)) (node (lf 168229171806259) (lf 7527109337371195686940) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465225) (lf 9298276008120105762874) (lf 5436465225) (lf 5436465225)) (node (lf 13503584177088541573166) (lf 1098987171535028294) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 30238650343447) (lf 878288798419763216) (lf 8560172046994641551398) (lf 30238650343447)) (node (lf 104466222637210) (lf 8043618172535514284062) (lf 104466222637210) (lf 104466222637210)) (node (lf 65427317907527) (lf 9372081014206750490710) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955258445950943288) (lf 675616917301673996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069837) (lf 9371720687753653223440) (lf 15570157672) (lf 51129237069837)) (node (lf 1515697) (lf 8855419032465845207080) (lf 1515697) (lf 1515697)) (node (lf 1126021967331868826) (lf 111061479538708) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153061709118423230) (lf 7231871352502177021966) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 126456052433063) (lf 9297978751853001097240) (lf 126456052433063) (lf 126456052433063)) (node (lf 1486246156383649867) (lf 9298122879135705120814) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1108013067185733798) (lf 1125991177113255974) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3424553) (lf 1044926379994693652) (lf 3424553) (lf 3424553)))) (node (node (node (lf 43432789811215) (lf 3178861) (lf 1062931982814380054) (lf 43432789811215)) (node (lf 30239992635415) (lf 8855364982673246896156) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948553) (lf 9150566955237920948296) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 115459526344786) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782145171) (lf 900827139132686376) (lf 9224317884044176670758) (lf 118209782145171)) (node (lf 12685107373) (lf 7896161313535881281566) (lf 12685107373) (lf 12685107373)) (node (lf 122609976533143) (lf 141302814277665) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727731871803) (lf 115458116829196) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696838159) (lf 8855364976076177129488) (lf 107759522054194) (lf 34636696838159)) (node (lf 1459212463857270853) (lf 7600977387255553949740) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 10805755926) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 891790796242960398) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 9371909843336049639448) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 8855419039062914973748) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803273) (lf 14094180434) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359031) (lf 16778215444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 783713206245908618) (lf 3252619) (lf 115459056353306) (lf 783713206245908618)) (node (lf 9076653869361651826838) (lf 9372080982320913285148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 981901281160872082) (lf 9150666036628746534988) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1135043461982617780) (lf 135250735710318) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1269787) (lf 963883583041880142) (lf 16778215474) (lf 1269787)) (node (lf 8523341879) (lf 7600842277067709333544) (lf 8523341879) (lf 8523341879)) (node (lf 14564384981) (lf 1157552656979132428) (lf 14564384981) (lf 14564384981)) (node (lf 1144052309766652090) (lf 9076680866765797359628) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 7010483411371519295630) (lf 7895909108658213191704) (lf 8560235113882099269700) (lf 7010483411371519295630)) (node (lf 127008023109831) (lf 7600878309163263246382) (lf 127008023109831) (lf 127008023109831)) (node (lf 14966972575) (lf 10335035418) (lf 14966972575) (lf 14966972575)) (node (lf 3227925) (lf 9224281842053018107918) (lf 3227925) (lf 3227925))) (node (node (lf 61026184060967) (lf 7822131141761518780444) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724033677) (lf 9371900852629469298742) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 16778215457) (lf 16846266603) (lf 16846266603)) (node (lf 3227975) (lf 1062958370958917652) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p37719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c98053118eca1e52987c7510e9e4c360cd8678a6170d8433b53078046001a3e4c343067a4c1c3e493038cba094a6a9cd530d66351a3e4d30b260e1804303874d0ea6301c3a78c0d0e8600bc0fa8b55043e0b640f487c70f921d743b0886b11521c542c485570a92193451d8c0326064b748ea530ba60e18042d586070e9a1d446058753180e1d3c60687430b460d2419e814f1476155c16d871511461d7443593010cee4c2c96a863117e2066c2238b170446171432853078e9a1d44605874f181a2f4c33c8661260e4c02985c74d0ea2302c3a98c0717de179c2e18de6a613041436f8d9ea60f00bc303874d0ea2302c3a98c070e9e30343a1859f03ea2d54318821f05b207a420187c909561d845ff88a90cbe153c38a5305a4f222223fbc5a90fee225442553038e9a1d4c60385a30b320d1c19a8211086e2e1c31c8bfaa60335440048d06a5ff0d2419e814ea5fb029400352fb8bf616a297cc02702654bde0938006a4a71d3c3a686f50a6e475a3ddc7bb24a60dd297ac25f0ea94bce26c8386a5e30294977c027000d4bb63a6857d0b4d0486185812103094bae2f086d494334bac16882cd14314bae50982d914954ba63a484ef0ab6164a1c3c34f070d4b9e19a859903094b9608c8115000d4b8e17392e1832a052a96fc5930e5e22bc41e52dd85ce4b6e0ca811702954b26147874925914b660d88212a5930b2c37092c89317018402f898aa5af089c0fc412f8a0e129a096c12f000204b2564c34d08a615c456485a7078a141c1b4465b8ea6117c32d4cf984c6099c7634cf799ee33e41a552d586c2101a969c7530cb54b464c7805d13554b3e3f5832aa59b191c32052c7818a26da564c453258e169a54ccac900c2017c54c4ac9959201745cb52cb869a0d9a964c72f25674acc19552c7873610ca962c34f000d4b0e30285b0a583008c02852158eca21223c2d2150f094afe3af888aa57b164c3d088a5107d4aee45287c6a5730654027814ca56f229441748458ec621142c952b585b2154c30881e907de1f2c40fc847103d4ace3f488af916222ba958c3c50a794abe44b8784a55b22943ed52ab8a1a1b4a954c10d104e1e5e43f8796a54f119405352a58bfe18ba951c5e50da94a862ff862ca53f180c20247dd828e09343d1888d0fb94a762ff85b0a53716ac37f529988260dca94bc7630fe134ae6948d2b06954a566e38dc506954a4e6d18da506954a4618382bea47b48f43c2528f8bee3f5a946cd2f1a660d2a945c5bd0b6105fe0c9830b02fd1da63b4889710214a261a685b0a50f48e4413489d821a1b9c3cd883b11394a163b587fea50746f44085241897649041ba528180d649fe3da876b90fe1daa25bc4b70962164a93ec5b9229d1d5e3b587570f6a06aa399c7450e6549ee3a385570656051c3f59279914a1e8293bc74b0c9e1e1e195886f10e21fba3acc7870eb21edc0d65275914a21aa939c82724e321fc44c4835916220d242fc89510bd49be90e81aa909b21342d4526d8b721aaa935c7b724d3219c3c352678ea61d3c3a68ca50c6e327a932c2011a25498e2cc8349066a047c29f80a3030549863a9874f0e9a2f445e5860b1749497e1a38335041949762d18349068e013404f48039076200a628c7510b3e1974255849718a1496e3a9874f07860ef42fb83dd0c5237b292cc40d23cd491e3a98751248d495e8f083728eb71d6c3dd52558f760ddc929c75b1009494644b8768a49f1364075523b882648ea3aac755035d481e1309207240149361c4838f06ca38a2925c7530ea2171c2e48c04a49348fc1bb52478b8e172465b52458972490e1bb924188e248fe3fe923d912e209291dc5f723cd48e643f8812a46f17cc2d4523589164882919c35107f20da2918c62907f60fdc917cdcf001633ca916c343067a094a3bdc8950ef548ae09b810a97ef18ec31b8bf6a45312b42385227847a489690c846ea44720ec415485190a216a2910c5a908de2146428882990ce20a290fc39d0bcd48762d487b3112e213290dc471047e4866415883b0fad485e10081aea3af475c3a7874d23b21bda90ac8970fa5484e74084111c85484613091f38b5247cc11f520f8ea21d341a183350d4a1a9c26d8276a41b11dc003520b8822191c63747558f661d543e9823ea41302cc6a85207835e46f43e9520584761f4c3aa87b30359480e12f8d76a403098411f51ff90a216a28fed1f30b5147ee2fb91e8a3f3470440951f7848e47d62d4823d23e721443eac8670fa947c604b8021010547be1ee91e8a3db1a245e751e7a3ce0f0a5a7c5a90822214c40b83c2969b1d4c3a78b4f1699205e41d8816a3d70f841e051e98782479e8e58812a3af1d3c3a685ff0c06476437c91d71bd9479612a81aea3af376c2cc853d0be216bc2d591d7109e1d5c40985131be60f041e183dd07c210342088dcf1baa0da42398386a3c70ddc8f0d1cd1021477e44a87f6a3bb1d443a684d70d49476e1b08404969f1d4c3a7860f0c222f225a6cb4f0c162d328ecc33d066a0afa8ebc5f10b5147562d791d38042001a8e8c5a906ee473e42691cd912e1ff28e5c7572393213c2d451c78b5e471626c8480a387183c3088cc2a38321fc42751bf8032025c20451bd912e1eca8ddc41106ed46e62388de0a36f17cc6f651b58896088c2e3864ea367168c2cf83790765) (ReplayFast.packedGroup 6 0x1834328886d0ebe2024473c94f072d07fe3a68753180e1d4460583ef17de170c0ff874f181a4c043308bd311ce2fc43058e670ea61d44997494f86aa12aa473c74d0ea2302c47389c1052a063c1f78bef09f21d4c603844b162e00bc027804d1476253c11293230ee21dcc3ba875d0ebe1d843d0878f0fde210c99480f4962f1d343a88c0b0e9e3034980866117a6239c4e082950ea6301c1f78bef0b8613e422581ff0b46102c1aa819b072e2c5c4078223038e1d943e253018e9a1d4460588e713820a546018753180e0fbc5f785c309f2112c0ff874f181a1d0c2d18e750d8a182c4478bf10ec2202c1cb931306aa102a473c74d0ea6301c3a78c0d180607fc99e8e750c162fc499b931911ce167c1a48343094e03f40518007008e4c0299ecc030e9a1d44605874f181a0d0c19e866104a62f4a99bc74d0ea6301c3a88c0b07de2fbc2e181ff0e9e30345aa860d1cce4c9e0ee819e98071d343a98c070ea2302c1f78bef0b86112c3a78c0d11ce1d0c1a4833d0cba19e49938b55043e183416c865110d61d7445187150aae152451d8c0302964b7408d8006a64f4c9c3a8874f0ea60fbc33c932f833617ba989c02f0e9a1d4c603875118160fbc5f785c309f2112c3a182950d8a222c3af9313031e1dcc51d8049129e089404a5313805e1d343a98c070ea2302c1f78bef0b8613e43a78c0d0e864c6c989860b129e01345f853278e9a1d4c603874f181a07fc3a88c0b07de2fbc2e18e670c162fc43068b550cba13e4993802f009a013c4a78a3b262619e4149932ea64f1d343a98c070ea2302c1f78bef0b861d3c60681ff1cce18345aa8347067a07e298cc74d07de239c1b3874f0e9a30343a88c0b17fe197c3a98c0707de2fbc2e181ff0b464cdc5f8840b005e4cec73a860d16aa0134027894f14764c9c149828f26322c5a99dc7510e9e19da99bc60b06ae387a999c48d1a954cc60508006a6570d8425553138e9e1d3460682db0aae1d4c603844f044a06443a88c0b0e860d2498953278e9e1d3460682db0aae1d4c603844f044a06443a88c0b0e860d2432f84f526271b14444888b0eba1d7c3d0877310820514048859301fe056c02d92e7156530063238e7c87df1d343a98c070ea2302c99385c5162e17040ff874f181a1d0c9959331002a004c4e0894f031e13f4227931317e2154c3059333005e02543b887730eea1ddc3ae875f0ec21d8c40d878f108621cc1f783ed01ea164c3268355082a2fec8d98c010d52130473b53338e9a1d4c603874f181a182c0ff8d01006a4cea989c74d0ea6301c3a88c0b264e171458b8013129e00544e09331265607fc2d1933308160d8499b931316aa00cc99dd2ff14754ce60158006a6271d343a98c070ea2302c2e28b170e9e4c4c0cd867ea66f1d3c3a68c0d0ea2302c5ff865f03fe1d4c6038d011a0e183433f819b16a94cce3a68753180e113c3a88c0b09fa063c3a78c0d005e02543b887730eea1d743af87610f421f1c3c787ef108603d49948a3b009e2d54996c60d05b2079a994c0bd0e9e1d3460687430b320d2419a855705b6164c0a2832b02c603fc0c18ab2a64f07fc3a6875118161d4c603874f181a239c2d1859f265a18343058b5517e24cdc9999329080a102c012802f009a013c4a78a3b032208942ab82db26461dc43ae87a1028a051c99384a509de300423a8006a66f1d343a8933118154cd60238006a6671d343a88c0b17fe13d43a78c0d0cbe1d0c362888f0ec21f04445875f0ee61d4c603932d0c162fc43068b5503fe168c995932308160ebc73581c70cfe4cbe0cd8b16a64700bc026894f03224c8a996c1ff0e9a1d446058753180e1d3c60687431cce0e941d7932b265a21b43af888b26624cbc5ff865f09ea1b12997c74d0ea2302c0ff93311cce0e941d78753180e4cac996886d0ebe1efc99784fd138200540e38b16a6630a4c14a8b17002a2702997c1ff1cce0e941d7874d0ea6301c995932d10da1d7c445875118161d0c2cf86c50cba12aa996c1ff0e9a1d4c60387430b46166432884470882113c5f88bfb129e102c04b8438a657088c1128b170026253a994c1ff0e9a1d4c603874f181a0d845f8860b075e399a993c0ff03fe1d343a88c0b0ea6301c3a78c0d0e86168c2cf8349067a12ac0a5865d14761b1498d813711161834305875f16aa2fc43b9840b009a253c992c2252647113c04a5321844a113c328531f85aa1c5298dc2db0aae1b1438a931791121f2645288a283ff1f243a68753180e07fc58b82230ea2302c14993170c0e1d0c98d86c50b16194498ec86d0ebe1efc0e347c983fe1f243a9874f0c524c5c3a68751181630342cf865d0cbe2ffc25583610bde379a98dc74d0ea6301c111875118160a4c98b888f0ff31d843e081c683ff1d4c3a787c90c561d4498681fe8bbb20ec3fc41ff8e9a17743a9874f0f9218ac98c874d0ea2302c5f784f90ea6301c225874f262e181c6068743068e0cd4330828f1cd61b142f385b7111636ec73e875f10da19440ff820d170d17763e4874d11ce4c6c2ee85b0a6371d343e487530e9e18ac98793170ea2302c6068e6b0cc24c660cd8bd2a62f1f243a6875118161d4c603874f0b8a2c5c98b930f0c554c5e3a6875118161d3c6068753180e171458b87c90c56066c5e993158cc237e2989c74f0e9a30343a88c0b17fe)) (q (ReplayFast.packedGroup 6 0x1c47e82530ea61d443a7874d0b3e16641a1833504ee19dc0ff80c3197211d42728c8309cd23f63a987510e9e1d345f086790e9e1d343a98cd10ea2333c33088fca6b7030c65c4a5b995a296c5f053598e9e1d343a98cd10b320cf419a8021004600948eb82c50a82348c9a9cc3d0dbe33129a8cd610e9a1d4c3cf89e50b320d241a1833500b6061c57b80bf04ee07fa9a6c3a50bcd4d2e0c780f7012a4d1e3c7888d0ee51e7e9a2879f10db1d4c3a68751199e033c9a380d301a2028457b8a7b197207fc354868726a236723f2c7650fc91e7e9a280bd005e1d4c3a6890b06920cf419a80070042008c012886d25ce29ec57b934b26a607fc06c8cb90ace4d343a7874d0ea6334416d8557031a1d0c19e8335028a1e7c3d387670ec61ea445581690e220bdc9abc6d726ab0b1461e53538e9e1d343a98cd105b6155c0c687430b320bf49a981450f3e1e9c3b387630f5222ac0b487110ac21b5c2a08cc4a6a71d343a99351867a0cd49a6534f91621f7a9a6c101057e30f29a5c74d0ea61d3c6688751199e0d0c19e93498cba19841298be0a68f0d2419e93450142052a436c349067a21b29a2c3490686167c07e5343831a040c2b092bda57a05129a0c7530e9a168c1a48347067a101c1e6802900560f24662809f029a4b9c650896514f62bdc02f81031a194cfe14a86c101ee224499ec8470f254cde6e78dd5071e379a98fc029000d383671a8e4d082239a26ddc2db028d35d63a9874d088e10f46504c1d8cc24c7a47ece0d1b760d0c19a8d7504ee23f2592c7530e9a2c942e18c1c964b1d4c3a68b2518cd4cbe98c883ca65b164c994c78f111a21023b0c7610ee94c6645887a8a62703dc5f78146a4eb1f4c43ec89710f9498615c91f2a41307340d052038ea21d3c3a686a50d4e19e42568255048239de2368e0ba43208ea625c7510e9a312a6decd6f1c160d0c19a827b1cee36ae13181fe99071d443a685b90d4d320601192e698fb1d443a68343066a09dc13c85b9189713843524b63807e001a58bc7530e9e1d3458b8b6319a130762e48b46981738a41f08e58964b17145924c0393d21a1c4ef4bd98ea21d3c3a68cd30d0e32fa5d2c74f0e9a166419a8349030e2bec3a88cd30e86168c2cf83b31a36387471a8d6b18da05841c685930d8a4afc4204b638c1e2dea58bc7530e9a2c5a593ce0f240636f258bc60b0c222dd256ac6871aed296e3309208939f0ebc1b248fd84be07fa304c7650ef1087e0a98d1a84071d341018b2718061d44641874f190a1d4c640834706860cd410f93230bde17a41c485b50b66083413c8ba503fe37b40d386091b7236f46d586390d0e0dbe1b782b5a39e16a210fc7510e9a320c3a98c811816080e101802f0e9a1d44641874f190a1d4c6408743056a312c27c844b0b86087c5b1819b17b2198416a828f0d8a22243ae87db04922fc473593190bcd087e10f860d05b207a432892750f8d0ad6101802f0e9a1d3c64287531902004c4ac8191044a113c04a87710eba1f1c15a8bd903364cb45b142b58e9a00544e7801312b21d44641874f190a198415a47dd831a1f72436c02302950ad63a8874d19060a3c3a78c8505aa1d4c64082250322080c47e874306920d0c19e833509fa21b40558a5b0296008c58b875d0fb6228c12482b506561fb43af888b0d821a049728007183a028411c827b03fd0ad63a6874f190a1d0c9308ad50222044c60e8c7d056a152438852618e9a23f417b92e518392c5e3a8874d19060a3c3a78c8505aa1d4c6408225032223f43a187eb06564b940038c1d021e0bdc56a486d8ea21d3464184fd051e1d3c64282d50ea6320422782250322080c01787430b320d2419a824d0fb61d743b8878d0fd60244079832b00b602f40af818715a9080e3a8874d19061d3c642875319020d2419e82030b8617146258b270026256458b819110da066c5ec82d5029e296c1478015139e13f405580f718eb0934956878c90db1d343a88c830ea6320410185c318961714593801312b2300c3a78c8506920cf45b1860d1a0200cc4364b178e9a1d4464187531902080c2e18c4b0b8a2c9c009895918061d3c6428349067a19845ec819b16c62c5c4364203a652080a436c14f14b5080e43693130e9a1d44641874f190a1d4c2cf85ef0406197c63a83af0955080e98987530ea21d346418b27052617bc991820290db4c4c991874d0ea2320c3a9865d26522c9c2f7829304071d343a78c85067a0d240a78a5b05b6155c0c6932f12b21d4c3a68c81089e088c3a78c850e860d1c19a81c70f7a1efc3ae875f11461dcc3f6886d0e2a024c195864f00b6080c1099260a65f1d4c3a68c8104461d4464187430022071c4e787c109fa1d8444786c4a653077498953238ea61d442db81cf0bd14c661a183350b6e16cc6dd8e87262b09e413081fea62733fc0048d469097212c2d4530189de1b128fcc5a923f20efa601c7510e9a320c3a98c810e9e18c460186290b56066c2f48c0b964e17146f34c038e9e1d343a88c83190a2f6498a8bf18ea21d3c33c4bef8f4222943c64bd38ec221ba5aac4fd26352c5e09a81df0c1a00cc02c8d0094631d4c3a88e6b138307742f7494f8d8a0e5c447887110150fbe05980ad146107fe3a987510e9e1d343a1859f181a301c60583ef17de112c27c85c32632300c0ff8b55043e) (q (ReplayFast.packedGroup 6 0x14fc0508d6082471d3c3a6875319a20b6c1f785a306920d1c04f8965006608740f241218e9e1d343a98cd105b6155c1f787430b46166419e8335004e00a420486070c561c4c2ff8541058a4d4a047c34706860cf419a928c811b066c00d408b8e9a1d4c0c68751199e1e3404589e509fa0a5407a408b8b3e0d241a180fd11120fbc3a687510ea6333c3a1808f197213bc045896502ce003c0088b470bde0a4c67f8d470d8604dc046408b8e9a1d443a98ccf011e32e40458be10f3e04841498123168d04863a6875301162f840478cb90fd606343a7874d0ea6334416d874311121e7c195883f02460d0c044874d0ea21d4c66784ef12161d0c19e801b0242001c47e82530cba1b02090c74d0ea21d4c66784ef0e9e33442ab818d07de1d0c2d1859902422bdc2b383010b262f2c2248443040632849a0807b07920e7c21941218ea61d342cc834901aa07fc17982fb187a2f2c03b812082470d243a687510ea6333c277883f0ee21d3c6688557031a242c3a1801518ce11342c992e90126159c662805b15ee033c9738123000d023e3a687530fd61d3c66882db031a1d44667874301ae036457b81ff05120bf4195874d0ea6022c5f087ab031a0fbc3a88ccf0b460d241a3808f0f3e2594007809f02ce17bc02d8d4719fe04dc0b2479f8ea61d34110821d168e066c5ba408f8ea61d34008801512ca08845a3408b8fd61eac3c6874f0e9a1d4c66882db031a0fbc3a88ccf0e86168c1a48347051e1e7c4f2808b0b0a13bc27c8cb918ce4d1406b80d915ee07fc17e832b02da016c04f89650ea61d341108015168d022e3a687530ea2333c3c6879f13ca0a3c3a78cd10cc209044448771031a242c3a1859f06920d0c36086c514b602dc07e8cad11fa001c045816712ca2fbc047809497df0fbc3a9874d089211341018c6706c24d02047c7530e9a0d1c19a822104322d1c5e5801518ce1134904808f00b6082a0b3c00f00222c92045c34906861d343a98751199e1e343cf89e50b3e296c07e828f0e9e3344330874311121b043f587ab05b606341f785a3068e04dc0468cb901ae036457b81ff05fa0594195805b01162fba046c83f0f561d3c3a6875319a2155c0c683ef0ea2333c3a185a306920d1c34381ff01aa2bdc2b3859302ce016c0468bef813e259247ec74d0ea21d4c47e8cce94b71d343a88753199e1d3c668866104822fc46a848fd81a6034465c868703fd1e7e147818d09fa02ac07943ef8e9e1d343a98cd10ea2333c017879f13ca063c27e829511fa2f8452d8bef14b61d343a983ef15ee1e7c4f2818f12160d2419e814b01fe008c9728d53000e30f4450811705ee1d9c66287a90ac205a26a9c74f0e9a1d4c6688751199e23f45f0866105aa242c3a1802325ca001c61e8117198a152436f871094b71d3c3a6875319a21d4466788fd17c219841f78af70f3e279414a84fd005e242c3a18343066a02f405f81ff04f61a0436088890eba1e846ba8a7b1aa6008c00380a50cf2296a6bac18f0aae02ac6dd4d5386920cf40a54ad59aa6354247ec8fd0ea61d449ad8ad50b6e17a23e0c8710f812b569b1935b26be1e7c1cf8017245a025c9ab935b0e9a1d4c1f78af711fa1d44667879f13ca13f4017874f19a2242c3a185a30b320d0c19a819f007e012492e800714f6080c2ab82db26c216ac2dd8ad504f610e405083d71aea14f49a1536191fa0d1c19a9360a6874d0c6625363a6b64d7c47e879f0b46167c1a383350766005c2de809726c308440dd5313831e4c4a9afc79f00394d7626b827aa6b7073447e53598ea21d3435353578ea21d3c250867695ab1d343a983ef15ee1e7c4f281ff017e23f43a88ccf0e9e167c2cc85bd0b7619dc25084e3197203a456a535181424c1a707c32b01ea1fb43c7c88d0f1d0fbe64087530e9a242c1a1833507de383c13d930581b6001a707cc810e9a1d4c48580070e9a1d4c19a859906920fbc47e8275030603fc3408751199e1e7c4f2829509fa063c017874f19a21d0c3ef80a514f6296c2ab82db0cba051498286c087df23f43a6875107de16ec3534a5b8e9e1d343a98cd10ea2333c2cf8343067a094c2538a5a87df07fc640874d0ea6242c1f7800697df29ec2ab80ab1b762fbc0794d9d8fda0caa1f7c74d0ea21d4c667859f0b320d2419a83ef0d0e32e406e84e7014a060a640c349004232021f7c74d0ea61e7c4f2859f0b320fbc05080a51aee139c9ad43ef8b320d2419a83ef03051f7e1a4833d021e052a1f7c0bd11fa06943a687510ea6333c3cf89e5052a13f43a78cd10e860d2419e833507de052c32e8a7b0d82155c16d888711121d9c3ae87df114609ac38882f326ad23f63a9874d12161d4466788fd26a2001c050935915ee036c06e81ff19721aa43438d9d1c1e475c8ec8e8d057230f29acc74d0ea623f43cf89e5017a1d44667829509fa063c9ac875d0f1a03d29acc74f0e9a1d4c668833d11fa242c9a8800701420d240a58a7b05b6155c3cf89e507de1974051818f005e1d0c2cc87a11146051438881030dae14fc66253518ea61d3c3a68349068e0cd4010802326b2082c9738bcb15ee01744b28041007e080c3188b171bd90fbe3a7874d0ea633443a88ccf0b3e0d241a1833d0146028412984a702962f8465683ef0cc2354247ec74d0ea61e7c4f2890b06860cf46b0935126b2) (ReplayFast.packedGroup 6 0x37b2485c33d06920534045874f0e9a242c53f860d1435242e1a492e70b460d1c04f808b0e9e1d34485860d12d62f44652803300c233a2485c08b0e9a2d9c5a88a9316e218e40818d988cff1d4c3a782030c622c5c33f486b9b2a340409b8d4a8fd7022c3a8874f0e9a1d0c53e8a7f1262286c5268a0b1432064422782250c1a0bdc4858a11127a228c3ae87eb10d60cac32882950b86261c00a8a50927b1d3c3a68a7f0e86166438a870f0a921b5c2a08a769217171414987878f0e194247ec39f003521b604587510e9a31042e28b1c907304140808af0905f1d4c3a885b5261e17a237dc347066a084437d85bd0f3f07340dd46fb8a4e0cf41a4814d066a0d1c15f802d0ea61d3c0fc86010c520f343a686fb04221d7c63e81ff0f3e069c6d2479f97e2168c1a38349013e1d340cd879f12791d7e3a6875f144d1e7e1a38335067a07e4293802d0c021d4c3a78629079208443a683cd057e1bec0cd879f18fa1f6e2de81ba8f3f07fc0458225089e064419e8349029a0d1c1a18335042206e43cf8cf30ebe1f6c6be81371a551f6e3a7874d034e49945a28b4b163a1eae36f8e848ebf1d3c3a68bd1178a4c245ca452781161d4c3a8874f0e9a168c2cc8349068e0cf419a81210056009c04f814f0a4e080c223867f17e218c40cd86290b5617fc21b8211058217a40dd8c7d03fe1a9c3af8191044a1e7c01a8ced19ea0984684479f81161d443a7874d14fa29fc5268a1114c6289c14482d105e6171431c92768ebf022c3a8874d12d224f44a485c5034e36ca33fc74d068e0cf468081f90cfe24c401e893e8cff00d401b8a1a8a4f0d2401585a3068e009c04f87530ea21d3c204852725aa19fc315808d0cf119fe1a785a30b3216ac21b83828a4f168c20383ef869e0e7c1b3408b8ea61d341a4833d07de022c0a78a7a887f0e7c00c43e98bfe1bea091c7a10371022e3a68753024632b43d589e50e9e33442ab82db01161d4466784fd052a02a41f4408f9b160f9c675408b811e022c05e87530e9a167c2cc834906860cd407f818315ee04040818c3d198a1504379867e8247023c04580bd0e9e1d343a98cd105b6155c3a88ccf0e86167c2cc834906860cd432f84f5024603fc0c18af7020633142a0853d0dae119438888a70ebe20c424c80ad087d048e3a687510ea6333c3a78cd1011602f416d85570b3e0d241a18122811f022c05e874f0e9a1d4c66882db0aae1d44667859f06920d0c04780ff0a4e32b4091c43f09ea063414a80ad0245149e04787530e9a149c662802b01161f6c29a8539017a1d4c3a6890b0b3e16641a4834324c603f42528af713ca02fc06081ff19721e8427285b1073e0f2c1b24527811e00ac04580bd0e9a1d4c485859f0b320d2419a85270aba15842ad8ca115ee32e40c3842b25fa1392293c74f0e9a1d4c668879f187a1b7c293479f8f3e1f1a3edc7530e9a242c00347c7867a0cd416042fb85120bec19547a186860cd413b85bb04f5149e04780ff076a1d3c3a6875319a20b6c2ab8751199e1d0c1a1833d0a4e20e43b388a126921c423cfc5130e9e1d343d0408f811602f43a9874f0e9a16641a4833503062bdc0478cc502061e7c6cf87a18c061bd23cfc74f0e9a1d4c668833d066a1b5c36f935487d30634091c1430f421d743c680f6811f022c05e874d0ea6167c1a48343087e048c3a68753066a166404580bd0692060c57b874f018232e4047879f195a11cc29f86030ded023e3a687530246023c1f48cad0f3f02b469341238e9a1d4c19a8599011602f41a4818315ee0cf40ab8101187a1e7c65687ab13ca02b409186d705891eae04580bd26891e7e3a68753066a166404580bd0692060c57b8101187a023c2cf83430cff0fa421fc0fd13c90fa63a68753066a166404580bd0692060c57b890b0b3e030405f8cb903fe11cc27382498d4616c20f2c2db0aae1c440b3d3170d81048e3a7874d0ea6334416d8557031a1d4466787430cbe13d438888a3114e22ac3ae875f0ec61e3441f88310f4e164c24d8dbb07d2080c1e28ca1088610fc4b28c67002600445a389e5052603da047c33d066a180c162408b81161d74451874f0e9a1d4c66882db0aae1d44667874306860cf40478607183a1c549818be0811f023c045875d105e1d3c3a6875319a2155c1f78751199e168c1a3833d0246102c1aa8361195a197c27a849b015a279400a81f9033d048e10183ef068e0cf40b381231a01059e1f787530e9a0d1c19e803d0f55048e0fc8b16811f022c3ae88a3105e1d3c3a6875319a20b6c2ab83ef12161d4466787430b46319c27c808f195a197c38a860706ce102c1018357162e389c24d867f0336059a090c6070b460d1c19e802b03f2102458b8202811f022c3ae88a30fb61f1c3a7874d0ea6334416d855707de242c3a88ccf0e860d1c19e808f02ce04845f08661051e307405587110492181c4f281e5000e1e7c01381230f5707e45ba479f8dae1d343a9833d066a0b0c61e82b91b0507961a483430b3e21b407e416787de1d4c3a6890b0ea2333c2d18349068e2c942f78d6b19fe04dc00d8d91013e059601393308243022c3ae88a30f8e1d3c3a6875319a20b6c2ab83ef12161d0c2d1819b16ea048c916865d0e221c543038b1704060484205800709421b5c3a7874d0ea633442cc833d066a0b0461e86df198a)))) (q (q (ReplayFast.packedGroup 6 0x1e4c07a80bd051212d470e8d47121e168c2cf803d0a4e33fc1d98e35014a0504636838b25de2e9235fc3eb0816321235ec2890e9e1d3453f818d0cba1d44669808b0e860d242d1859f068627ac07e86bd0766004400a803d12d62d2c0178225089e17141498095096a1ddc26c8847197e224498046bd8e9a1d3c144875119a6022c63685c3096f351c0068e1c896b1d3c3a6859f094a1fac65942898e9a1d3c53f818d0cba1d44669808b0e860d242cf834306aa4d5c25b8c6d0896170c27c8d471cba20e41cb831d064a0a241498295100e20344048c0d169627ac4588847111a003c07e87a911221dcc4b580bd01b2035435e8095197e2bec09b84b502d112de3a6874f14fe1d3c3a6875119a612dc260c293052a2d2c00a89ea896f0e7c9ab865d0e9e1d343a88cd301161d0c2cf85990d7e27ac27e84b70b8a2d2c009896b044a113c4a486c10d02138c65f84c1190a0d8465980ad1a86222469e44c1831a155401a80950ef21dd43fa887110921e442c984c101e92526045844f044a1d3c3a6875119a613f40c6888b1122223442387730f26025407b8035015a32141b08cb2896f1d3c3a6875119a61afc4f584fd073e4d5c0c6865d01161d0c2cf85991a8e397436280ad11162244659888d108e0d844208793190a03d42238555017a12dc451c4e5197d1afe1cf9357031a19743a7874d0ea2334c0458743002200544b58b4b044a113c2e28e5d1c6a222435f888b0cee22341b08773190a00d404a48898e9e1d342cf85990d0212e42718cbe9073112c2e184f9129d20be3a8874f048219e23f5cd471c3a123472e42d985b230323d3c74f0e9a0d242cc833d066a00a41e6802b057e06140a68c430fd629fa3b1c5b30b611d762d18599086d10863a7874d0ea2334c2cf859906860cd4273827b197e07fc34380c51aed0bee2ab8dbb12ae1c5201ec42105f60d3c998803c8df71364072403d938e00f40ff8c7d09df07340cf4167869e0e7c1b2403d938e0954641803d26ae13bc1018b1702ce13be2d184070816180437d41678ea61d3c3188dbc807b095464183490686167c07e833d029e271c32e808b0ea21d342cc84e702ce0b643ae860d007a29f42778a6e8ebb1d443a68b7916d613be343882e807b0954641859f0b32139c32e89c7067a0d240a7834301fa059c16c818f084203fc1a787530ea21d3c3a68743007a259465e80ad018632c46b784a50c621bec1b085ab07090b663a7874d17b220bc65f403d89fa0a1c0c7808b0e9a1d0c2cf89650aae0b6c4a480ad0e2a17142e188a311561d743b188890f4e1b040a2868716d632a459e8c5b006600f4252801306c225620b3c08b0ea21d3c3a687431352261c4f489eb13be20e416c85570512183427781670e29271e1a48343069e0bec210859f000e028407e80a50ea21d3c2cf86790cee066c49e84a492d3480c241867692cb155c16d87150286255e4558953908e1e9a4a4c29516a924f61cf801c90731d443a68c02905f030c6bb4421a3ae0cd419e82c3084120864108a77149a041c505482190722b1c0818c368a4f33fc6c881371a8d108617d834f0ea21d3c2cc84210a4e14fc90686768a4f108417d834f0ea21d3c3a685990dee180c33b920d0a791086210874f0e9a1be2210c33d069205343a685a3068e0cd429387ab186e108404f92e712a62b1c0818d0d00ba08443af44218e9a1eac61b833d0692053429382fb0b3e16641a183350842367c4108d8b0a3e36343d880fd030635644e38ac7017e03040ff935d185d20861a787510e9e168c21583d507b616ac30083830cee1d9e1b0840a8843016c3a6874f18860b6c2ab8c370cba0dac04587430b320d2419a8103158e060c3d8882f1cca1c4429085191142396c3b3842b104230942208420905f148c67e81371a851ec61a780a323891eae6c18e030572371a293c74f0e9a29fc53b8a4d0dbe380a17dc65d0e9a0d241a3833d066a149c0a683cf00520bec0fc82bf10d60fa43d8882f0f561d7c03b893d14ee293450581071b0524f619e834703f20cd415f886b0e9a1fac61b8ac702063644987886c8f570cf419a82bf06920534045874d0f56252461286391a0624f46cc4949867a0d240a68335057e1eac3a6808b1b06041464d86391a0624f609b8d4e8f571d34045874f14fe298c53b8a4d0c721eaa3d8c33d066a0afc014886b07d2016c3a7874d00f201ec3af87b114fe282c53b8a4d0dbe041c6cf43e98e9e1d341f4486b8e9e1d342cc85410bfe1bda3d8c33d066a0afc30387eb031a1d3c3a68743188630dc563855705b61c542b08301020622b40b587658eca1ec23f5c74d1072360a17dc3cf0052016c19e83490a4e053432e834f0ea61d443a785a30b320cd443585ab0cee24f430386310bfe4b542a082c507060e14038807900f61d7c3f58cf3031a022c10d87510e9e1d343a1859f06920d0c00c80fd01b207fc4a4844f0066024c5bd8b790eee0b6c94b82fa9293022c3a8874f0e9a1d0c4b4896b12ae0a242e184f9263524f6014834f0b461024101867f162e01c47278d0107060f8c1cf8e1e90d700a419e8349029a1d342d186fb0812080c33f8b1710d601c40378a2701161d34739863914c51bee3a9874f0c550f3e19e83490a4e05343a9874f0b460d1c19a809f0df600b433f83cd07920f3c108890b0c56) (ReplayFast.packedGroup 6 0x66c5bd41218e9e1d3419e8349043e053c53f808b089e0224144836b0ea2334c48787430b3e0d0c63680190036170c27c80fd03ba149c1ca80a1101a001c423812110e64c8210fc08b089e08940c8828906d61d3c3a6875119a600bc04a87790eea1fd44388849101e1e4410f8c6d0b8613e41ca421f851205043a7874d0ea2334c04587430692167c2cc8335073e0e942558cb309ea12fc24a8d211cd6389c2e284931696164c00a89eb043e0a5416c80f4892b1d3c3a6875119a605042cf84ab196612fc24784951c3638743598e29098316e48ee44bf9aa234e456a848b0b7247746a1443387f20094029442189fa113c11281910b8602541cb87790fea203a20dc0a5260d0a263a6874f01161d4466982890b8631b42e28b4b002625ac0e6841a85131d3c3a6875119a60a242608289044610841d784330e9a1d3c2c5896b03221e4c42387770126025425f88750fea1f143ca81dd169512fe017808b0e9e1d343a185a30c9e194425f86070d7e38523cac1c5034a106a3c9c74d0e9e162c4b582890842088c3a88cd30f86106c0d281d316960a4c0e2458b851210841d782230e9e1d343a88cd30692168c1a3809f002600445a589eb0526063c27e858b0f2a32cc3d38b7b009229fc05680f70d7b1af43c947a78e9a1d3c642814101161d4c0ef860f0c6239d470f84951a951e560a0859f0955162e3a7874d0ea2334c27e802f0282167c026804b16f629fc16b87cd092302b42a89312886705043a7874d0ea2334c04583490b46167c1a3858b0b12113c223896b190a027c0098011009a012c0178b4b13d62dec53f829305ae4c4c05687cc88430a24111808b0e9e1d343a183490b46167c2cc83471a360ecc71a84bf0842193c2278441088e25ac6528c85013e0fe421944218512088c3a7874d0ea2334c437887510e21fd43e2842113d600545a5844b8526071a210c791111e337c71a874f0e9a1d4466987430b3e166414a84fd0d8603d434084c3017a1082111c08b0e9e1d3411182251696004c4b5428982821d3c3a6875119a6022c3a18c6d089613e414489eb092239ac68d8e351a8e12541cb880d108e21cc25f864f236a08945a5800f12d512fe3a7874d0b46166420e8806892b05043a7874d0b3e0d5424b87cc89231d343a7828913d61d443a985ef03a6003c4b5841b8b4616641a383350f4d0a263a8875313821d3c3a6875119a61d0c14a8c6d09f20a2405e818f01ea1e4c42388910d861a04045844b0f2a1fd440783951092243c1a485a30b320cd468d84910b26125420d84bf15f6329465f80dd030a4ce421944959a361d3c3a685a30b3e16642b585670ac2056c6528cbf19963644219853509c51246045874f0e9a31b4225875119a613e405e818f052a03d43ca87f5101e0e5c1aa87430f26211c44886c50282167c24887cc85131d3c3a68c6d02820d242cc8335030e2bec9a289eb051239ac68d8d6b02c21252403c439194912560c5874f0e9a1d4466984f90116170c22581410e86167c2cc8295018232fc27486810d86222c4478891111a21c4423884110161e4c2c9839701ee12541aa87cd895632ca3d3c43904261d3c3a68ca501162f4431c874f0e9a32945e880611a3d12d6423877687170894227809085b3061c0b08afa828305042e0865d0e9e1d343a88cd30ea61d0c1a4859f0b320d0c19e833526460e2c1d284b5029e29fc0c687a713d60a5427e86c51122211c3c980f5017a1f3400985e90b6613a413f82d88f9b077400b47a78e9e1d3419e8349096a053c53f818d02820e2c1d785c10ea2334c48785a30b3e0d0c07e8011002a25ac5a586770526129405180070f9a00d464287a725a91f36045844f044a02543bb86bd908e1f0c0e344b582820e2c1d793230b821d3c3a6875119a6243c04587430692167c1a38343066a00bc25a89eb01fa004400a896b169619dc0c88225089e0a4c252809501461ddc003884700421f0c439820b038a193c9328bd0896b00bc0a085c10cba1d3c3a6875119a6022c3a1818f052a13f4362888b111a1dcc25a932512d512d63a7874d0ea2334c27e8295031e19740a085c10e861b1444888470f2603d405e838b074a1d4c1a4859f0b320cd404b8013030e17a457d85b3018210862748cbe87170504144c7510ea6270210fc74d0e9e27ac48783490b3e0cf49a8814b14fe02b465984a5014613640038c8101c9050619e83490282053c0a5802301fe19743a7874d0ea2334c487808b0e86167c2cc8343000e4b9405287df022e02846218afb199603f421082f7031615844f58681052a13f43608677110e129445883550f5220e40b48c6d01820e7c451414185121d343a7882f17c629fc0c6865d0ea2334c487808b0e86168c2cf8343066a1af414a84fd0282170c2e28c6d16960ecc009803d12d600bc112844f012a1dbc3bb87751162211c43887cd11221e4436080f50d0202f410f800719022bec06080bf197e30348d9827f036232940d28bd100be0c0431c8204843f00040cd805082831d3c3a6875119a61af427e8295051229fc0c6865d121e1d0c1a48599066a351c25a86c5015a224465988470f2603d405e8141043e001c052847703063644665810315f5087e3a7874d1902008c0108afb043e36420a0c74f0e9a1d4466986bd09fa0a5453f818d0cba1d0c3628891108e)) (q (ReplayFast.packedGroup 6 0x10444588c9b0dba32624a3ce73082238e2447c725111d243e2d58e031bb6360c2928df307a2496c409c81310fe213c6f992fb1bb5242e2d6836491631d3c3a68c1f184a1b6c61148a387c2361a447c74d02422f1436f8b94911718d44a3805f154522262d185990b7a10c2437c3dd23f11f165ac86dd16dd0f4631d863901150f3e3a9874d15ba2b6c31b8a9a85b316ac3a9874f079e0f446f6862907ee0f746ed8df30bf60b64689875f883247e216cc7530e9e16ac1e88ded0c520f3c1fb8ddb1be617ec3e28347067a0f74679874d0b4616641a18335004e360c3af8da50b7a16ec6ea84311bfa10441df881510ce1e6443782d90dea0aac289922b251921be6c18ddb0e9a166470185410a4a1c9464d475f867a0d243e28027029a360c3a9874f0b560f446f68629079e0fdc6ed8df30bf60f743a885a30b320d1c19a81a523ae083470182c50a8214941e08811112e1ff43af87251bfa16cc2dc8de71baa10c42088373192a170c64b475f804e1d34045875f104218e403c8c9a901714942fe91e8900f31ec63c860d16c119fe2d491cf06e50f461a387c5067a181c0fc83cf0b561d3c3a6834906860cd46f983d1005200ac68982111b060534437867f079a1bd44858e030e4a37f42dd85b92526375420e88068cff344c1a383490b46027c19e860703f21d4c33f81671baa10743e68b4d0c6e202c933486f805216b42d18599079210e41bd836487a337cc1a3833d0c0e07e467985ad0b4616646ed840907ce0d941e887cd06f610c23e6c2030ea61d3c3e68c6e87a337cc1e884111bce087c6ea47cd8c6a2d7c3068c708f8b0f3c2d18599068e0d0c19e8335004a00846ed8d131be610dc10884190f8a37b443786471bce16dc2d987cc90df32043a9874f175a2b6c64f805d12be010401f8c6f101718445b247c58b561d4c3a784030c510f3e1e780211a2600946ed87c51bce373c3a9874d0b46167c2cc8347066a37cc21b82110832202c6ea83b3071e20e65cb8c4f0c6e3132405c34700420cd41088343067a16f42dc87cda5261f346fe43cf8f8a379c6e785ab0ea61d3c2d1834706860cf419a8cf3079e376c20383e30c52080c6f681f9101616f42dc8df3252608346fe864717461c949328e03004e475a405cde71b9e1d4c3a785a30b3e37541d9838f18922d6c3068c4487a31d4c3a785ab0c5237b41018347066a37cc32384110c7637545d185bd04190f3e3e28de70ea21d341a485a3068e0d0c19e8335005200ac04f8d13029a0f444058df3042210746ea85bd0b724a4c6fe926523ae380c3928bcf079e20be3598df887a30cf41a4802b029a0d1c2d18029013e16ac3a9874f0e9a0f241e886290dea07e4701867f0b4616646f984390e4a203e2dc8dfc9017360c689834925ce379c6e785a30b3e0d1c19a8df30422201c6d285bd1baa0ecc1c78a9912a9201e1a492e7067a0cd493291d71536287c162810117111f166e7874d0b4616641a38343067a0cd42da85b70b6608346f98dd5252637f43e68cf3100e376c014802b1a2610e493291d7083a1f12403c7530b4616641da841107c610c42038c6f040618dc5d047cd9be61d342d18599004a00840118ddb086e344c93291d708321f165d987251c051eee0c680ad052203da3d4c22f013d1e9e2fd8641077e1e5640b88688f2715cc3a047798af2138a3bbcb8523da2ef23bac4590b4d193e3a5864e8d7f118404f458b8cea1c72293c74f054619c4368414f832a053a27ac22f03f10a6e16d8712828316cc94e40d981b20a6c0a044bf8b2e102224ac5010aee114c2d344938b264cbc0b64447832200d42aa814687d3063416b8033028d0e5614a84fd0447164c99480f28283141407e409b8136075400d412184460484010805b0e9e1d34487808b06920cf404b800712d605040c88225089e024c53f876f02964b943ef8117116203fc6218afb19961ea417b856102d5088e3a7874d25fe29fc0a0c22302821d3c3a6859f06860cf42558cb3072a02dc1f443958e9e1d340a0859f044612ac659875119a60d0c19e8d510cc60fa2111c7530ea2088c1d789c085131eec0d642238242016c0a0874f0e9a1d44669808b06860cf41448cb309ea0e542e185c518da2d2c0098015044625ac4f58191089e024c14a877510e21e4407b80b307d3094c5f143958e9a1d3c1448cb30ea2334c0a08e6b0cc648b45f14289872a351c0a08e6b0e9e1d341a1833d05110e561ca812100b605043a7874d0ea2334c487808b0b3e170c2e28c6d16960d840098223190a001c4b584470322024c3bc87f51092129c23a8477197e332c2a392e8872b048402d874f0e9a1d44669808b06920cf40108027029a29fc0c683950b8617146368b4b0026088c00a896b13d6113c14a84fd01261dd4438879101ee02b40558cb317c60d840cd867e872b1d3c3a6812100420cf41a48027029a149c53f42d990d60fa2144c2531c12091c5f1421f8ea61d442da921e82430a240a0874f0e9a1d44669890f01161d4c1a485a3068e0d0c19e812112d6027c10f8c6d0b8628c416c84950b6a179a16cc365009a094c0d1421f82821d3c3a6875119a6022c1cf83a5002612545a585c51cd5048614481410e9e1d343a88cd301160d242cf833d043e053c53f8121073e0e942558495196639ac6a88d07016e17140198be31696) (q (ReplayFast.packedGroup 6 0x16fa3fec7510e9e31a436d8c5e8247028c09147b38d661a32319c0dd12b2037c2d592530ea21d342df8e351cd239c472686330db60f0c40888970ffa1ecc1bb9217095a095435448818a6a0f6a3aecb7f0ea21d345d98685175d11a64338880824f219c44d40df81ba016c1a38335024e16f42dc821301be12b45a78b25024e16e42de8343066a09e21a4c7530ea22bfc5d785c51759037e06e805b024e16f419a8347042616e416c85ad0b561d3c3a6859f0b320cf45a78007069211a41bf84e701be028415f86f70f562a8a234c0dd0b7a2d3c02d8335068e084c2da846912890d261a48599066a0614050818688d3037402d85bd066a0d1c109874d169e2f043a88bbd0ea62eec2dc85b50b561d3c3ae837b1732170c7348e6d0e4a39c437a853923ad049e09385bb16460d1c093833501ba016c108859f0b3216ec27185a3087225ac23481b51be60f4420e87771c8511a62cc85ab0b5a168c06e805b024e10e416c859f0b76138c1a38335042225ac4ac83db0e9a1d3c4f486f70a7e0f5c2db84690ea22c0c44483d107660d8474080070cee028448749e981ba049c2cc85a300b610e42cf85bb09c60d1c19a821112d62c4c4ac496b8b7616dc3a987510e9a32346498c8f12d63a0473486850b8a2fd40da8b2a88d338d420e8e68824f16ac3a7874d067a0cd423486f70dea0afc093894888d311a452689e9067a0cd416080dd169e016c1a382130b32168c21c82d90b5a16ac3d5853f17120f6c4ac4afd8ea22bf2592c7771bf92c8e5378dfc962716ac3a7874d067a0cd416082bf160f14e437a4a9f8ea22c8a4a2c7530ea21d345d48bbb17822ef454f863500be39a44a28b030b86004c5cc495992b22c9471e4b058b8a39c2234c4691bf92bf65828b13160e170c57e4b23964e2d042e18b2288d3167c2cc84e301ba016c1a3833504162d3c537877704aa16642d180dd00b610e416c85ad0b561d4c3a8874f0e9a2ea45dd8bc1177e2ef431a8db91c7a39840d784130f72394c41d83db1056144c23484830cbe19dc73e4b4f9b4a08046f94a6f9bc212e46ea48898ea2222453749598832107471748898ea222249238958964b104c7294b218bf62d3a537c88918ae171459049c18b720cd41a182790b6a0df426c814b164a29bc4e04b458ea21d340458cc90b8a2d125c8c5990a82029429d4b8f8ea61d3c0458cc30dba30c25c2c5f323fd2c2e3a8874d16152e0e289847096f70ddc3208b7996aa1ffa5bac5f90e0648dc3739271109d20e63a9874d10712dc63a7874d1922324c36d8c8a96bf1d3c3a68c5b18a61b6c62c4b5590fe21925a8c5f90e4a2cfa5a6cd911c9a2d262fe852507852cfe3748b39a396226259bc52314f92c9e3a9875118ba33042e48b3e949b1d443a6859f0b322932582c7530ea22c12592cdc11ce229bc56ace1104be35ea53dcca3175e18dc64e496b8ea61d344b58ba881bb0374531c74d0b561d3c37a86f705b216b497b91d6949b1e8427286a8921f167c25387511cd238f47308d4f1cfa243c24786b3194d243e25c84c31acd22263a98a4c905f129433b45c78eee39b20a5ca7b1ab62c9c1318da681bb0d1c19a88891a2603742de820d15a903761a3833506860cf42e385bb041a380c6f985f90ea21d3494a80dd0d5209543d089e90f5647ca06ec33d066a0b041a383430b764a4c3a683490b321a8c4a4890f0142028c06e8d830a7e052c4178820921f0d1c19e8343066a4a541608e030b3e16646b084e504be029423c87ab121d20be6f0833d066a0b0470187530b32360c29f87ab0a4630c431b8b8c8b8f37546f98e030b561d4c3a8874f0e9a168c2cf8dfd0e4a022c53185b71bce191c6f686290c560fdc6e783b3071e171c0cd8c6b0cf220ba531cdf314c6380a58ec80306ed293659b924718a9171e3a8874d01162c9452685c718d52c5e374927308e12c0e3a9875116052c4e2e285c717392c165e38b050b922e6a4e0c9c11cd92c46050816f01d52c0e5de8b030b8a2eea585c47901461e843544adb87a21d4c3a68c210c6e309256ac2d90b5a16ac21583db010e498c0034aa38ea61d443a68b89172a2e445c78b7d0d0a18d47404a99897229f6428847094df1d4c3a88a6f24962fac2e28bec94f72c9c13082671ac529be3a9875116222c4c2e18b0a911f48740d648898b561d4c3a8874f0e9a168c2cf888f1a26380c6ed8df314de16dc2de85bb1112379c6ea8dfd08221c940458ca30c8e170c3598ded189e37e4314930b076529be6f98ddb05b2168c2cc834706860cf419a9293041a29bc2dc8dd5086210444b28d610ea60d1c1a1833d066a4a543d0825f03fe2fdc5bf4a6f9be6298e6fe872514b737f41a3833506860cf49499315252929363a8874d164a2d22518c25f23e5190e392864293d302844a447778ea21d343bb49c78ea61d445d78bad0b862e5a4e0ce691ad638243928daa92d7324c31b8c8c8eef1ddc4b586850d062e0a4b5c74d0ea21ddc0ff8687178125960b7808690c7225c431495fa4aa06ba4acc5c31671255e7438e6326ae38a242ac8550b51255634486e8929f12b41bb494985b216b4003490f8e9e07fc5f286db17cd22c637086df0241223e2cc8347067a0cd41628541121e380c6ed8d830a4a37cc45885bd0b7208344478dfc916337cc6ed874f0e9a168c2cc8dd50862) (ReplayFast.packedGroup 6 0xd8a140c47b095a2f6213ec281065e09f2585cb0b06e5337e083806a99a7098c8f94ccf89424b2a665c0ab01ed33161ee8368998714ac2d34cbd8dfa1c8419687409973217c4254cb189420da2654c4131639329e120823a994710448fc4ca188aa195a64dc3c319334a1c2374c978e461a3a64ac6470b9d323e09581950b4d2ea62908ba899170ebc9654c85890611ba63ec3a5070931ee13380cc873b16d41ce838298e30ad48dd4c6f88220dc2636c39f0709319e13381ae98bf1ebc1954b25964a220a5e2c2b5178a317696584831845316e15a837498af0f848fc4c55a59613fc2d34c538712313e24192ca9897144c1e04c4388de0f742418368987b0e7c1c14c2f8382067a612c6b30cd5308e59285a89843104c8f183be983b0d941b48389181b120c601c37517ef48fc2364bf583be13ba5f8c52123d12f8e15d8be297df093c0e581a097db10348fc4beb847602cc2364be7848e08ea5f1c2bd06952f86177814e97b34b2c5e2c38906e92ef6120867a977722541e184ad081a0e1a5d7c52107060e1420684ad17530f0c9438894974b086c6ce4ba3891e091c73b4ba1881a0e0a5cec02317330d340034b978d662e26426887d0d192d3e16f81f896833b440048fc29657211445b488b84c608fc155888a964f003485d4b25a44611b2589d1e1077d2c2e1df8b0787120f741b24b03a50e0f02058c0b901622bfe11d87850195262e1a79350914b0f9c1df48978fb2206244ac52108e122365e9884091171a3c23887230a261bfa43fc2f9259121e631d888a83cb1d1c0f24395831e0e5217dc18d05f51f7616987dc90ef1d1c98d48718e924cfa433c18d24f5124627b849090c3262c96845c7949a171a3ddc4f70f750a6e3a3829a908f1d2460e483b831a36ea406c75125d51fd63a892a28d8b1d2436246c38e921b0a0a2c18d0289050e0c68142828f06340a3472f8e8a1cba398c7450e611cb63a2872c8d831d24360470f8e8e1c3a04ac191012902460c880908ca31d2c32840f7831e03da078c18f01e103ce0c780f281eb063c07a47118e8e1c4238ac7470e291c363a3870c8e271d1c389464d8e9619323e7c7f50f9d1f9e423880c8f5f211c3d747d98fce1f623cec7e70f391e6e41d879a8f1320ec3c4478190761e0240ec871103920de4468836906322344184809911a20223f0c88d0fc1206e452881a90b3219c43c479990ce1e6242bc87f10c1214e44b88589093225443b4843912a215a2d4c8530b51164e42485929083210c2c9483f9082164a41ec83f0b251fc641e859286571fc419547ef8fde0caa57ec34d23a505a60c5816882d7062c0b540938322024a0b6c18b02d922062fc88808d5b180c35647938e9a1e4a2c5c74f0b152b6e3a892aa8f5306643d446bf83321afa1c5c19107152b563a59320954703746254a6387a2499a1b2c34d06c9027e0cc809e829306540a4414d832a0532526c0dd241d0f5e1a883d6830f064c0c341838326060a32cc7530cb1195e3a986568cab1d4c32a4369869a0da223ec35308f911ee1a9847a86c70d341b14385869e0e121c0c34f07010e0e1a7838288ff0d4c23f448186a612021e9c35107a50f6e1a883da81fb065c07e43d586a20f521ecc35107b11c863a787208dab1d4436a47418e9a1d02369c7510da51b463a886d08d9f1d4436749e98146471a0c0c193030106160c981848e7f1d3439f473d8e9a1cf238fc74f0e3d1c763a7871c939f0d344e740d9832e03624e0c0dd26b125ae17592b88fdb0cac3f687bf911a1efa4b2c7010df91fce1958593242a1fca4acc521078525561c483728fd31fa4195494986561fd43f949458042025c02a4899814205bc97c484f812e0202415c5a923e6214c427883b10fe20ac44c895508e1243e2fe85f5224d22062f9914a90cb009c4b2443b8972220221ac5a92382219210ac43b0b2e10d2107c20f0662085244dc3e123f522262fd83be8c8717e432148818a3e490a407c4bb23a11e8629091e68eef1d443a6808b1946170c627476d8e9e1d3437b475d8e4a022a356c74f0e9a2c1a319d1cd0fa5171e06e87510e9a167c2cc8343066a09dc27286ac86930e3c1af42d98a260aac90d41b381ba1d443a686a70d4a0954256895e829720ec3b6412389860dda06fc52308e103761a38343067a0cd42d682d901ba016c06f81230b7a16e4109834904f2052c00380a514c62d3c15f87ab16f9048e06f82d90b5a4bf419e833514c60b042cc85a301ba016c2e38439024606d40d985bb0f562a8c56d8df28b8f037402d85a30b320d1c19e83350416298c16083490f4210e45a787770e9e1d345c48bb317622dfc36e8ad51b810d2606f80a31291048e4a48347066a037402d83490422048c06f434981be037402d834706860cd4105834914c618cc2da85b913822d3c13c85c68c6703745a785990b46016c21c8347066a082c06f82d90b5a16ac3a9874f0e9a0d0c19e82c1101e22044ac8bb317622eb45c486330dba16cc74682790eb9203e19e8335058203745a785990b46016c21c834704161eac4078b888c6718cc6d9480f81ba1dde6ea841d1be50d263bb880f068e0cd406e805b04162d3c2e080df05b216b42d585a30b3210e42df834912b20f6c58589488eef0d1c19a80dd00b6082c1a1868104f222245a78afd06fa1dda444c6810b82))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac5af8c110eda20e41a383351826270470187fd187f06c41064c13807a21ac5af8c110eda478c06e85991c5214ea608c0dd0ea21d3c3a6833d066a0aac16082bf0dea1a9435385130a6e12b412a921b1bc12d7e1a38343067a0cd494a486b807a478c41c80dd0ea21d342cc8347067a0cd42ff86a7042208340d882c11c061ff429d8e1510d52d162cc84730a752d0e3a8874f0cee120c06e8de12406371a01ec7510e9e1d345a1803d0bfe2d1437b86f50cee19e41558513090609049138dc6968b48345a1803d168a17ec6f94b458bfe03743a9874f0c520f749448df91b9e122c3fbc7f706bd00f601e8e02968700f470192531bc12c6e0e08da490db1acc72a47fd8ffa21b2537d25f107121b643688b116891ff63a987510e9e1ff445886db187630fc2e28b1a8ffb1d3c5c7868b0b8a2d0c36e8b188d171d443a78cc70dba30ca01ec7fd0dae17048f1883903f603741a383351bb637f42fe868b1bf208446f9924714de0d3c01e8021000e2e445af8387081a2f6621a864296e31d443a68cc9116231025afc6d70f8e1d443a78b5f08ea19da5afc6d70e9a167c2cc84e71bc2059428f87ab186d29be36b85a30b3e16641d98dd508624d5c208853b09c629bc5b8468ba3c6376c2fe922f0d6620e48ff884d08d2214c34585d104aa070406e8347066a06f410647fd98a2478c6088b5f01ba0e141c1840d0dae1d443a7874d0b32376c6fe85fd0d6647246348c6b24721ff436d83bb0a7611cc5ec4c119bf21b5c19e833518222d7c60980dd070a1d443a7867708e61b5c3a68c6318c3491c6f94c1381ba2d7c41c834f070a1b5c8f1859f0b320d1c19e83350a76139c95c8c1318c20b1295cc6d7067a0cd4608c2c1182131860b28210982322c43a7874d1821304e3a7874d181e318c36e8c609823304c36d8c1096bf31443a8874d16be37f43598c6b245f1c946f94b5fa3c61b5c2cf85991bf24d5c29d84e316462d7a628d1e318a2376c6e78df90bfa212c8ef92b903ea48ba95cc7530e9e18c499d83dd09060d7a628cdfd0d660d1c1a1833d066a373c628928c8d5b0cf419a876d0d5a0afa959c38f0cfd296e40183729073296c300883925570d3c93352a38916308a94bc201035549ee245846aa4ef2a8c13b52538bfe494a933c0dd0b61296e41c8a5b24cd496e04b805094b7296c6f952258f9220f2641c5e71bcd2f0e92d868e94b71b5c5e1924724ee296a5e1c335067a0d0c1a392951bb61b5c160883901ba1d443a7874d0b32130464186a50a76378412a84ad0a3e2e3c90d8471105a1f6411d82411786489433c8df8978718dc5e1527781ba1e7a933c34f01ba16c42ff8e0294f7087c6f343d187a21d4c3a8874d14f529f628f8a7ca4cb18d45e452638d661c9492ec68b24b711a48ff51fda3fa08ea92bc6b31809492e40b83be97871b745e152479c061c946fe52378bf647e2918c3c9000d48b66fe8de70e4a4c8c52d52258ea21d340908cc90cc2197c90fd2250475485642688530ba1483e20885fb0cfd2f1e92b83be90731d443a980dd178e20e2906d1e31bb539363a8875301ba2f1e0ee85e89073478c6ed8df31072271e2088dd4907320e42fd867f1ba920e68f185a30b3210c41c48dd5082220e44e38de69073379c2d1859923c610c45318dd508220e242fd88390eee2f1c7018bcf8db6479a5e3c34d01ba4a721e8c3d10ea61d443a68bc70c6a2f3a6a7ce4d1c5e0e3c70b48399a9e167c2d183b30b32478c2188838a3db391c715838f1ce1353e7118b9f801a353a5cdc601004a0fec1eb4839a66e1d4c3a6883907a22e6c31a8b9ea3c71d4c3a786012461478630083d6a3bb0a7436951d1813e08cc00e51cf85d607e28e5c22b0cad2b4e569810114b1471e18a8184a38b0e6c96551c18c8e32e430a51bb8a6e029423f51b58d6617328d9c5b51a1932862da8ca09d4b0034752506b88220efa7c8c4b906ed3dbe0068f909e7f073c6a981bd03420a5c78ac30f04f535ae6b58d69069505ce0b98209010d3c363888e858f924b3a73ac4bd08d939ae32385cb0d0618f2650c1dd074a34340cf838304623282734c4ad090611f271ec369090619b271cc537014a1202617c1df185d06760ce8e3586720cfc1294e2986a616c270dc263047d106e1a9841a9c2b0d4c9784dc185ca089c1a54dbd801a3ef267accf50ded36ee130823a8cd31acc3344db98b4a06540cc840500a536ce2458fc49b57142c07e4da78462195a6d2c2410341367e8ff87d5109a46f46ccc2611b1b06b40e08d8c99d347242d49239100633a26cac1dd0341364623487b6978b12e45e24d8d994e06826a9c5b71aa5361e835800d1f5135f679f800d1e1935ee38585490fe535de20983be9adf077c0cf4d679ede003478e4d638a4247aa6adcf6b001a3c5263dc4bd18f5356625c83749aa7073c0dd4d51a5661cc26a5d1c90b5248e491183bf08da351e2068d3d895a0e025ddc521239216a491c9223177534e625683868cb7196c11a8231033d34ae69390ba83b7076c127c24f0341349e0068fb89a3711743d44d0d83ba0e942f54d098d6219da585d1c90b5248e45854d078822048a681c513090212b48dd4b0b90062c2a67ec6fd0dee0c4c3c942e38dfe1bd4171872099eb0ba43904ced853a1b42675c0a31f39312e1ee8c4a99d3104c5854bd987ba) (ReplayFast.packedGroup 6 0xecc1f58e2707c2300462243eb8b4600f4202859f0b820ecc22287530ea21d3c6228c49188e171c33085c516b60fac5eb4705807a37b46ed81690b8200f43a987510e9e168c2cf8705121a10146e783b307c231146238b5b0b8a4c3458f490d9baa1d443a793571bc22d0c33b8b2318191c166ed85f702d235bc0e087050b9e2426429884c8e0b191c6f945c78ea61d3c622860d189113e625c8c2287d7066c58f436f8d060dba0b4c3eb068e0cd40b485a30b3210c46f983d1042200f48db83890b821d4c3a884f91c9e353c717864725963274241870523fe0db4204882908da32dc57e84751c9513e64e3803d0ea61d4464e86471bd90fae6f9877702d20e2432383eb09f2213442985cd0382167c1a18dfd003a2a8c07e44f981ba0d1c1a1833d066a191c5d091c9109a2d54429887d070a4b342e684ad03f6070434681bb034e4a4a1abc263171105a60b48389007a03743a8874f0e9a0d0c19a83570a2613e42e3890d121239ea486c5c709f20d5c0b4838907d6243472d80dd11462fb41c1490d8a2603743a8874f0e9a0d0c19a89098df2242493b86a692130cf419a82bf01ba168c2cf8599121229bc21b83851c2a139a484c34f01ba168c2cc838302ca10da451c3dd02ce1722436c20124dd214604b88fc90731a0439745c7871213e406e85c7070920be16d87a7806a4af23b6c6f91c051c1e19e8021004e05322e3c0dd0d16073406c81bc89f30d5c28985c1071203743a8874f0e9a0cf419a84f90e0e1be437a86a70d4a16bc15f876d0b8e0364345476d807a168c3b6935108111db61c48365266d1ca625392ca8e4f2bf468f470789f217040b48389007a03743a8874d0b4639ec72d91ed1c8e0fac1a692cb09060d941ee84090e0e16c435284ad08ea30848ea8d228e0f391c73291ff23f220a41b6846c89f3170c04581690712170401e84f91cf647b474683eb25961acc341848323fe3a24414935708da399227cc74f06ae144c3a686f51baa170c04585af09f21a0c35985a30b3210c42e087530b3e4cdc6ed8df31bf210449ab84e319191c161c483651a9d13e62d185990862170c04583570abe13e40b487530e9e1d0c6718e591c863a049098391249a327c1ee85490f4e211418188b70e5d1a2e0e6801c88d7053c09443578eee170c1c483eb06ae212c42f846b0c250d5e1f5838906ae11ae1ee836508d5172672d83e11c5511ae6ed844587c2373a1f5c5f70be6394a1abd1e90b860e2401e85a306ae1014965848307d639549ab91ff0eda392a1f5c48301ba1d443a6865d0d66198472c86a5095a0fac725885108d50fae3a98343067a11cc1298bde86af170c1c485c101ba1d4c3a8874f18f247fc1b288291a9e385c1c284ad06ae392c26084730cee21b472c43578ea21d3c235927b090617220b4c3890ea21d3c36b868b01161ddc2fa88390db61c0c0b4835707d611148f485c98cee3952222c7530b4600f42028c79011603743a8874d168a1a9463b868323d239621f5d2cb088a0fac8ff882909060d549ab85c9095a11ac8f48e4a8b93022c06e87530ea21d3465a86830d4a11bc4ab44458dae166429d935707d747a472a4357807a1d4c3a885a30b32330463f8b910a8210245ce840482d320e4345808b0dba1b5c3a9875102d21f1c61c416990721a2c04586db0dae166419e833502d203fc2a082c5171d05a61c4868b07ba20e43bb83650bea022c0b4856906ae022c5e78e1686af1ddc2e083890d160f7441c8365011605a43938c0b0e061d443a7859f07c2353c72a84c1105d05a63bb838907ba20e41b283eb0b9213e422287050e8620f40b4927906ad172666d83e119b90fae4518d8a86af1b5c1c4868b0eee022c41c86db0e0a1c1c1ab87030b8203743a8874f07d60f846a78e550cee2d141c243eb811603743a987510e9e1d3470b8e2707ce19dc0a28b450d4a29b43418c0a86af0f743a98a7106ca05141f583e71c2d05a63bb88390e0a13e43a184450fe24c6442285c90c220f74381868b01161b6c36b83890ea6167c2cc890906ae14ec5c783650222302c57587290d0605a465a80bd09cd0d5e1a980a506ae0464003435787ba1ddc41c87030d16022c36d86dd0dae0e243a987510e9e2e3c1b28c0b0d0630b45a2867718520d5c713490991221b5c01e80dd0b321a04360828f121214ec1a992c292131d4c54f8b6d03362f7a41cc74f0ea61a2c4848b5e8eef00f46f6468b90720e24486868b007a17f436b85a30b321814955894708622f3c3bb468b8b86191c381860b16e21b7436d8e7d0dae0cf419a82c10dae00f43a885a30b323064345840526ae14ea5b8c6d7007a168c2cc833d066a080c2028e7d26ae0b0429d8b70974303745d04c118a3e3982486c5c30ea21d3c4868b5f8dae00f406e92c28c2f32e430b486b9092212a41cc03d1c9e191c729403da3c6376c43580dd007a0e2441c838518222d7c2d191e30b3210dc03a807b069e001c069801898270d0c19a827a982321ac41c803d07122d7c2d191e30b3210dc03a859f068603f400c4b5f807a0e24537c0dd070521ae6ea8a6f10d600f41c491e316be3834208838f1c460d341b292670c3e13ba5afc86b007a0e2499b836507ba48dc6f949c181ba30f201ec03d1bce21ae41c8347066a4c8c10647fd8ea21d4c06e934c8edb20a4237403d807a)) (q (ReplayFast.packedGroup 6 0x197c33080bd0b320cd40c18187004e1ddc1f5803d01ba1d4c2d18343067a058402b840500a201cc1c1836104a62d4c5ee4161817a166419a8183030e05840f241ffa58a0faa0f2c0bd0b320cd40c18187004e025c0294161805e016c3a9859f06860cf402681e5014a058412984a707162f720f2c5a3007a058e57e840482c3167c1a1833d014a094c253894a82bf02f42cc833502424d140af81870306058416d816282c300f42d187770406102402d840506aa00bc04581210c1a12dc1f5834f1bb61d3c3a6874303ca013c4c381610ffa063c27e811f023a02942278421071629dc37c87a30c12399428b859283cb1d343938a1a82c700f42d187770406102407f805b005e048404584b707d6037409a8557028a1e944a9876111560e2c388865d0cbe058c02680731a7211d20b1c74d0b3e258420d84a682c34cd450d415f807a168c3bb8203081200bc04581210c1a12dc3a6874303ca1ae40b1899b130e26a40c582db0aae051402687a512a649e448f876111560894227838b0e22057c0b0832b0d7620f20b1c6b903ca00f42d187770406102401784050116048430684b70e9a1d0c0c7829509fa058c0ff815f02c21fac3fe82db0aae05144a992790656192c41e47fd9436013449847eb82c213f40c785a3007a1ddc101840506aa1024017812101161d343a18225089e10843d188410ec202523d1c5570a9e29441b08a6883ff0d540178a931416013416d8557127605142108953159a22ac1b087110cbe2b8a0b1c6b903ca00f42d1877704061024017808b024218343a681631526282c02682db0aae24ec0a2838b0ec21e920b1c4fd052a063c2d1803d0eee080c204802f0116048405e8ddb0bee1d0c05f80c103fe11d402687a3044a113c1c587730ec24afc0b18bc30d81058e38587090fde058c42047a389fa0a542d1803d0eee080c204802f0242376c2fb83eb0e9a24c416d8557028a304c3d1868109824afc36087eb0cbe308a23ac5a3007a1ddc1018409005e022c090860d096e0fac1a7874d0b3e286c5b582db0aae05143d289530ec222ac1c58711127e197432f804116d2001c23a84a68d73168c01e8777040610141aa8409005e022c090860d07d61d443a7874d008a013c0258a93135224fc060842116d62d741bc83610cee2d9c0408b6900be197c69041e5867a03fc97085a3007a1ddc1018405011607949ab86b90ffa1acc60047fd87d6168c01e8777040629ec20246b987d6130423285a3007a1ddc1018405043e022c73686470d71079607f81210b3214f43fe81e50cbe1fac6ed85a3007a1ddc10184050bee0fac06e874d175e14841b08caa8ffb376c3bb80bd0bee0fac06e859f0b321a042738387081a1fac25e8ba883cb03fc2cc853d024212dc6ed874d03ca14843f541e594ee278414a84fd03c91fae1f585a3007a1ddc1018405043e022c5ed8e5c8ba307042e84203962e080a3e3c7530e9e1f1c5b08b6f0c162db23e3c1df0ea61d3c8e18806896f0fac3fe803d1bda0fac3e384c1096e05a42328ddb0bfa1d443a787eb169a255c74383e1165a19da5a6c4b7169a1d76323875c969b1fac3e384b702d2376c2fe87510e9e39f49ab86771c46120c3fbc3e10fed2a8e006928c8fd70fac3e384c1096e05a46ed85fd0e0637f4359884d23fe214c42c85d1163619a23e3c7c71cba376c28f85fd1cba0fac6ed80dd077648841ee848306d21faa3e3c03d0f8e39cc3e38aa28777472491c91ff10522d341dd4aa395462f7c730496981ba1d443a7896897bf376c2fe83eb01ba47fc8e49221105248e42418471095a0e1c20683bb07ba0f841b48e22954730446ed47c79bb61f1c28f8de08f8f378436b85990a762a8c32387c7171d2a8e6ed85fd07d6376c06e91ff23924884414923908e212b41c3840d07760f74241803d06d22a8a5edc6471cc12d362069229070d27062569259070d12de5a6840d096e27041f54b4d807a399c6ed85fd17b60efc1e18b4d07ce147c67f841b1cb92f6e91c8ddb0bfa47221f5c3eb1c9a379a5ebc411178d2f3e2568255051110d621a92cc9723138413c4b89986a040453a4b718e062ce659c86e68b9300f42e48e7a96a718345a948078ea61d3c4034b65868e0d0c19e833516ca0f9c67b83e116cb00f470f83e31a012d7e31a91f896b714842374b45a57e20fa596c4830fed2c8e96d8006963f04843a9874f24ca2ec258bc08b0c160482563d21d242d2a8e9998e1e953f1c9458b4a6f8db62b1a536c025000d271e01283f907ad251e307860d183524361ee87df8bee47e23e6c03d0b460d1c19e81f9081233cc1f387cd1be51c1620c8df28d733a042608e608cff104c33f46b788262f1a222c3dd178d0fae22287771bb605a401e85a30b3210c41f584091baa0d1c19e803d03f237cc20886b70f990fae2d18599086211141f58ddb0eee05a438286b91ba91c9e3ef8afc8d730f7435b86b90826347c01080970102014c3ef87268d7317dc33f46b787ca0f7c2fb87530ea21d3c3a186470822022c64e8c9f0d721adc30886610e162d945ed91c9109a066c5aa91cd165a4b3463782170606159466c87f28e0b1d4c3828dd5241637ca382cdd50ea61d443a78df30c8e104464e8c9f189a197c1b08c888b8f17dc65144458e0a37e21f5cddb0eee1c140b485c1007a1d4c2d1859f080a) (q (ReplayFast.packedGroup 6 0x12b470185f500ea21542d4875b1006488c0a28b8f0a6a46e20a2c255095a048406e87530ea20d1c1a1833d066a191c31b86351bce17a42f381c1071206a41b892931baa06c41bc8b1e823b03743a8874d023a1a940a28e02823b380c08e81459bfa1d74916411f8fb208f208ecdf9023a29345a1411d8ea203743a686a704ea04742608b42823b168c2cf859909ca4d5c06c932307661a2a08cc40d06e504562e78c2f0c29044e1fc89ce822307040d0408f88560f6a03ac1130222023c1f5834f1bb6001c08a802103ca0fac1a780dd011e001c08a80270b620d1c19e803d004207e43838777022201d408c92f313d201e437983cf1b0504661f5808f069e001c08a8027068e0cf401e802103f21ddc08881451bb5045603a811507d6262c10f411587d6037403a85a30b3210dc97983350e9e1d3419e811c8223023c0b18d131bb61ddc08c8df2811f023c03a40ef891e488203ac0751ac1023e3a7874d0b320cf419a80a30142047203ac777096e376c01e80dd0ea61d443a787430b3e16641a38343067a02f40478111162e0f7c1f28075023e05a465d8ccd0c1e2ddc0fc816115f2062c0af81ff07a2106c27380fd0d02045423a84f701de32bc69a8d432406129a0afc08f02d21d443a7816115f20d1c19e803d0eee04443a98ccd0c1e2ddc0fc8335004200fc0af821112ce347c02e8bcc82c302f408f874f0ea2023c0b48347067a00f43bb81110ea633343078b7703f2166419a8183190205840ff4169823e01d46ed877702220f841ee808f07d60d3c01e80dd0ea61d441a3833d0c16184465b8b7303f216c468681671c3a388c0b4815f18ca008404b91d506f2014c1e8810f010111d62b6830525bd047e08f8110822b1d4c3a8874f13c6182c4f340758eee044458b80750d121a0404780bd0ea21d3c1a18335022a182c13d8c08822b1ddc0888b1700ea1a24340808f017a1d4c3a88343066a09ec6024075895a04441ee877707d601d425881150982059c6054115822a398a03ac4b7095a11d41f580dd070e1ddc0888b170aca376c1f283e707be023c3a8874f0e86168c2cc8845108222dc3b0872f063e0c14181843700b6024423c860b179a01d44b344798ea61d44579807312c511d6671811581ba1d443a686a4822304446ed87770bee045440983be87a31d3c3a68599067a0cd408e847908e9057e04785a30b320d1c19a843704220f4208cc419121904562d1803d080a0fac1cf8ba082230fac0b3808f0ea61d4463f87770406376c2fb811116be388a088c777011e1d4c3a88c7f0406376c5cf85f70c6a315a047c111022a023c089815f0232475a0afc0bd02be045432446bb909a214c64a46b9940202fc4bf464b93ea03044ba46498b3e0d0c07e8ddb0eee17dc2cc83351bc234cc32484e704f637f43418685146a26ec0568c228c930cd419e8343068e4a546f080dd0ea21d345a186a70d4a37e42e4c255095a2e8a28bca55159e040460a41458b3214f40a287c688eb1d3c3a6833d066a0afc37c4119814a14dc095408f8222045408c8113011e009c10fc5a30b3210dc68987771bb61c143e6408f868e0cf401e81f90b4610243bb874f0e9a476437c8513011e087c1e7c7530e9e0f3c23a8947182d11d63a9874f15a61834568810114ad0f3e5ab8a1502022a3a047c7771bb6023c8fd421f807a168c20483eb1bb607960b38b64828b37842908d82828727bc54881051519047615f853d0df104666f98021068e0cd410885a30b3210dc011811102320f3c68981531b0504666ed84191a25045619e811d022a046408d92e082331d3c3a6833d0df204649704115823a0fac1a7874f0e9a050c37c8007067a0454970414387d60d3c19e8b22823b167c1a180bd01fa12dc6ab92ff07d600f42d1811d080a012c21f411f8eee12dc45183ea823b12dc1f5800d02ce38aa089c4b71c05044605e84b70e9e1d342cc83350306047408881130ed9047608e83eb017a166419a81870b3e0d0c07e839f007a168c8df811e826b025c00c411f87d6059c08ec11d026a02f42cc83350306061c01384b7007a1d3c2d1859f068610140ff80a502c203f46ab84a50b9227340568c72823b04d405e8599066a060c0c38027096e0fac1a7803d0e9e168c08e840514b207942e4411d826a1d4c3a78a79017a166419a8183030e009c0af8777096e0fac1a1833d043e07fc08f811d014a058453a8a4b1c2205146728e711cca157c34089690c9221fc1298a2e826b04d416d8474826b02f42cc83350306061c01384b7026a050a0b1c03d0b46058c2044475817a166419a8183030e009c25b814383fe02f42cc833503060d0c19e810f014a05847328e11028a25a41298142828b384473280bd0b3e16641a1833504f6139c7468263097a28d20a1c59f094e3a2432f8661145504d605e859f068603f42ab80bd0b320cd40c180ff030e009c3bb84b71bb600f406e87530ea2168c09a840908ea197c38888ab12a6050c0a280ad016e0f9c4e589b30c1a269c0cd81ff0bd2267c0b08b0488eb04d423a803d068e0cf40fc81a288eb02f42cc83350306061c0138ddb0eee17dc25b8343067a07fc70a81611cca094c70889691d1a108625e8c2283cb001c0b0c74f0e9a047c08e86f8826b155c09a80bd0b320cd40c180ff096e00bc0a287a512a61d8445587110cba) (ReplayFast.packedGroup 6 0x2e460cc81971722179400b4b918332065c00c4b8f8b360ccc3a08193032a280c3e281970d2a1a4c51b80e9171b02fc6af41218b360ccc36b873f02412dde0cc8193126608945604b758326065456181031491022e0c98195011525de0c98195032e25dc081898c968b0e2c09b80f2965729cc0808aec932b04042ab8aee8f8b064c0ca8197132a04044c046d98e920a5427e8b450d85048619d86d70e3e06640c981950b4a20845b58b6912a2048436c821d044a1f146d38c308db30654522833b0dae1c7c61a855705b6064c55f856d060a065c4e2819912a21d140c485a5068a2cac19589491172224c399868116ea30c496985c10db230cc2ef8c0f089a13ec3f946d9832a291419d86d70e3e30d42ab86d903262afc2b68197138a06644a8874503121a0c27e8c2b108a1b1422684430e06303c1b78c1f06f238da5bac189129221d40cb89c5033225442d08341089e266c3f985c109fa1b4c6194b2b83262afc2b68305032e27140cc89510e8a16841a0818905220a1c14a828d16322f946198bd516e630c42278b750da62d0c340869b184e1ccc61584eb16552dd62e085e50c9e303c43984fb10892dce2d283450bc24b4a090c33b0dae1c7c0c9819510422dac5b48a45186a0b6c55f856d060a06644a887450b4a0d1432b8c310c6e08942278121032e27140cc895103262afc0c4834506660834108805b16da2f940d88b1905222dbe04987610fdd2db605f828718be05b25b5c193032a1b8436e814496d3064c0ca86db0117022c5624b6787f2271c1ec894703660d92589c41125960da41c483dd162631ba5b2c31704262d862dd874096bf16b49774b5d831a06440c58921002227e25abc18f031612ec0644b538f2e04225a6c38f18b5013e027814e96870a8c33986d4965b128c0d44b2387ee0f6234cc41904021a6258fc38508a60e1a58bc5ff0dfd2c161ec845107b52be62ff87170df9115622a865895e7041411e4ae38b021cf2569c0a50a6a1202568c3f907a92b3630182e28b1f1144240858f08fd2b2624e92ca953f12342374a938be6212a548c46f24e61b9a547c3d10ae20f624aac95506c92a36155922694f70d040c98333032e038c5c880e494f317e49374a778be64702531c5f9153d295e0c98197014209d40714a518332065c00b4a4d8332064c517c42b0101286e1c480188df7064c0cb80a30df5285636386788c2f1c0c30b49ef8f1e36724f4c2db0e21279e36385ec93c706640cb81c1003d278614f8297037927360fa81a288d7009c0b780a108d5272e1d283829367005c00e84610f5126a66d682671ac9269e14b81a0933f17ec835499b844a113c3274975869e0d4422a8430920f0a5427e80f5268e024a2b4c56b0ad2236c18c890692d30174180816c92cf0a5436049638a4611ba485c3f91215255e28384ff0709252e0f981ed02d107c60f581f102d1162e174858a928f00a421583d690b70d3c42d49458eea1964231801a927f16ec2d8493b897611b2498c22f033d247e2b88438921b07342db8d53034213bc0de830f052e00f2458c8b105420682458c0170d7e1a2a43dc87b1147228c20c841d22c5228e8b6841322cd21fe18c8581030921ee7b28f5f08223d821b3c50d0a120d9a42dc1e50aee0d9c409c4ff0351201e1b483d906ca141c2b8845303511ff61c183870e4f15bc39347f58c8e18523f5c7030cd91f3628f8c9a8f8f489438847ab8a3e11ba3d1c1d9033d0476237811d18491dde0ec81a08eeb117c32c476d85d2169a3b4c1cd0ebb067c17281a08ea7073c0cf47518afa1cfa0e8c1d103711c1628f87048e9f0054072474d89722ea23a1c53309011c9e28081fe8e0f10641e1470587861bce94384708d5b0e6c0d4469987861da40354649845a0b7c0b446118332065c0e68016868716e41a1422b88aa08ac32c45cf871e173c1b9880310b5183e2de83828b4f16ac317862b0b47116c32c459f8af606022ccc5ab073e059c9658385070611442c7c4ff0a0715dc0d444e78a660f62260c021012e251402984b785d64b82258cced0d324a7224ac5030da511e627f847309cd0fae2c3858d0b1e1b7417c8f0c87cb028c26d847c854f0a9c3fa43dfa576079a147c28f0cc21b021e8c3f723c10f3e17686270e3d0d2e28880fc868f0d1c2d885d50cb10d1e30d8656868713841c3433d8a660f64000847e866b100c1b2403d807a3702164c03d18a90b1e01e8c8e843f00f46614203807a2f8a0ffc03d0ee9079601e8494836700f456441a9807a169a0b4c03d069501d6163832d059100f603a803d0c061ab20b1c04d003505861ee815f881a0f5a0a2cb8915dd022e0818a4a807b00f40458dec82432e4c5ca86db17190476911887a81bb17d48fa408b9be6380c08e81210e061b6c04582030c8e03743a987510e9e167c6fc8de70cee179c1b0922d2646293425241219c06047445887530e9e0cf419a8121028a18dc1608c3a828b048463080dd0ea61d443a78347066a057c10681451792103432381611905057e090815f18c1058606e874d0ea21a941a38343067a0cd41069293028a06cc1bc8dd482bf380c08e88b10bea03743a987510e9e1d3419e83350d4e09541608b93187606c432385e923e638220a2ca63163d047670180dd0ea21d3419e833505820474381812118c21a943538b750f56)))) (q (q (ReplayFast.packedGroup 6 0x1b06147897709fa0a540cc81950206249c22782250e9605642b0818906761b643f988450b8a224450686c10cba1c840458a1905aa266e0cd8a288e13166c1998741033206540818927089e08943a5856112ee0d040c9818906760d140cb86950d2628cc0748a43017e0a1c6b684f11ae2191c6b586c70e4235cc6bd808a863f065446785b082b306640ca828f0206249c4bb8193063e0c140ac815505fa20845198b9f0d2a291c5ba844f120d0a3e14785a5068a2bb40cb828f138a1c2461984fd052a2f0c0ca8a45033225440c98abf03120894227899b02ba04e409e934a9337065c4e2819912a2064c55f87c782b20554483415d82ba113c11287f3065604ec09f84b5267a0e2c0a980f282bb08940ae4395844a13f414a82db072a05760ae815b02ae0cac25a933d16890e5616d8557089e089427e82950fe6164c0ac81550c120e2c09b83948e132f0c1478197138a0654522819912a2064c55f81210b420d040c4833b13361c241488287051a2c645f28bd516e61a546188821089e15b43e387210da20a9c5c48681181e155c27d84748f8f065c4e28195148a064c55f81890cba19cc3388c271712154427b87c697870a3c2d283450e962bb632b8c308e130a3c5e6899b0e12065c4e28195148a064c55f81210b420d040c4832b259e367499e87c90f7e2f0c58c87bb184e2bb436a85c1038d2f0e1478bcd13361c240cc895102422dcc5e1844f18612f360c98abf032a0c1417e88210d2a2f924cdc195051e29140c98abf06760b4c16d8bd513362e225e1c197138a0654522819912a2064c55f85a103120cac967933d0f922e3c60782a715da309c2a884f7015a1fcc0ab80f2971f4cf425a84fb14e92bb632e866f1712155c388470983322544110822516322dcc618428f824206640c98189032a1f141478101059e24e438485850b1a161c27b84f109f613f45708ae515962bb4527869310422e845d78949044208945448b8f15d52ebe2d0819305220a345448aab0ce60a9a5d0c5a10682064c45c88ad0e5e1a04368865d0cde2f0a349c59b06661a4c3a04a4f8326065417982f915621f0634a88208e13064c1478101033224e416787c5031206543848a8904422e844108b9f15d61d2c22789ef05e62ac434a8aed0b8a1f0404a87730f7e112a3e0c291044204dc07b87910f82112a4f7c29104420cac52784b513dd2e863e282910332064c080893904420b3c0c485a5068a1d1417c8a4f065604dc25a8095089e2eba384c193051e04040cc89390f8a04840c4819506761c245d0831d050e0a541468ab115da2aac5b98aeb089e1a54410872b0d021a6c57285650e5e22dc4228995133719c4390472b8326065408086951042066449c844f059e16841a081890a4e1b4c676899515de1be42e0865d1d161c4445488ab17a62114395899a8d2b166c19986950e812e86147810103262e8417a82f315422ac40d88bc9868a0ccc1064ba1851e04040cc8193127216941a28ba1044a2ebe32b8aea97430a3c08087090332064c49c82cf0f8a04842d081891292367419588ad0f1e12d453a8acb175e2aac5d08aed054e1974338899517871c445774ba1851e04040c98baf15561f140cc893903121c241678d9d0f1e0cac25a8a7515962e3c5758949115a0cec5d087210cea2e8c5704baf83120a3c0808709059e36743c78ccb0f892e8e05680f697430a3c16781010242064c0ca899515de0a6c38886610c1a2aac0cd8142971f16941a285e325a529d62268a7381ee27be09b80948e13064c3a5874915d62dcc576428f8f8a06640c98189032a0cec501892f05ee0a3c53a87210e1219c43378a2d14ca0b2c14680b309ee335c5278a0f16e629c411289ee949f08844f7c9ef01ed1cf601780948e1306541a285a5051e29d43e28a73052a13f438492d314e21cb66f88de50c8e37aa384c19514e61d2419d871f0e4219740c98a0305ee066449788d3031216941a285c10d8a195c4498a71044a252416682cb142e28b436186ff0b56066c2f446c38b360ccc37587630e810a3e0c9819514060bdc0cc892f0f8a1694168872d14e60a5427e828f0e1217045c787010df213f414a87470b360624199894911261b0a384c701052a13f414786f90e8e06540cc892f0b3606242d2834506664b4c538822512920cac44984b5267a1c24361c73d0d851c264568195068a16949698a710e021be409081930b86293c384870f0e26197c2a98a650a2e0d8494f86fc8e1306541a285a525a629c44498199125e113c27e82950e8e064c50181890e12164c0ad815707160024079470989fa166c199870912ce1cf63408740851f1d1c0ca8199125e064c50181210b3606242d28345066639e4147873d104215b45d085c125a629c411286471aa12e860c98195140615b43a38199125e06245cf8a71044a113c4a487f311261c243624b9f8b4a0d1432b428f8e8e06540cc892f03121694340828f0b821b0c4498949171f08741128a171b4e29c2147c681024239e43a38195033224bc0c485a5068a4b4c7378a71044a17143068949141e285c449828f033628b2396c2d10e8e1c040c9819514060bdc0cc892f0f8a04842d08341031216941a28b8f0df2208473c8b9125a61b4c36a8e6f14e21a0432e8647044a1cb445988b90f922524388828d0a9e28b45c9c67314c9) (ReplayFast.packedGroup 6 0xae4337867114ca28b414680b3259e4ab412547f983260654538810115d51efe0c98195141e040454447678e121cb239ec291012a04f44a4472d8b420d043698199032e1c462f0870b8bbe007a384c5a5068a1b1c32c46eb82b21bac61946f384420a443fc87ee828b05640c9819502891bae0c9819516551b7e0ac8193032a2f94556810314651b6642588490cd91b0e01283d88d83100c0b34665824217fc37f859b06662d8494e464f8bf22f6230bc19903262b644ae805d1755183626b84808c171c9434745e98c0200941fd83d88a37166c199873e87d71b1c2f443c78de60f0218fc26123f90b562fa8616851f1cfc0e2c1c50dbe1b7457841c594de2afa0acc193032a04b46c04121832606540968d81032606541478159020e04145cf8a05119a065c4b6859b06660b542d581210e821a743b1869f01d228044fa80c31ae235b43238d6882430c7c32e82d50b5607140ca828f02b2041c0cc8193020a24845cf8a05089e08943a5819712da04840c4833b10421bfc17c871f1cf23a0c50486470a920b443888e6f115622b42db85b5108a25246df8e4509e213ec148828705110c7e16a85ab038a06541478159020e06640c9810512422e7c502844f044a1d2c0cb896d024216841a0833b0e420c7c50486fd104215241688e791d060be432383eb1cde13f42d986d1140d0b560e28195051e05640838199032604144908b9f140a113c112874b119a065c4b681210676169416a872114121524168831f10421be417c8e791d06182c31a89fb13fa0fac27b84fb13fe27e41b08405078e16c21f5c193032e06544b685a103121fc43f988af050e0a5439789f5140e1a04676431f832a0a3c0ac81070326041419d872114120b442a481c5033224845cf8a05089e08943a581210b3606242d283330e7e0c7c37e883d1082180c3e487610e26182c4fd873d08110c7e0ca8193032e25b427884fd14021a4c50342d5838a06541478159020e06640c9810512422e7c502844f044a1d2c0cb896d0242062432e82d51412152416887111156211427b84f109fa27fc5008a070ce61a4c4f98821051a0faa16ac65d038a06541478159020e06640c9810512422e7c502844f0e96065c4b6818905aa19c433a8a0713fe0a5427e8545107e4afc36285c10e590b5619d871f038a06541478159020e06640c9810512422e7c50282250e96065c4b68121031216941a2833313e60b2c14682d510421bfc17c86030656252425a88b90e6218dc4f8821100b60e2c017840903f227ec01b814285ab06540c9833b0e3e233437585b0838b0a3c0ac8107032a064c08288cd0b360ccc2ad855f0a3614642ae8a0110420c7c4fe41598332064c2d2834502b224cc0e2844f0cae2b020e2c5a5068a195c1478977038a2dd427e8189032606540ac89f70a960b5430688210abe1992306c28f12ee07145ba84fd052a0b540c9819502b227dc2a58199126606242d283450c1a164c32b864e8ccb164c14a81991266193e5bb8645a6221824539460d851e064c0ac855b0a3614642ae8abd1572064c46b859b06660c7e3a0873f0d3a0c7c2f2c6030b610c7e2cd85a50862135c72441c585aa064c0ac828f032a19140e2831f0ab6157c55e869310410b560c9815911ae04840ca85a5068a1d2c3a2874719ce2b044108ac50d864b4a0e2c19302b206544fb828f12ee16841a084f709e213ec55d8abd156a1a4c410860d16ee19940e286d30daa2d0c34d866f154e2ab404582d501560a3417f8866838b18345bb8193158219140cc8933068a0ccc2e085e515060a4404a8773096a1efc43981c50c9e069431b820d152d19960c98199126606544fb85a5005e00d43b38ab68c1b16941a2860c8c8b064c0cc89330b4a0d14227844d15822ad4306c5df25a50c7e1478193032a05644fb854b033224cc4bb81890b4a0d14422883d0b2622ac3e192790c124c4418f8ac125a62dcc2ef8a83156a08841488a74863f0a3c0c9819502b227dc2a58199126625dc09085a106820cec2d28645044a0c7c32e87210daa1b4404585c10b660a6c305860d156e050c3328abb0d822a9c1468d7514ea00bc3b38ab48d83064c0cc89330e7a1694205819b06c217aa332c1930cca2a9c0cd8a830522071a18fc193032a27dc19d89e9158a1c84337867115762a9c1468ba282b30a3c4bb8199032606240ca833b02061584493831f10421d145cf8a47089e056438f87210dfe197430186c116ea19bc3388a411452151427b80b3107a34fc95b852109311b060ca828f02062e7c523856103260c7c410874506760564390865d0e3e1bfc3018977052a13f42d5872d0d6206640ca8927148e113c0c485a50b82179c3628891108a151c2a28a3f23b629020acc199032a0a3c0818927173e291c227822503260c7c410874502b215844bb81210312022c37c85491cf23a0c3238e6f17222dd414a84fd0fe6211438588910d890c7e0ca828f020616941a2831f0cae291a18fc28f0206065436c8a1d02b20664493856112ee166c19d83330e821cfc384868116ea13f4360854914961c84375865d063e259c34e869f110e290c5199319018a25a236cc159051e158408189770b36065419d834506661d0439f86810e122dd427e86c10a92292c39086eb0cba0c7c4b3869d16ca1a7c4438a4300b628cc98c80c502d9)) (q (ReplayFast.packedGroup 6 0x293c37584fd0326065417a8aa105e62ac40cc8939059e0484303859b0312169414787f9089e079c0a18627159e00d42aa82d310e612d440f884501220fb420b805b076a10dc56c42d38332064c49c844f068a0ccc32885c5187e2a220f3c44f0066079c3e584b501290a3e0c98199127206543108623159e016401a8cf083d306640c981590272040449c8121032a1d2c3a387f915de18843118acf00b200d466a41c58332064c0ac8139020224e4090859b032a0ccc10e822502861fe430d8623038a1bf439f41c58332064c0ac8139020224e411287f90242065410e81430c46051437c81c51c0104ee0c981590272040416787c50312065419d813b0b0a161c27884f709fa13ec5728ae10dd62b2c3498baf104225245d086d716d619bc38e413b8326056409c81010f8a0484303819502760a1c14a828d15621bac5558695104204fc0a2899516d60a6c45588a1115e07a42b28ae50d361cb439587f883d306640c981590272040449c8189108a113c39787f90d021cb209fc121067619c409ecb170e3904ee0cc819302b204e40808939059e1f140c487ef259e0cac5e9933d171e04fc4f7813d03d21fcc09d80f683d3056409c810103262a2456581210c0e16941a281e90c9a1fe42f1865883d3016c0c981590272040446e81210b3606542d28333083e2b6421c837906f62b942b2882102bb4a7439f413d831204e416792cf027e252445687ef0ec206640c98159020224e409086070b360654199813d0122160c01980350286145c31381450e261b5c147413f8332064c0ac8139020224e416781210c0e0654224844f0a2e1fe4312814300660f7a09ec7ef0fe61d8409f80908273065c4e282d30dd613f43a481e9027206644a88193157e05640c4813d1862089422787c702b904f60c98abf11e20564090859b032a16941a28333027a0c1441086590e7e05060a08740827b065c4e282d30dd613f40f4813d027206644a88121031216941a282fb064f170432c42fb8e92181c43b86c5186a224c3118949043a2d62169c1e9027a04e40cc8951032e056409086070b420d040c48bcd05a6338436a85c10f0e30c4406870a85a705645e681e9027a04e40cc8951032e27140c98abf0242181c0c4819515f2146c41087450ece30c4112815d1292161c27b88ad184e1c543378c3483d304f409c819912a2065c4e28193157e05640908607031206541938287052a0a3436f86eb17aa1a54410856d03d219c43398145184e155c27b80ad0e2a0bec4558033006a21145ac8517089e189461841e9832e271414a86eb050e1b7c1488b19064a23c409085a106820cec40684b118621c741c58144827b065c4e288f10242168419d865d03d230d438e813d050e0a5436f84b10dd504f619d865d032e27141a0813d0156094c5ea413d8332254409e8b59043a04e40cb89c502b20624169858d0b0e13f41f486eb12a62f3419542d38332254409e8b59006608740cb89c505a616249a542d3833225440cb89c5027a2d640198139262507a61a386eb0cbe309c0cb89c5052a0b4c0cc8951027a2d64019821d0cba04e40ac81210c0e1684255836103d2303c5c787ca868f19740cc8951027a2d6410e838b18621d1c09c8197138a05642d0834103121b545e6880d0bbe2c646078291171e0caa169c65d0332254409e8b59043a0e2c61885a10682305416986eb0daa20342ef89e316310b4e0cc8951089204f45ac8033043a19742d0865f184e12ac1aa92b4827b19740cc89510b420d041698145027a08841128b1918622034375866103362f5209ec2d3028a155c0cc895103262afc09086070b3616941c58c310c4a30542248035068e1d8440e809107da016c02f813c868f06644a8812105a605141c58c310c4a305409c8197138a23c42d085a5068a1e9422380ad184e12ac1a383648717155c3a38139033225440cb89c503262afc0ac81210c0e16841a08189032a0e5422786eb0daa2f342e08ad510e621d45e984b512921cf41438b190dbe0a9c34a8c0f104213ec2b6884085a704e40cc8951032e271409086230c4e30c460a80350aaa0b4c3d28147071602ac5ea438b86820cec12942d38332254422782250242181c2cd85a50ec220745e9838b07da193402d8419027b0ed421b8c1e82730564090832106460b5c09e82d302720b6c5ac8bd5186a188c618819912a2113c0cb89c50242181c2d08095269612d427b84fd10e6309c37586510b822d0a446c715089248923c3c225089e1e1a443c195033224bc5228159024208741128a170c461fe2419c62116d1206e227888d15a91c462248035107a206c1f64499832605640908af910ce02cc081854b12ee1974337867115762a9c27b80ad051a1262059c15910ce25dc0908af90cba181c0c981950a362084388866f0ce22904514854509ee0a3405984999aaa148c24c8833262203da388c193032a27dc18285610332249c2d08341032e022c5b485490e1a228445488af17a61cbc34086d30b822b543888a4690cf048457c865d02b2181c2d083410332064c0ca8197020a041c490851b10421b842af82f910ce2824168870f114222a44578bd30e5e1a0436985c115aa1c4450248678326065c0ca896d0cde19c44ff89f301663552125c193032a05640908af90a36208450182f70f8a19740c482b116d6) (q (ReplayFast.packedGroup 6 0x2af43a0873f0d3a4a7209dc5a5068a1962059c09102b2048430385a1068206640c98189032a065c05981030a960414499898d158604fc0a282a70daa203455a85c102762b045bb84fb0e962b544398b8f108a0a1c2af87c10dbd051609f809102b202cc0818193020a2b0c2d28345028a2ddc0adc5e10cb1051632e80b302b20244082810303262b0c24c808b05b6152c09086070e2a22a45e988a1115e065457c851b10422da42af813f033224cc2d08341028a0c7439786810da617042f0813b0ca22b020a2c65d0166056404881050206064c561849901160b6c2a581210c0e1c54456819515f2146c4108745027e06244a4814505fe1b7a0a2c745032606241a2833312920c0c61f8a96827f02440ac80b30206064c0828ac3032e26342a581210c0e0654541813f0cba2be428d84991042022c5b482db0e2a229c3c787bb157619cc55380ab1aa904fe0ac8091016604140c98103033224cc1108ac311ae048430385a10682065436886d50b6604ec09f8095006600d40a18ab70c3e16c209fc193033224cc1a085a10daa04ec2e08197131a08843b984b50f1e202443987bb0ca22aec56085df156a13ec473413b889e113456085df156902ce0488159024204fc059813b02b625dc0cc8195124e283411082910682168436a85c10c0e07140a28a46838b06640cb870a82b70d042d0809101661b542e081590332064c0ca8197020e27b40ad870b140906c60d28193032a0d14199805b0402084c4f8415b8326065c0ca81590122041c4b681991242088414881210c0e051698e8ad482770564048813f0682168405986d50b820484303813b054e056c0cc819512ee249c52381451479056e1a085a1012202cc36a85c102b204843038199032606540cb8107124225b450289f9028b08942278ad509f621cc25a87e7012a002c1cb413f832606545ba8107140d04ee04885a10682065409d8a490166203209dc09102b216841a08193032a041c5038867101902460ac85a1068206640ca8091148a24bc09f8221044a283c3fc813b0dd620342f087090da504ee0908091027e05640ca8a45033224bc11287f9043a285c30d8221141e086451183250326280c0cb898111a60d0419984fd027603d405e80bf018228dc53581b1049209fa09dc091027e221c0a28195033224bc10e8a170242056452282250ff2189452a85530646181c3c687c902761c4a0abc15302b64cb407a413f832606540488a03032e26040cc892f148a234c0ac812103ce055c02d815300ba288c169828f06420b2c516813f0dd613f407a8121032a024446981e702ae016c0c98a03033224bc02e8a2305a6291414782cb145a04fc3758159059a285c31187f91042092c0ad81c505ee181c3c58791115e2f4c15886510b8a1efa147c193032a0564090809111a6079c0ab805b14060664497805d14460b4c41087450496056c0a98a4505ee065c4c085a10682062415b86eb051e1fa46ce88af0f1e1cbc07a868109ee1b443378a6485a7166c1a2833316ca0572158c195068a0ccc397868525b228da125c1950122064c501815702b2054c0f38a4505ee065c4c0818906761b5c158871d0a3620843a2824b0dd60ade27e82951c1d07a63c780f482af079c0e28195012229140ac819314060bdc0cb8981033224bc0c4833b02ae1b5c158871d0a3620843a2824b03d1055e0f381c5032a0244522819314060bdc0cc892f024216841a08189012612d40ab82b70dd61b44147852715f228b467382cb06550ade0ca8199012224bc0e281931406065c4c083410666241c05e80bf04f628da0abc1950332024449781c501261dbc45784b5148a064c50182f7032e26040ac8681056e1bac48380bf0182055c51b8a6b0e5e1a8441042b783ce06540488a450326280c17b88d30242062414782d306560b341658a17145a187415b813e85a7065404888d302b204840c9874519ce20842ff82b78d2216c2147c197032a02444c08287051a28dc5168695027d079e0e28195012229140ac819314060bdc0cc892f03ce160c09d828f10420adc049876f05a622bc41c42d3827606540488a45028a0b443a3819314060bdc0cb89810242181c2d0834103121dc425a87c906561c3c14a865d0da21baa15bc28f0df2064c0ca815903ce04ec04881450a9e29942a985171406066449781210b42166c2d2805b02a6017c6bc8a5d087210dc37d83f709490a3e0ca81930122280c0cc892f11a6166c199828f00ba288c5e486650e7d0a3e0488195028a079c0c98583148a0b443a381c514060bdc0cb8981033224bc0c48b6d146e1a540f4c6eb052a2dba0f3c14503ce04ee36b859b0666064c0ca8159028a024409d8a4483cf06540488a4505a21d1c0e2819314060bdc0cb898102b2048430385a10682062438988a1115622b44578949050e0a541468a370dd628b434a88210ada1cbc422868109ee2e4c36841c5832a0244522819314060bdc0cb8981033224bc0ac81210c0e06241a285910b12112422784430a2e1fe452e86250c42051450c81c50e2622b44a48291052a283c37585e108a907160ac859b0326065419986d702771b7409cc73f104102460ac81210c0e064c09c87c5020207140f4813b063a0adc52786eb09fa02440a289950536229c3c780a901ed02460ac81390f8a04040e281e90276) (ReplayFast.packedGroup 6 0x156c5008093119a4a7428d40938b360ccc34e874081171b5c28d4033824205640488031020a041c0c98195006600d441082f313ea064c0ca88cd0b360ccc39f87410d3e4a72019c193032a056401a8821016602440188105032e041c4b6829509fa066449088cd0e92048430385a10b3606242d283330116024c0a182cd006615242a38545141227ec4ff8621140a1e1c2e085c313f21cfc3a08361253a16e41d94033915a181c0c98189032a164c38980331411024e0ca8199032624840c480930b26112422789fb0c4a2812049c193032a0252045c0b302b2024401881050326065c0ca810712da0a540cc89210e9204840c480930286022c04ac5490a8e282431389fa811705640ca8193012200c4083818901661d2408281991242065c4b682950126050c27e81210c0e022c504803310822f4c3118a05044a05743f989ed0596066c4f94093859a08744a4408b816605640488031020a064c0cb8195020e25b414a84fd033224843a481210c0e06241688713129222ac112821d108a28140a184490c4a27ea01ac0b302b2024401881050326065c0ca810712da0a5427e819912421d24090860703121b842af82f9006a28242a482d10e2622ac456884512921124227821d13f628143128142806b00c417c80910abe1b840598159020a064c0cb8195020e25b414a819912421d2409086070b4206242d280350a8e15144fd89ff0c42189c5028143044a0b343c389490b82170c45c89f90e621cbc1b086350d060ecc4fe8379140100d60908159012200c4082810700660be42af86e10166064c0cb819512da0a5427e87490682062419987f10b2622bc988872f0d021a144fa80f5017a09ea019c1950332064c4908449089e27ec3108a04806302cc3a4809102b204843038199032606240ca897709fa0a54018865d15f200cc081854b1266146c410855f006a11340a28093108a0c8c10e88ab0e2a050c311808a806b02440c9819502b204840188af90066040c46b851b1042157c0cc89330a961974059897709fa1d243038189156a02541ee8449006a1c444228525076e0ee444888ab1a162ae44b3870d00b20dbc045861d0b620dec722409581220564019810303260654090803115f2146c410855f0a9619740598977052a13f43a486070b4a0d1455b80930c42022c19388768127064c0cc893303122b045bb81c4806f02b407b849b256e1e32019c193032a0564090803115f2146c410809113ee15840cc89270cba02cc4bb829509fa1d243038189006600dc52380930646087450986250c4628fc446808a812706540c489770332249c0c989f70ac200dc5238305027e112409e8833147d00de112844f027d00ce0ca8159024200c457c809112ee15242a285150116290433a8a29015e3552018c0b302b202444bb829509fa1d2409081990312065401985610206249c01b8a47044a113c0188a13027e15242a3808b0c4e28fa018c12102b2024409c8033020606542a38a3f0a8a29040cc8927006e291c2278225016625dc14a84fd0c0e024c0a980f50f221d840188094812706640ca8927089e08942d08093096a21cc56a85c309560d8451e41398332065404881590066040c4938037148e113c1128561016625dc14a84fd0e92062409f4037832a02440ac803302061584059897709fa1d24090859b0326062419981570282283409d8593108a182445581e7142600dc51f862102aa04e404541e782ae065430386230116211c4cd403783320654493821d006e02520aac1570c0e0654312862114321c4c045413b812205640198103032a05045068199124e113451e85e30275050609081590122040c0ab8199032a249c2b080b312ee0a5427e87490b36064c0c483330282112451f86210116055409cc6d70db604e20aac103032a0664493818912ee15840ab8141089228fc310808b0c4a28641108607027a1c4c0aa81e9114d055e0ca85490a8e022c3108a3e8283088409fc1570b261824049413d833206544938607031216242248a3f0c4a188450c808b129222b43894033816605640488977052a04842d081990326065449989f7027e208409e82490892113c55b8ac10c4a18840a186f905ae00cc6858491080612ac55d413f832604fc5418199126602cc04881590242166c19981410892113c55b8ac10e7e186431086fc828325dc0c98199126608840ca89f70a96235c14a84fd0e92181c2cd818906760ccc32288ad10ea164c28e829b01161c740ae8ac1028204ea0aec5c515a904fe0c988d7033224cc0ac8121032a16941a2813f16ee08740a18625156e112409e815d0cb104fe0488193032a27dc2a58199126602cc0ac8977052a13f43a481210c0e062409f88210abe051455a81e7049204f4224844f08862adc5608ab90c4a1884115814301162a5c16b871306063a1209ec1590122064c0ca88210492157c4fb854b016625dc27e87490242181c0c4833b108a22ac14d813d0115092619d86d70e3a2da20f3c193033224cc0c485c10bc609220a2c44d028904fe0488193032a27dc2a588d7033224cc059815912ee0a5427e87490242181c0c4813f03ce17040ae824990362b020aec59b0666175c0ae41e7832606544fb8199126616941a281e70cb22b020f3c189038b113c0a2c6450b2504fe0c988d7012204842cd83330ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134437e8a378dea28ce1868740945f21543ad8fa11f86285c7f44a2d90aa1d6c7f68fc9142e3e9a514c8550eb63e647f18a171f75288e12881a2943b1c046844a1983821ac42e64a1784be47f458d81ac93ef19f433b85d785461252049c6030bad01f64fb809300fa0d0c2bf91c691a7068446981bc9427068c4a381df07ba4702507c2b92421283638082410cf9281e15c8b50915b135c4564a059f2e028c7fd4a038fa22124612407d868627dc03e80928507042c141823c9403103432049ffa262028c81e49fba146028c81649f9a082028c89a49f784ea138421a81bd002a03a24fac00d1f9d27ce100806a93df0b7412949ed80163a8a4f4c2e10299278e12391fc939700347e949c58be64b324d3c5fb10a9266e24b8fd2906717dc419499589ae0e1a4c6c42f084e06a24bbc4dd085e0e1a4bac5390bd125a62bd80808e431c8411f41418282006a4b3c5fb0832479a4b2c5fb2289257e0068fd692bb14e41ec49518a4648824a7c25f219522b61c288ad070d1ff600087fc9293002c747461980163a9a2ebc5d70a5e1862499c52111350eee29083ba924f12f41318b250f65175e1ed85d707b1241e26683a3070923c62f98fd891cf054c46b48dd8d6612f41ab48d7a55211ba3fec947085608ac3fe48d384aa09048fe48a9845622a2466c25f242d22c615c9120915b0e2420685cb0c7a1ac439186a48ea31aac189c3130ea122ae26683848ffb1ff41ed48a9928e10ac30783970449206e2fb881a914f167420284c0913f14842fb91ea9127123c23748918caa196c11b82350035206e1f0881a8dd703fc375429d853a1b5236ec0ff0db9223681980a120ed221e05280a1209521de7c980a31fa521d6675900c90e73e4c0508faa90e317dc42a4867a06a028c8824847a11e028c814484181fe029a41dc4bb112920e67de80a51f5120ce2f9912890430334083823e85070a0c3ee481f871e188240ed00f014a3ec23f3c81d0fce028c7c7481d81fe02943f3481b8a422c0c404480d88260c9a404c48b16b5201e006800b1d3d1fe6006800b1d511fc60068faa8fdf002c75247e9801a3aaa3e2c0ed0f891f9e7cd80a11f5d1f2e75580a31d391f1e206894e8f8b0e2400e47c183f601fa3dfc0091fc11eee245893a822f045c0a447a583f61e7a3c8c621247e24ea3c6c77b0fa11e1e25d848b17ee18823b9c00b0ee300247e6476f80320074119813c8ecf1d9c00580091f291d9e75c800d1d391d863b0800b00123fca3b0cef9001a3aba3a4c52305721cf62fa8b708e57123439547318be644fa396d31111591cae2458fda8e4304343cd87d6826b141c28581348e2b013400b4713801a3f92388c53907b5057e1ee815f06e51c3e24f847a8dc317d493046518ca2054c370470b92ca19b2384d1090be6442a379c097002d1bae05e80a68dc34a1403246df8a4617d491046dd817a4a9a36cc0c9019a0a1c07b46c5900a20b424846bb9f6202847cf46ada1ee17cc87c46a18be63f0234dc2750379037615c80dc8d331f6444f46958bee16a2349c097026a04fe09f801a8d23143c00b464580021912338c5f32265199639086fc8c8b025c32285750101198629185f92441197e88c85f32235191600086448ca312ec1bb464d8976492449d4645812e47c40408183862a060a31ac52101dd188e2478c228c4312ec1ba450f81fa143c00d461fa5c2014230ec5710a81186601283f50352108c1eb4609895a31f22ebc42907e9170e1d2801c8b2317ec638458f832a0664028458988fe120427f84aa8b0f1c0c2fa86d88b0b3d342fb8f528ad311742024563895a1aaa2b0d21908d9157e96e80568ab71e4c37b454b860e05a21fac3f50351152635983568a8f098c8fe453f8be60f84651450387b62c1428145278b2a12aa28ec59d0955146e2ba81808a2f3cd479c84111e651456255847c89fb17cc2d441f783ee07bc0b444e78e461a9a25ac521078112c691e80ca8933028c784449186ee11e62068b8307b511d60fd81aa82af0e3c0ab44578a660a6c223c58f07b50fae1f5823a88874abc065443589c20e1220fc5fd1eb5105e28f85fd24410fb612a86ae87d7095435543e9847e1ba412a87230d5d0f7e15c852324350ee629f8030876f0ae42919226872f1c9c1ed43959eb617d47a9438b8a6617a456643798bf62c4a1b7c5f3086900de27b803686cf0644379434b8bf61a621a3c18b08e90cf62f986ba864f17dc62b42c780460b1a192c02516cd0c8e0e688b086430e64356431d900e0f5a17dc18f10e10416228810485ef0a644d342f587ee2a3a179c5b307d50b5e3008b2285a7158c2b442cd87562b2215bc029145d0ac60128ad0854f15bc23c429b8c06139a14ac60306790a3e2ab829a8497155c41d404f85d6013a124c509168508ae0148a4c844b16f41c342218afa25d210ec5b5139507a618c8ae283cf16f41c241c58c2224320dfc50d054d05761a6836682b30aa41a54157891605566ac84b917ed050e28984ad090105060038019014204fe15280fc827b115c04f413b85da1c7a09cc34f251504861fb8166820b114c1b240b3883a08044af409589860dd2049c5bb04ea06fa048c2a104a5022e0fa819e806b069c07a826b269e1e2a019c5ab07e20d9422983d68063064c0ca8159006a20840488031020e0414090808b0066) (ReplayFast.packedGroup 6 0x1ba634c86e8845700341154a138e2e284a420c6790eee2b12115c22b14de02f44208a1695cb27340458ad5848207049024a7d8bf644d2537c22b10ed29ae82280a1211128de14c8278943b0c643a04a138cfa287433c47fd84c612f473b47518bf229ba2e1c42104c612f450943b98ea23e9a115c00d04561ff42de85c307723ed47ec85b50b5603740008fd51fba1f9c53584bd10ae17e47ed84711fbe144c1ed8fd70852281a115c00d0455281e38b8a3715f108ae3fe85bd0b860ee406e8fb514fa3f5c1158fd91fba3c3c1308ad4845703747eb85ab000210ac115894707b6144c43983f3140e3f642fc8fdf0a5e06a42678ae2940f16f47da923510aa48843ec8fdd1fb23f6c2418dbb140e09045708fde95c70e8c1c04ae18e2e19f256cc15304022a52568c429070d1ff600687fc94bb098490b47fd94ba170c56885f10ffa0ee406e8fdd1e1e3f5c1308fd915ab485c3db87d5001636ec12089cd1d452b460068a5d15a209842e18ad50c021ff442a8fd91e1e1d6c90b4ad581ba3f5a568c00d07723f72567d03d01424202561cd6d0142364a2e1c5c315862b2e0068fd0958b14243694ac3801a2b062fd8fd8957f40fc0509082957b12f442b846c8b8721d43f385c290af097c42b4875801a2ae47da45c3801a2af2069c87518fa077406985c2957b16a440b8fd110e6148425a835d24412aee29e8030957316f44f043b9801a0ee255bd0af0bf242a23c6c78d04750ee61dc85b9000a17c42d847e38bfa44ea1dcc3b9017a21043f1483982a604323f1c7e3077216e44f08838956b44bc2fc912895632ac42fe85fb23612ac68d585f923512aae2908c9909692a9e911896295231f9c8504a838572452a53ac00103ea022c4e0c01300a91f8e2dc80050fc616c24a9c423085206a23f1c3b90b7217c43f18a8f12a6180453a87e713823eea53ac5b913c1270628f89c092a727843f38fc88fc703744f087e71f811e860e0808a862716e418943b9801a21dc1dc85b90b0700142d8424b8bf23f620a3c2b90a460edc4b188d7048a090c413882d0f2e49c43ec810b047e0bf413587e30fc2254c45a81470496160c54886e50bf21cca1dcc00d01ba21cc53a83b915060d0c20685f1001a1f742f8901b0c021e82550c79702152a0e2f890470fbb0ae4291800d001647248ff91f3246a48843cb87d504ae121c08587dd04790ee653a800d10e6037454b834300fa10341dc8a82952f003453ec84110e51e863d0900a9383270453e4a8f800a4a721f5c4ad04820faa1dcc601214d0b0e199833b05860ee203ec5b9014201f2544c52121b12a0e00685f11f923eec29191e694eb16e400285b10bfe257e06e895e943b14242524613943a184a539c2612359285e7e980a51f55284e8fe835711e3120c538475181423eca36fc701167118fe3a886a481bb00347e5800d0c7e3f642f988f101ba472491c8d63109a46f48ff87d50dbe16d42d58a1704c236ec90b8fd51fa209045098f0e942f03742de8fb490af209441691bd0fb206b458d8dba8dbf003450b863f0be623c406e91c92472358c5aa88570b6a16e42de85ab00023f1c80490150c8e29cc36f92210a260f6c1ec840d08560f741b7863d0c26080439187010dea3e32539c0dd0b7216d480a85f3109a214c8e4885706ba0d6c08ac5f30229285e50b80dc91e300344784a178b724072478c63f01ba16f42dc88f1109a46f44398a17097a1084241848b1f961f9c13183571f8a47f4538c6b11779285e7e38a171f95281e2918a0694df47fc234860a94d7122c4934a658c060f6a52ec00d13c23ed206ec9e101ba293a52ad02d0142419a527c00d1f69293681c80a120f9292e25e85611c3528f6232884093c318444f041158c8e04521ddc1f10345037631f83bb147a03745234a498e6605b43b288b881bb290c0028a490b62180c00685f3109a46f47879297038206841208fcb01ba3f7a524c00108560e0c1c384ad072e180c00685f323fe20a406f8fde947b28f4523c00d1fb12916363867a872f08ac2158397128d28f62f9800d0fce3f2a1ddca3d0776290e0068872947b28f4520c00d1f9528f651e8a3f8bee1f9a51eca3d0be600348024a3d801a1f9c7f143bb8c7e0eec00690050be600348e492391ac63f421ddc5f7077528be36386a487770f841dd4a2d874a074c0dd85eb0036118c8e5463f801a18fc7e9487583ba0e9443a85c291a714941e0413b8d8e068c09d867890eb05642f6463f8c7e003446985bd0b6a3efc43a8fe7145e404a469c00d014618fc30388d30c0e32845164a2f8be61f9a516c00d0c7e3f9c6a290130be61f9c7df89e18ed21e7c0e684ef037a0684113830f13c205a2469cca11f39073e0e788d28fd7091c3f54a29822206b2456c9e100790c4e35586a506260e1a31fc63f001a23c231fc00d0c7e3f4a41cc8390fcf487450b47a580163b3231fc00d0fce28a47ec91c916aa212c42180050b7a179432388ad145a3fac7f687250f4a18fa516c5bd145928a60518f931f9621543ad8a171f691f9e00687e70b7a28a47f48a2d839a234a514d1c916aa212c42185bd0146191c45681cd034206f40dd89e11e291f9e05180a510aa1d6c51483e1145a1f9c7d68a17107128b68fc91e9081a144c2928a2d1096217c4218a2f0c8e045430983890e020e0c1c085ab0b72)) (q (ReplayFast.packedGroup 6 0x120c120921e8cc3139c0e986610d320d3c2d990ab10361b9694e90a68d33097c2d98699101220b43ec823b0482365234cc6991266451a34cc34f2539198600581d30cc2433c765881b03ba022c865466184be002c0e9911d1036202441687d90476090476d89cd2231139e27386098b662782273c66103a60034372869909ce18243ee8fc88c1316cc30488948fbb097c412882d237a1f646c644e78a42139a372c1d30016206c4048825105a46f43ec8b4516da3b5459c90e88d330034811800b0a420ae42fe869906ba12d440a87990faa20a40868b51047d1a662fe87dd076e2aac1ef824107c2097c531466183a60714290800d0cc24004273c5fd09ce120c34c466180164474245881b101220b43ec8661047e08ec15c8241233a27347814661817a097c4a7866121a51a6615c869883a7074c37288a9069e16cc473929d1459239e1a787630be22a42454c1d30dca444a44ec5f323111b9630183510ec5139e36382b90a4616cc4b183b7104e20b412092710fb2285411f870104aa139c37246618572258c1db882d04821f644e6823f04be002c76541d38cc2074c36fc00d203d074e33086df22520ae4291835103a6120c245914d127e17c434c41d3857216cc4b1882d0fb208fc12a81d28dbf0ae429186df21ae097c11f87d724462a7c80246df8572148c1a886df0906122c8a686990be21d8a36fc2b912c620b43ec823f04be433436f8f430856087236fc2b90a46239a330c661091a3f7c330848b091a120c29182b90bf21b7c8038699948a2d841208701047a1a6437346df8b662c8c2568c7d0bf20ae4291848b0906051c44586df02a622743808b612239222e1a8931e8dbf17e436f8f7690e710ac1c347dd8a460ae44b1882d0fb208fc06288d68cc31f7425685b30cc231f489047dd838a11b491185a90bf22204857825f00162b9477546a1805222a2141c7172549051e0068147050621ca2afd2cd16f20dca165c0010abd051e520800d028d055638b862a828f051c0aa86031fa217c4578415582aa1a8456082ca8d4305547e844558bf62c5a165caf11fa1096e3ee900482bf17ec578415592ba222c4868b2b02be051c00285b10cba12e434082830dae3ed47ea8bef1fb22dbc35085f30e2e05542418487090a0b2c33b825b08a905561c7815492bb2cac0af890d09723f6c7ea848b071e300a486c88b1f6a34bc486488b9656057c25c814704c20584241848b1fb60b2c38b8d9f0e5b1a847ec4239900220143ea81cf8eb636620b0c4b90471057e595814702c21cb47ea838f001600047ec815f039e3f5a0b0cb2b0e5a00040b08fd5071e057c7ec41618e5a3f6c2458b2b00023f5c7ea838f0016058423785130bd23a8a0b0c825104647348ef816106e51cb600287631fb9057e2f98a930b52210c42f880302be0452350c5f31fad11567da85b71faa1b4c24a8adb071e144462c89c90e1a1cb407941cf839e3a8a221c00b1d2d0a0e0068fcb001a051c59b84bb05062d0c12587b90fae220c2f88443103e222c4004283966e0a0c0028b3708aa003449f8b4304961ee43eb8b6d1f7617ec7e14455801a051c3018b3709761154350881f049620043eb8883111720a44458fdc8d43115459b800d04961ee43eb8443817a3f545b68b591f6903de07b844288ab2cdc0a38603001a002c0028763127e2d0c12587b90fae11541c7878716da180c7e28fc31d42073c3504455966e00140a3824b0fae1ee4301893f08a91f762f990028e23180c4ae46b58c061c42309d113126644622b0c6470c26172a1afc4bb04c60d6c12592410c421f5c4008e1b24d2041c06641d383a606f20b0c16106bd1156002876316da42921dcce41121a465a165c67d0cee0904358823b24ea1a320e7cb9b07f61c5c314862f046211520a3c1471452073c00683b8847315842368825105a46f43ec82391b75073e51481cf001a3fb20e7c00d0fba12ec51482cb0b5617c45a690170fce073c7e442cb94521f7425d800504961ee43eb888316da3f24562838f103e1e1c3c88801090a49a449f902504c61a3470d80cb04761ad41658c7501ed2b160e290168fbb2b143ee8a299452051c5214b6f8b52200c25c837506b6308a514c00d158a3f3c5148fd896db097c6c64a298bf22d0a11cc241047228a22b0c4b90ac248025b5d07b014240da5b4c18b031e031a5b3c1f509dd298e76989cd21cd2546131911e8caf0e2431045ed8bda08d432b482b897211b23eec00d2001051e0a3800d1fbd0a0e2f88b428497200c911862106b624ea0a3ca41001a092c4a8800b028e197415c8523244247fc8f984870f321f5414146dd8972298a0a3c9510dba1f740d282b90a46002c7ed848b1056051a3eec7dd149d254624689508fbb1f742fc8a4696cb45244e68ee88dbf1b7c5b0c6c70ced253e4a79052941b1f540938a0d04792d662db8f3e96a3031406f4a0d941a1b9a5a2c5fd15e12d0e25d8c23109a47341ad8620967307740454b37801a2cae5628fce964b12ec28f841124852bc62908af124412c8e2fc8b36962f12e42088ba88877104421d4b138a46463a562c46515892c0e38b86288ea312f43a846e38e4a1b8a578c35d23d12bbe2fd85fd22e9157e2f483fb03ea157c4e64aeda47a11b2575c00d1f252b161158a408f270cc43c94a6f8bf643e250bc5fd208d) (q (ReplayFast.packedGroup 6 0x16842cd8193067616941998031058e0afa423c15d0da51e360ea8931003d1e0e11b80fc8a0b142c07444958052021a188c6d3092a142423e426f8bfe33f211bc5050a1611f20c4c3690765046e0cd867c81c3177c3ba40db8622039c0c040d98cee094a06ac0d521222c4c8c340d581aa4654292909281ab148428f9096818f0d4499c404b8b5618a2023c463046d01160ea819e808706440c580471bba031c6ae80430906036c02580d901aa34b42468dc9069a4b2c1b4838900222d7449b800708ce011449c811b0291012e0238ddd018e3574021848301b6063c0c681891a5a12346e492cb06d20ea41d6878306220384025897f08ce26042ba81fe809706240d481710292012c1374783831e06340c8818b12da244c0278013033d036e0c7818d0322062c0a380a101b603446e4896d12260da402581488087010c1ddccef001234b2021c0431b8509be0c781910316244c45d800726a2474c0128d7f030a375c2ba85211239010e0638d5d0312010c1368271039a07c40cf4043808e37741378dfb018e35740c68191031609546d083bb01a203540b08dd1069e001c2e1803f008624821ddc26f1bf636840238ddd018e35740c7818d031609541dd81610b863744024803f069e4c144b643bb831e06440c58913002e0c4451b426f818e357412a827504de09cc6e18da1077634b23acc22d239d0eee0c7818d03121d6405d800904820eec67747598efa1e048de87d71b190bae5a98826818f011c6ee82551a5a2da493488010f061dec0c7818d001a372417582410176120c9658389073e18846e8404784aa031c0238d5d05d748240d08da103821d645b4404786a634b442380471b8634b41a980a3000e031c1238df5034606840c7818d0322062c3c682eb1242003c4b642eb85d6010c0a6478d814603843dd800d1b91011e12a80471b85031e6e182550482011e69680c706a6063c0c6819101461e3405d8483001a00246e48cef06d24b2c0038047008a01040cf80151221211e004935119dd031e6ae818f0316031a41dc2e7029d20860048cee8a970a5c2a5481f8e2e17fc57c87858dee15cc29e40c784761e14063481b95e611ba404c80921be41c429290d490132024291851f20dd202654490748c87204443186428ff71fec85e90c3091e3eda3fdc7fb1b663ef23fdc497091a43723f6c2a101c51f963f288b88f9f1f3c45c4237846e027a3eec23b0fa6473404a47c38a1a1b3a3dec67d0cee143415186d285db0bb438e47bb894211f2223c5ab088e0f623c8c4ff0ade06a23c3c19b0bd51b9637292ca8ed709547054727960a4bb41ed47118e4e07941ed46e586d21c9c23f46d9857242ba35ac57103511a6607380eb0a1615fc0d4466187f20d92328d10b0402427230cc48b1335184e10090f88a331ee43eb8b6c890f16e42d840378aa200da1a3c745068d121621a912681a716d4069439780520e5a22bc887108d113e301845686470cfc19144358bee25921afc5b9120d0bd630082f485f700ac388425980561ad20e3c5b518f9057e2dc8434828b025c00d40f783220512035c15f09760bec07b81c7071e207c5a6800d0f221e1c92087fb0ffe20042f88487090a0d7c28c852110861dac93487d50016208412c806b028e092c003844f004224fc7be444f927e3c120e3c0f705f6057c0e382ad224a20ec4139239113e2d9c89e42ad80163b82125c5ad13c103de17d815f0976003407b838f103e490412588010a421f5c93482ad10410bee0af84bb028e0d44227838f103e00343c8878724821fec3ff8801090e12141af851910861dac93487d50016208412c888b00d629b4747406b96ae12ec0a9806b01921b6420782fb0f1e172c3a5883e889f0d440e381470016003400380251d5901ae25d81530ca201ac064821905f64d2c22785ca88970d4400380251d8903de07b815f82be2ae422545e5869e474a0afca4f02be093400685e512663f5a2f2cacb02be112c1a7814714d9057e2f2800b1dba057c77245e580163b14225834f028e001c014800b04be3a440a98ee50402485c97a87b905721e2477585e518f616e477445e5869e1792304c00d1d41170e0d18ad5033d112e22586090b86073404586128c13427c22585c3049a184a2e1c00d0c31112e005844b028e0d4400344e786a21792225c0251db504e62ff813887d708b417681f8871b165429e435d85be0afa156c25f1f750a2e38b86f4849b097c57241d388be369a0e3c1c503a6170407bc00d1f6a003425d825f04961ee43eb81af035a08fc11d8217055a0a2c0e387c30f7a4cf4956824d0f761e1c412838d01ed074e0e281d2851b0d442db85e483a7074c146800d1f9e0d3c2da835b0b6217c42e1435b801a3f72146c1d30b820d6c245800d1fba12f41318a4b08da0acc1568825105a4abc8de887d0fb2032c5b4823b051a3ed4347868d18ce06b43a282170fda112a1adc1d3223a0d6c8a990ab097a215c44a912a86b7003405e827d20423f141318147157a0d741ad834f043a0e949188be883a7182427381d30b66003433086c710121a6437283e10bee358c555881509061f544148a4507d62252372c5b3069e1b9234cc25f0fba148412f86990e2e25943f348099012097c7dc48098a421a6438b8fff0fbb0f842fb8d631556205424187d5194e291234ccb61142a) (ReplayFast.packedGroup 6 0x395c73f841909c10b0e1608195033221e4219827725820b0a270c435077d02ae0cc8195015503de27d80f688d717f4382439d8c0218ba16cc5f715550b160188d5e858706640ca843305890afe2f9855e851317dc45242138bf625620dacb09165e018c54541b191ce37c2081c19903261bea018c0311b8902ae13b8058806300c405181970326038c07283410666136c308827880fb0fdc1b240678b6e4a22025c75700cd00c66ef81b100fa012c05e85a106820cec2d28345006202840a384a704a602ac2d986590426123c123810317ba36146cb8d8f0c8e0da40da8ac2842716842538d371a9a4b2c1b483891a8a29440e0833d1a9206d61fb82c4815702ac161403180fa064c0cb80e304ea095407284ad0362172401882891a5106c60258df6827317ec5eb407d80620dac03e80a10361012e018836b0096028403e804b14ae00c409c8daf032e064c05080e5095a038c12a8199068a0ccc72f820d01663464013807e8273064c0cb80a101c60394256825514ae04e401582891b6e16446d6404b80620b0c02581b1032e064c0da80e9095a038c10989070d2e16ec0008199002e00640e08375057e20146d78e5f0eb64a5c0d587c11a310afe1ba8c1d10020d843ea88290cf611c4120851310ae08f2109c199032e286a0dac1b10096064c0cb81b500020394351890c836b06c413a8255009600c40cc8197002e00640e083af121a1a7c48685ab07120b0c1b5859b0332064c0ca833b0b4a0d1419982c5057e083421986f700fe1c5c21c81f907ae068c1ee8361048208ec3e987d1237a214c42f81ad1b6a36c46db85f30ac106c6025803106d616842cd8193032e138c0d880e9121a06d4528404b858600c41b5804b00fa0b0c0258193032e038c13a819703260b0c02580e5095a038c12a80310512368a055c4e70589012e018836b009602ac0d885b3120d06c62d0859b0682064c199819709c609e407440ab851a22a2025c5a100620dac0cc85a5032e0ecc00c4031809613840188199032e10fc0a38dca809700c405082c309c2051c00080ab068206640c98333032e34ec6c48e13121a06c4074804b04f206d400b404b832e064c6c481b101d2166c0cc85a5068a0ccc13a85b31c761964719804b1c5a14f421885210102345410988b90c2d06c62d0859b0332064c2d28345095a138c2d985bb1c761964719804b1c5a10c42fd808111722ea2025ce3b0332064c0ca843319f604dc0d8889f00fe10340fd836f1c6e1c5c1fb804a836336a471d859b033206542d283450666345421c8213040206c4491805f143d01f62d0859b0326065c27180e48063374c2708193032e29ec07180e504aa12b4018807d0583221c6e541398326065409c407d8b7a064c0ca890d173a01f409cc12905b204aa03ec5bd121a1694160802b06d204e42044031832e064c07284ad01c6095453d807d0b7a02ac27085a10b360d040ca833b0b4a120c252861b08da090441687d9047e0aac018890d173a04a423582c100564a243768679086e0e74369490d921a0b0a30dc193032e038c0728255095a39da055c4e1015634ec30d861114f5186e0cc8197028e10fc69b40ab8156186c1238e3f13160024682461b814213840cc8193032e186c71f80e301ca0954256823b0fae488c236848d087e389230dc0a10b93064c0cb80e30b920392055c33b0682094c2d084a709c206540cb80ab1b36091c2478a2b015226d2055c5a1094e13840c9833b0666065c30d82471c7e24c405580b71322040415f89c29263091c2d084a7032a065c49880af12f924c62d084a7091a0fbc712461b86760d0412985a1094e06640cb8103091a123c712843f1c7d040e0c9819514562aa40818101244d138671884e1032e066421f42c18586064c0ca833b0666186c160802b02512436944860305890b0e2cd82c2851306640cb8289002d241e27388a889c335040068e1880fb064c0cb807d09c2039213bc61104ed0a260cc81970382286c144427784ee2434483491d923a38b445c8e3a923b104c20e8e50921b0d14199820d0b3616942188195032e37646f88dd31a5e104c4738a1f015226aa483c1990326166c2d28431068a0ccc10680851a2122a6051890684ef09dc0cc81971a9a003421f8e208df72dfc4a0805f1529186e2cd833b06660b0429d8030858b166c19d8333115109de1a7859b06760d14199861b04ee008401381f90df616c42ff82c50a8200c237dc2770332064c1a28333041a02140cb86fa90f334bc0048cf08df70dec00c427784ee344230dc277068a0ccc1068199032601fc68842c78b72265213bc59b0b4a016c21b861b068616e41a0833b066609dc163873f05821abc01884d70a750b1e2cd85a500b610dc30d85b9069e0cec1a286fb09ae21e4163929d03f10b1e000859b00460b1a43cc61b0b720d3c0cc833b068a065c2d885ff03f210fc6dc46fb8b720e1a30dc5a5069e0d1437d88790cb2369c2da861b0b611bee37d8a7b120f166c19d8333014222a243cc3330b361d0447385a500b610dc1a2820d0682064c0cb827f10f226ac54d8b8d16fd239e1a0833b068a0ccc473487986820ccc13f81990326106443c8e5713522e1a473c201252522e620884191a290b1e29e82c691530afc55d489f8332064c040488786820cec1a283331545215e1558030858f)))) (q (q (ReplayFast.packedGroup 6 0x3744007890f1b92010c0508c1d1a5a35fc1758dd707f22082021c90f1b920d34003800f008635fc175804f1bad010e007806d1ba2243c6e4834d02ca031c68780431bad013e01283ba8087104c0c8818b00ca4a141bb400f801e01b46e884b91bf612ec6ae85bb039a1a6a007c0e31b4201b46e884bb1aba12b44878dc9031e06340c892cb06ca34b40b7804f05b20684021836d1252003c4bc40438086013c0c7818d0322062c2708911124224ac06784510b311386021804f031e0634007804d08ba03a44bd80730f510c960c7818d03222494007897285b3066c00d804d104105be256804300da374425d8d5d1a5a120c25c8dfb031e0634993819f03461e8c6f182490382075412086a901761c8c3be877b02de4944431882306da0b646bf89631bfe1aac39b8def0eda37a432385f30c790b660c8818b1622019468740e39b420e244878dc907520eb407187971a5a01b46e884bb1aba0d340c6818b001233bc9a88d7f0212144c29185211bfe375c301802507f20f620b7c06d1ba21df48e691bd02de0dca071cd2d00da37443ff877f06e6038c3da816f904206ac0fd840d23e2343c94b8dee81c734b44878dc9031e06340c8818b038206840cf824101760024241846719de0da4026804f035224842ba892e80db243c6e4839f00da35744878dc903164b2c55c84831b42038c6fd81498b721382071c4bd15da31ea036c90f1b920e7c03680a11afe34b40048cef086e0cd496583651bd20c9424183dd05b2375a036c14900da010c073406d8292243c6e4834d095a010c1cf80e3087e001c0b7806d1afe0bac6eb802506ca11748e8416f887e0e7c0b78b9d23a2247622e81668293247449880d709be243c6e4818d0322062c1cf816705920ffc22e8149124124c64878dc900860e7c07d80eb070215fc08281a885d706340c5852105d6225248ec90f1b920d340038d2d00462082487c00d1a5901a60c8818b0402485c93f80688fbb098c3ee42bf883a0afa432c5130e791f1e43287c71621243613d832d04a51dc63b88ed890df104c43783688e0f17ec383490782a212b4075408f8052023a3d3c5b909ae1204143c47d070e2c7c2b88957035103ce14380c301e51db60b4855f0eda068a049c0250125152e16e854a889311243d3482f8e8e10f441746998ae211440d441c7838e322c10e84ff0aee1a640d44485804a113a14cc3070346068414c848491cf16cc51748b98b7222b61cf84e091530d8426048a587f2059a44fc4df08520e02443c247140636ea270c383070a041427048798c0615841b0852f07b118ce09186331c35183e2ec8ada861f1acc90a41b7836e0c3a0c3c60f03ce1144270412b8256061c098466b90d619aa3e7c387163e0dea399c53308fd056e11a815a8c770cbc19680fd029e4d44970426b850a069c1354223831e154405682228adb15b4031863b1491081639987cf040909a639787e504d10bf617e856b02d9216e96b8227065a084242bc18d0aae489414745e3846a178c3ba48338d9a06a2249c56b0925061e1858186905b20b441989a1018a2672419c0bf01822c3a416ca871312030c54048138e962e923e8d1172232191c88d47c189a2028c3d8857501c91e4616e830902d11d5e2de85b7837606f40d0819f061f0c3c2db472b87a20b5c0d9807c8e4f12740d4471187f20c72382c50d0df7114c0d444dd89ba0e1a376c25f04c23e9206dc0db03091b968769111057241e230cc619220a123c7e646d18e56443235ec22704191ae62de8225163e15c40d446b582a64a02066c25f035e49ac06646a38bf22b1a34fc7d3104a2faa321c5f90832190c1e1469988a20e9e1d383648c3b18742404697894200c2324c3532539186e1a7932703ba034c5b18617874a006a308c90f156217dc897446b882611aa018c03108f9172692a81aa806300c437245b7806222b22d2c0311025168601887268a0700c428144478062111a2a5c0310a95166e01887108b3300c434c458f8062254a2c2c0311319024e0188092889f00c422743f580620fd20fbc03103ed15860188b2c864b00c419241f1806207c22afc03112951386018885a890b00c4324443780621662190c03106410c76018831c807b00c401e42c980620b2210fc031043d080e018820283ff00c40ff41e5806207920d9c03103650dee01892ec835300c40d44169806205a21a2c39907e20d921a0c03100520e043c883da867708c43ba4333992e1bfa17ac28501861af407942c5833e06841b292cb0c4a17ac2f785b30a1219cc15186d0858700a417a42c18bf62fc213bc30f010906c6018839f09b20e041c281b125961ec4228849d0d69082e2ff893e83630dec1b2419989ae38e20cbc6b91469065630187430a6600041ed419390661212055c411169102a61fb86010c5100c643c82c1032a066421980ab08060f740cb82770b1e00840188d170b0a10fc00c8d1507122f1c2088d1c806300c4308834106760d14199929280630b0416188790332065421982770b1e4b0401082c50b36064c2d283450666065c0d2820b006210dc0d884e1123a2a6c4d58a1f02a602a469244e1858209fe2dc810389ae31b2018c345066621e41608195033210cc13b858f00420694105819f038202ac20183dd058a00c42cd83410b4a09fc21b81b10356040c3dc8267102e) (ReplayFast.packedGroup 6 0x152c17886810c0e197436b80c3031a0174026809f0336101c02d882d06aa00dc02f80bf015a03064cc8997131e110416840bf93be27744dd89af13a2086c31c81a6815b031427589b7137e26f4042c44101ed017e4dc89d9018a264201bc291006e030456f80bf17f901760ad8ae105ca1c5c33b82a302d217fc37b82bd12d60c2c2a580c305161a643c8865d00ba046c045882d080e0d5402f405d95c21c5c33b82a30bfe1bdc3c8815b05ca05a418582bd12d6152c04280e903ea0174787406187e606a429787350515017e0cb8303052200da02ec085026e3c8c0cb830300ba02b4030805e826f021406182f505a6145c09b8e9085eb0bd44e892c7131d0bd63bf80ad190d01760cb8303015a27f4495805d143d017e4f8805f12450b4e0cb80ad060501860cb830300c60184056892085a313ac07b42cf83da056a0c8c003253904a62a7870c81ef1d1c2a780f680071c5c1a883530252000c0c842218b3a101a10cc2a302d2152c186828b0d5e0e3436941918bfe1e1437e410184621962001c0030e2e2b8433b815b025217fc0cd81010c5208c44a24101854607d41a9834d06a20404145830d0abd040629e8597080d03de41e87c90e19000e570815b05ca1c5c33b82a30b5a08c40b482f10bbe178431286cd16c21704001812906a600141a785ff0c0e197436b808b029a126437e86f719fa15cc11081f70ef2287404380eb008e056408082d301ee231c47988ed11d2233c47584fb0e8e10f442b40f781ee230c46088bb117e22f406280ad1f2503de18080f70e8e0ca42c6890311c2239446a88cb015a0bd207bc19105a21f2438688f711c6238447288d511f6232c2768219050a0b3c07b844885a30d9c22682d111ed0b4e169856711b10d9e22688df06ce2322226c19109da1132080c30111b623e4482890111fe231447a88ef11a2062c2b5810109e620ba24cc15b0b5a1c5c0948ae105ca19dc2f082a3046205a42ef865306a600141a8830d0a960a2c29e856f09320072079c4eb01e516b638b815b069a0d442d685ff0c52046c04585eb08b2101a094cae102b6066c09441f7862e00f2094c7170cee2b84151815b05ca17fc39c86290f0e07dc00280030abe022c0a7830d063204a20fbc34d06a217fc38b86f7057a07dc20347878e2e17fc33b8ae10546056c17287390f0e1bdc15e855e8f0f17fc31484590b3a16b4151855f05461cdc3c386d28e7317fc38b8231040605a437b87390e6e1e4c2ce86530da51e4e41986588c9715bc0d443038606192c56b805d174d192e02f806115390c0e4ad83031285065e43089191226018c48a40c3832e192c06280c312d915b65308a7f1412289451c82ff0ad91e063c986588eff02b406045118ae24ac224cc51102b203ac2ba81a888b73c94006849882b70a0c38b86770bfe18ac22d815b033d14b6142859882df05bc29681a88efb17cc3fa477b875a4b2c28580188dd31ba470d47058c0614cc1e946d187ee01f428383688d2b106466f87068d1b135c21485b90e0a0e1232dc389067918664e78c8b075e4c9c6ca81dd009a007c2e2c2a11b55155e19a840314e90b2e01282cb000d15561c78c948a6311841b244238a620ac2162c1dd075e0b121eac53500560f54214842308fe169424040b38986099c059433b8e2e0d94141833b0c51060e04081830105154e0008696892f125c7d1904d091a416a24bc5531f36125c8254553891e122c7ca444d889a20f2060c0c101862aba180c3010aa6153c2a88a588aa70c04529855718e50c062a685530aaa299a15ac3010ad9025615a80948b331d146a84569846a1962154c51105521b4a181c961126a246c4a68303017e15b2270c6190da244da079c0ad01e5081619c871c834f069c1024305860a1cba26ec5970b3a1392265c60307a5109e2138399070112de2088803102e267c1ee895488670fc40d444018f862b2436743d18c06271c330923308a621e21ddc20106dd0a2e2ff828a86ef128423f4325858600a42b0842507a10bae2f98e6a85b300a4227416f8902042e26881a881cf21ac61240e3857214941e188150f321f5408580b50479015602984b700a9035e0fa84010505015e00080510ad2015a05dc5b909b901b627e841d163901a621283d68093012402cc059002637440078ddd073e31b40d881e7070216e46ae8da1081a0fbc6fd8def093a099c2c280691a1d01660098dd1001e377426c8d5d121e372426b8dfb095a063c0c581c71bc6032495787890fa6220c6e1826304761a343d982410d6237d4250867a8027004c024c90f1b91010e05184cb01f6039a009c3bb00264b2c1b4923307120f742018dd71bd217dc5e384111bdd004e0078ddd06a61274696800919de12846fa806d0092120c0c7818d01761e04071805900860ebc00980111bc60924045896f130a196c2e2898280b3038c0078ddd094237d41a9849d1a5a0024677806d0092063c0c68191031610cc49089111bae0244150875d05ca36ac00a805901ae0cd449483dd125a37a41b687de81c7003c6ee84a11bea0d4c24e8d2d001233bc036804905ce106c9704049831e06440d081a30eee0c940f880490c76245a036c2471b85010e19a86611bd21a546eb400f831e010c6ae800f031601b46e880c9255e20949348801121e3724027c6210712313c49d404380da)) (q (ReplayFast.packedGroup 6 0x7fc96544ed87fe0d92272c39925950b8e17180c119790e5e3018345072e06341f744e388661c1437d836489ab154c658859b199d133601584cd0c0200ac2c783d6899b18041f9864b0a0513262da8648898b15bc2bb83d280d300a4034449985d2068a24ac4a10005118e1d481a888c306a410f84d50901113627e841d14b5085e2de847d042e1202223c02b0a6a111a224c529035111061f981a8881f099c6338d910d1d101e0048ff88807100c004800b1fdd100e3f48ef487db3a8c0068ed887ab07240e5816887a309440b4432587ee1b441b48325094d0f3627f8504871b17f442a42298a4a2cfa037c01d002e01bc11486be86cf00ac052844e86bb12e436242cb84020b2a1a4c5f70fed0d1e0268d1a86830a8401e43298a02139218cc35114d90c2e359925c860b1c6c3154303a46619844e383018a0e0bfe21681a885fb127c264847a85a70aac31940bb85a602ec0d442f58d3e032a178c60325110bbe1cd84c707090b6e25683ec85a70e6c45541818b3e06042bf838685a30cc413d42cf83262152165c6b51199047e15c811e856b1e544e2429180123b22147c52112cd0a16431864081d3097c074426b9fe2002477b426987ba2aaa118c5ed0bcd088e3288f48843719e433e850923b908667618ed705723baa10bc9570d7107de2de88ac83df1f3c35741b5871e0d247348374834f0bfc1344197804a0f420cac0a507a9064614b890c831f123c443418d88560d020c2c5ff140d05f62fe87cc81c3165c070416d8a0e4caa0adc5f90dc50536184835c826f0d4416541298b022872092c5b912ed003e0078ddc8027004c6e840f78d8e19dc1748a4481eb1aac2bc86a681e70cd420181f5011627342f192a1033e0da41b2858b0bc618c2074c263218903862ce84dd04e6138a062c50108c206a205fc451087213340d440ad891a13e2046c2ef029901861d483fd06c9000e0ad800304621c5c33b808d00c2118c0c885d30cb102360ad87170cee000c11880e080c32b84046815a806b0c5c18486f680071c5c57085ff0cee0a8c01a80030b6218a436680bf0dee056c172805f03ee02b403040c38aea0c2c0928184818315e451940bf8e2e17fc3148677006a1b34001805f15c20a8c0ad82e5006e02b42d880618bb2018400d40ad88ba08bc026809f035205a4645840702fa1252042c6fd0ae61bda030c5db2539017e228869906f60a2a02eccfd060e09e201bc309007900d638b85ff0c522b840ad82e50cee0a8c01a86d305521ef42ce803703ee017402f83fb00c2066c00f4061845e027c0b480290632021a02ec717006a1ef4570867705461b4c2ff862900ba1bf41e2805f82b64b2c0fa822080bb00dc38b867715c20a8c01a86d30b2a28ca01bc7170cee2b8415180350da616743de85ff0c52056c145805d03ea00dc1e28511199e101a01bc7170cee056c01a87bd055200dc57087170cee0a8c0ad85ff0c5200d42eb86d30dee0a2c3de805d03ea0aa400182e502d2152c18580e9259608840ca83cd014e001a02ec28b0e2e17fc37b8ae102b619dc151853904064b2c0f78220806f08b4117801e806b1c5c2ff862915c2056c172867705461b2403082cf02d21cdc37b828b057a066c01a853d03fe06a41f2845d02b2007a01acae10e2e19dc151815b0bfe18a436482cf03360b940b487370dee0af44b5828b0d320c2c3c8854b05e21a04303865d0dae15642b7803500ba0214056803700be13ac2b6818d0aa202fc0608afb17a23344031874b0882124a060c7450e5e22d445b88370f5e2114262840f088205b457a40bf97f232945d8872f0fca09aa01bc4eb025222844579319269e20d439780bf006e062c062816d01ee1314135840f176500de3a38a0b15ee00dc56e40bf8e8e2fec51d8037180d02b617282a302d20bc432e8159017a02b409488a1115e4c643978c9315d22f04031816c815b2efc5738cbf056a3242042c2e5054605a4178805f010a0a14056872f14d22ee46598cad05b609ac3f0818d102502b645988b50f921f841358a21051e2eda042cbff155e2e0415a8bf280bf02f40ac405d80be2ccc5868a85018a017202fc05f0e5e22cc45b87c90f5e04a459d8b15151606d459780c505f9017e59e8b4b16622d1c50884eb0e8e00de2208856806b2b8438b867702b60b9415185ff0c521b2416781690e6e0a2c37b82bd0ade15640cd896b0d320c2c3c8854b05e21a04303865d0dae00dc01a805d00be1cbc59e89a516962cc45a384f1031e021202fc8b3116a1f243c78129167615b44d180f31629017659a8a8516020ad459440358d021b5c02e829100be02b407a878b115e1cbc5598035154902b627884f715bd017e148805f015a0c1445a878f01ea13c427b8c86815b0a446498bb317f613c401a405f8522017c056806302da1eb43c787e101ea09ac27884f717f902b65138bd117722f2c3a384f70882088a02fc305056a22d43c780f509e213dc5da405d80ba25b44b8897b056a261a02ec0bf00ba26b44ed82b5132101760c6855100ba02b402f84eb13be0ad44d740bf831a27544eb89ab136e274c16d8637042e14b2056c44113ca0ad44d8405f81ee0d1c4f5405d8182264a01bcae10e2e19dc0ad82e5054617fc31486c900c20b3c0b48737051614ac37b82bd0ade08642dc85590b2e1e444b586990616) (q (ReplayFast.packedGroup 6 0x4fc044845d021605bc1c0840d077e2044928806502a6419a061c0c309922ae486344c9801a2ae47e440c381862ae4862800d1f8d030e13180c30992106c55c9066899313243b7c237213913260e683230b7a1e7c78a81bc846f002c304421b92ce42da06dc4192309030e0a982b90a4a1c8202ec4d901461ec471c852b01b608dc02e81b10a2901762ff84c90e2e030c02e821a86fb0df42b34041869e0e7c0b3843f000e117402091d08eb3457c1a5874b8a261ec21a5c2010e0e0d2c4088151237a47942c5474794ba41023a2c1a10eb2068a361c41913e51a6e2fe91108c9b17ec2fe91508b33269c42a85fd1f1516362fb85fd20c515d67fb8b971ff115ae1ee880a87d314945a482b9102a1f5409383e881a72d947748241047a106c15c9088818713643d8858b1c7221fc06186f6808f034c1a78047000d138e24e84e28acb12742ba41ef8b7207ba267c595099d154626b856a85db0fdc17640bb8b7202ea05fc577017d038e2fe80e28963028c36141038b7a040a249c3f106d1042e24e810a88db1dd42c6439d87ee0e720aac5ff02a90eee2fe88d2867716ec34d405d852e01720c5c18b09250c2e2ff833a82df02940b742f98bfa17ec87542c18bfa14942a8424584c61b82121c3e3058101c600c80710701070e13091fd23e62e5c185888f048a090c17c856503861662058c419077502be25e80b11cee11b405784b086f30de4241864c85eb20048e6926905e90ece1d984c08d83136421386c08aff04142bf474189062a3239cc8b921f9185e29086168e6b025c348472f804e2e621d2c1350d250bce2fd910a83a70f6c0e982f287070e941c1470fa2ca179477745b59dbe179488a432983820ca21c1c5b507051c3637a80c10df91c162fd85f723311bee25c84bb209d0c861908fd88de30d3499846e995f2030414546e38bfe1c5c01a46cd8a422c82109c41104251b1620c88888d87018401886c1893a118218fc5fb063d1afe7e681b11f9d1ae67ec82cb88320b2a35aca5d225919562fb86168b4316e45dd4451a2363b94360910a87b716cc4f3426982ce0fbc2418268864317ec43641b38a66180c000829b07b6168423d81e52595024e01286a50ada024a0a4c1b30cc100ee17d825908520c841fb84510a72180c0a492cb0ac219545664039807600e43be41ff874607fa352c5b909cd1a7e2d48491a446200c25c84908d33051c8e9468f828e0c62332c0250c060bfc1eb83db0a5e0fd22f4c60307f21b0c29785e88cb310741dd45a187e20fdc29986590002168232cc53306ee1d0c2d2860d8af22b32267c4cf01f6036a1cbc603011e14bc215839706420e02181c3f900d20c0a2f4c4630cc11106231836486030c0448583f9138e06cc3614301804a242c91989c700660c021c5c7430c1a13442638440812714cc3018093071617a42ca86548adb14cc32c860307b62c142b64659898e1c3a26ac4d50a1119563a0832d061a1992306c7430a66180c30684d105c5190e10086428ca717ec5e2465187ba267a325c3650c83077c31cc3dd14ed17ae2fd85ea8c5b17ec316463781462bf2230c0a308c118c620885fb161518b620885a923ce200c681444587121112314cca90b51189625c859084eb136c13a461b9006048a30bc6172441105e28f84170c2f120c8f783688bdb4b2c25186928bd7104440745e79052321450644e58bf64212177c4e505dd17261a6929c89bb028c13e438387060e12194c38902890a1e26c87b101460a1a0c3c18706c9013e911804e8593137419482c885ab0b5438183dd1c7915ce1cf83ef02ce1ca4267877b0a160e04020878d01ca01e409e4239847205846298d58897f107410085c8843b09cc355404783ba087430d91b30c2e01c402342758b760d4c051827509021abc2d885730de2150200fcd95191617140ee89cf075e0b1430c84bf0e4e117400f45e38a12333c65888e70ae607fa2f0c5bb13c100de0e684ef006e06e22d6c4a107dd0bbe2848cb105de1a641c344e589a2131c25084e503510e0e2d68382857f080415f45df88320c9a2edc20114f1141e2fb91fe88c70eb42314139894232c496583dd071204e200cc50b0a0e00622d0c40b0812128424e86030b422b3209fc13f00311766130825f20ad175e75f8f0109863c1a2e9c59d01f916b626385848b370ae479640db81b603922c7d0f71506420a22fc14701ba08ac8b84185851615f40c2433d94ee2c1c19e429d8d4a0a743574055804a0152229c45f00f9109615c823c85db180405482ed0c590f4e229837a85ff109417f439b87360f4a2bfc07f0afe10c22c6c07d0ca9162e051924e8b0316542534575889206a41ec84c5000212022b5c5b90f9e1a921cdc49d07360d8a1e9c56b068a0f4c2b6c429035115ae28185ab06d212741b2839915a206a2296c52d128d159e10f847a85d319ec17486768aa31c94374454f893a112229ec08f0a5b16ac4394499879e126438f4517a1de22c483d42e985d21c7a288ce3505cb0b940fc4509894211ea1fdc5b90d1a18fa1e2c42b08520f141fd8441074611ec285876e8a0b068c3d189ee876711641d9450389a2131c219850307320d92281c4c702150f4e1a2844907a508b61168b4e89f707943304447814a111a062c029030603141c144f78a0213fc96544f38aee25a2278c4a11962) (ReplayFast.packedGroup 6 0x7be15c80ff03de085c7a2409381ba024c7ad40dd80960ccc06e41ff80163bca0f4c00b1d8d054e1c0852903fd037606e81e9043616e41438152843707a455c80dd0126012c0a9827f20ee012c13f90672116422410d908484ff14d43d841e981ba07a413f85b9050e012c232800d001621dc18c8eb68697002c774427f84fe012c051831903d20c4e00689ec84ff024c07f80751572037413e9033041e40b48229041208e098410082b916f907a655c80dd0126088c0f485b9050e40d20f4c0ff0dca43b484e9207221d054e095902681bb03740498152832b0cbc39f41538b72135c02583130d1a0e1a06ec0dd01d30d6c88740dd817a2ae4025812b012603a40a980dd001a002c7eb81371d45054e0258093157202f409580e902a6002c18c8ec282a7054c0f48093157202f409580e9001602f413e812b069609fc0ca434b8632012a165c7e720cd07a6049804b017a04ac2cf8ab901d209f418c880702a6002c0cac075043233e4556412b80962b4c025802b014a065429a84c709a213341fa812b036320ec3a240e9844602f413e820f00ea06c437281e90b3e2e545be86891715024e02586a5009614cc049860301d2139c165800107b22994582837f078a102a165c5330e860e2c1bf84ca8363083c111868105960efa074c04b0a66024c301856d00021d0c39986e90e1a19d40d083eb0345012e02580e91e99040e71c85370dd103a6074834b0362012c81c40e98696012c0748103117245ba081c04b069603a416787e702050b3e1a785f1090e44b2081c04b2142040c89640e98696012c1e982cf01e643c4025826706960e143db87d50476090407440fd9fa2091c89540e983620fbc3bb80e9093a03f421f43d380960f4c2de90a087a722b41a5439b83421d743658252859f099c1c2875b059d0e1690b91288697012c19acacb22050cce2818345073e0e0496584290e4d02ee281839b07f20b841a283fb01750b860d9874285bf07dc85042999dba00247e8429185560cca10dc2610d45085e2fc859b146107be2fc8cd2835f1ad4894419984be1a8a0bfc2b919a5042e3fc9102811313b40d4405d9f9200348634057948e442a025c05700ba135c2dc804b06be042c1c28b1f070e087c2b383d30aa212ac0f786730cde0a6437c405780ba012c1da819909ae16e41af8c6d0f4e0e1458f8387151e087c2b383d30aa212ac0f7866f0df24a4417082df00ad017602e8089021505be2fd87e6821706c40b740e9923a06c4066c09f067e08cc6d5893c8113017402581b10b5a0e7c21b83ef02ce0cd424e83ff027e042c1a38381034614141bd8cf480bb017452090ed00bb119402e8089019a003400580e902fe1d9c3e584d90f62085c2898ea106963ac20bfc7e7043503a62fd8eb0819b017404480cd0ece136405187b1042e144c0c0834b1df600247fa40cd80ba2ae41f4818101d2012c0bf82230a6e38e40d784ad0f6e03343ea815105210fa62038efe8523103c900872305561be45f0812c83030a447db405d80962ae40c083e9001a3e4c3d8805d0a26226c7eb43e983022ae420d800d1e1e3eac35c8fb48303012c55c841b02fe40d4111841b076a136405187b1099e0174289821f03260e8404e8381003610340e083c3102246f40d5909c82ff02f455c827d041e088c0bf82cb1e9105fe43f81810a3605fc94d43bfa2c242348af90b104ce2b621c6d21d14b90b2e83c80e902a62a5213fc51b0901018e2fb9108809711941a7804b0b72135c143827f0f4e0e1c2d880a5081a17c455c82cb011200bc0318f731eba0fa479840638b72003406e8f1100c63c7a165c04b09ae16e41c3834f0b6209fc3d3840d0be20294165911121da0fa483c42cb957216e41a785b10be2135c1c3840d0f4e0a1c006800b01ba3f2c052846500c63f247d98fa70596407a031c3e91d3e3e3c7d4824d1039012e025806303623d24031800d1e1d018e02581b1071a0efc20f898b00c5107e02581b1071a0efc1b586bf00123b621dfc00d00163a8c4c58fcb001a01967d58fdd00ca3f7a1c6cab910ea427210dcab91d41018e372875920f2443c888826100c507564478b1b23f9012e0258f23009607541cf83ef02ce12741ee841f027e11740858bed070107560258ab91afa107c0ea841b04363d9c7ae8f691e5e099c292889b111e1e847b1421b883e075420d825f049a086c7b98f310dc23db210dc00d1e163c7c3708f1a83ab1f9c749800b1eb9022604480d39d2a00247894089801a2522032c5fd141d012e02590330096022455c902d01a603cc2c680652089034e20d802f03aa4194827902b0bfa14948ff889b0faa034a0eaca17208e283c8134089809605bc3b340638a4a48043aa87210fae018c40b8b4880cb21543ad8746809701940ea8ab90436012c1c690fe80970e7c1f781670c2612741ff813f021602241a38381033e10340e0804a871b43f420d838d211a1494321915e871b106c13385fd071a223c83b879d0382149441c808b1136163a10dc41b217241a4292821a83ab0194061816f8b5a0e7c1f78167093a04fc22e809f068e07540ce40c38fde1efc776406580ca030c1da824d02dd030e061825f077e1f9c34d800b1dd50efe1cf83ef02ce127409f82f9868e170a0b7c6110fcd030e2fe87e680cb030c1cf8ab907de059c24e83dd05f2))))) (q (q (q (ReplayFast.packedGroup 6 0x17c455a92cb06ca0b3c0c9806100be041e8928fd1031e44aa07fc00f01b621543ad81af1e99017e251805f0e2e15841c0856f0e19036e05b800f05bd02de05b800f220502de006800f1fa101e6007804b8022448a007c04b00f2003c5378268809701e400781f7016e14840e3839f01fe004445c88ad259609a40b384830bf610d432683dd08de49f489f8825104e098443e923900960ef48a6840d1a7a1eca05bc0e904d101e600890f3001e0e7c45c88ad0b56004489a801106ca0f7403c880b227501e600881870bf6428c1b283dd002247fc8f491f90faa11a42899139081a48041308381095a0a42016c419246d003e007802d00f202dc0a385e503fe090c0a385e51d4902de007801100f200b407f80b708be01440058eee80a3000404b81f5139a4b8c02840b78022003c03c802d06d6002c3874079801e43b200ac5fb056a2562007c015005a0044007822b0bca01e42fd800b1dc901e6008822b0bca148491091e9091a0f8c751400f85e6011c01680151572016c84e8bbb0b72003a025c0db00061c5c1208840801f148400887e70b5247fc91091e723d201e43cd92230faa103421e854d001e3734883910b221e0acc23884151b7612b4275883f04820e040c5883103420e2408481c1016e0c3c24d4015805a0054008822b00220dac00585b4805b00b4025810714de2bc2083c02d21d901c62fd85f722e5016655c90b0809700b4008915d00221c4a016c34f00b201c401685b9253a19342d0402d81fe01c41a78011009608ac003802d00b2011c57885fb0482148407f8111229e4534083913e822317ec2fe824101b61b7a083c48b023903960048ed481b7000c3a0881e809701640258f4880f71f640e7407180b201c42dc80da80e3016455c807100f624cc7a9407b80f624cc0728261086a0752072c28f235d036e21a8bba80f724cc14790e480e33d2403180710a4207548f3826101b501c614790c080b3005455c807b0b720d3c008822b000e03fc038929d005a090402c8f85023e166202cc0110fc603fc07285a923fe052c40b87d500b208f4100869481cb436c404896680f7004455c834f002a08ac00380ff01ca00b4120807b1e823e0c18f8f8080f709040088a7d002216a48ff91fd0296205c3ea807b047a1c1c08386c3214500b64e6802c81cb01c400a407b94e6436a038c07100223d3a038c0112266177c89a4059802244d2025c28f22150056882801180e20d3c025805909b2028c3d3801502ca0042038c05909b2012c215853d02a614b2008c0710f6218742a0838102f61f042c580f9002209dc13c4079a422443a00ac05901460d3c003805909b2079c11280a3009601e403d80e5002a1f6a06ecab9213901c606e807081d317ec85440718096016405184d908fa1b041a780070a2a0e8c03840dd8096016405184d908fa127c230858507420e02049c50d012606fc1cd4093853a065436a405980960164163835f0b09023e006915a80cb098c8fe8a7106ad016602c83830095016602c903304f6426c87e8065066643c4537826700963f2c44780090382214476b4059809638540498065011e0ccc8a79085225201648a8864d141d016689f805906aa0dac36b80dd229a3f640e1800908a2064a06ec4a105de4b2c8e2839906f9023e03283330126023c06e811101d20b2a088c1ef204d03a606e8d9e811f024c032804b072e16b4047904502de44b2047c04b072e09840749039208617ec04740e980960e5c074816f224903a60258397073e4b2c3f384830bf644ac4438fd0812709ec854827b205a019413d804b215a098c2d690ab01260e5c08890a080cb0194062ca4121d9023e4f18f9280cb0194575903480cb015c0258e1500ca09ec062808f215a42248ab85f90581023e032827b018a098c049816f02fe023c0959081210e498c845408f809610ac01485f111020f5c04783f301d105fe06e912f02fe41f2049c093215d031611a80c5225a42b48a985fb04be278c7ee40c5846a08a4062816f0fce064c12687f8818b08d488185fb018908a611a90ab0452428211ac04b005210ac2998a648453098c088c5fb13c63ed205dc2350b4d019611480bb022201942fd8334822316ac02580290856023c1eb852903061174074c449098e2b8a032c27b152209ec088806501d109fe006910e822303a41318cd323fa0aac120827f0eee1c5c0018af90cf211dc18840c584c647f4120909d0222223a05dc34f018a02ec0c9929d01b90316025842b018a21ca05dc27b152209ec14380bb215a0b2e84491570583097c93040bb84f60a1c032c2cb017600340328fb4850f03a41a7929d04ff098c8fe824103461f9c0ef90a5213a429c1f08a76818b1344062427b809616f40e6879f037a0bdc104827a84533854025421b8382196a10bc241241107be06e90392066411482382b90e4a08a2095c26319a647fc15c87d522aa2f9c7ef40dd8bf62ad205dc0ff0dca444487682c12205024e2fc90a5215a498c855404b80960374049827f1e5a03747aa80dd1e8e012c06e8093014613643a18f5b0bf20ae48f991ff04aa1e642c581510e960432049c04b012602ec06e8d6701ba3d1c06e809302562ae4791804b0d4a3d6c10b8f3c8127024c06e812b1e59024e025833301ba3d1c06e8f5501ba2ae404982b90bf207bc79592111e41) (ReplayFast.packedGroup 6 0x2c488b4399a0f6059481b411f8b2a047a1cbc6030e210e2e1f385c6870f448c11c912c870b06b40d5825503f60c6a1c1c3bb112e10921c0c3810bee17f48ce437f86fe1f9c81b4381a31217d48c7437f86fa43ba102c0a9040a1dd21becf4719d243c21bccee504023a421bbd033164a43e21afc41121090d3e819822521dd08b60d181a10e8a08b40984339a24a444c32c912886072e142ed885903820b560d0819f0482077c16a411d8052047204fc0ff013d05ce2ff8b02815f098c057414986060522013c02702e5012e1da804a845700441154335914a003a00cc019094d0ba604d84a109aa124c22482e90a1a333a199c0a500610c7e2fe81428627004481b43118b7a16ec8c9430f8ce244d2183c52321110c067eb85f51fbd0be68a485f3229d0406398913c815302a4229810085df128465884452595096e76e85fb1dc90626947825a80c301840c4422984524412170cee30bea3baa16fcee50be63b8a031c0632205065629982e10c1a138a038c07121e10626095809b02021c74176833908d904be030807d0da20fdc0ca812f0311040e1a981028287104c314814323cd0b3e1a8853904b2082c0c242cb883a4012163cf530e063d6a160c5ab0601037e3cc87d501bd09d62509232847f098c3a841418a6a2b4c27d82b0821b09d48c840df90520ae429180df047e050408642b5876a003a081c20b02050ace1fb82fa829300044e383f902920f6213ac14722f105d60ba8e1504e90a9e00882959db600247e742918d2e3b9a147c2cd035106fe44081be8513051c8764233a2b6457c2fd8232822f1c1444e918a811b02344f481170df90a1e2908654850b118c965427b85e6440a13cc63906d109de5608fd084df12d42908c4284d317fc0018717010a1582112c4bb0b52308c4018224848709bc0dc423588220a22119d15f162e458208fc52f023d04061ce8101015108a6922910e808308f491387d70906205c02042258906195c965420da25205bc89641ff95de43c20f7c64d156907a6500808083cf2c847ec41cf850a21320e1c4bb23fe203c4148478837f45142fa9150836b094433e41538146054a0d7c2d90c060c0c0d9419587ee0c2a0c7c12f06d103de5b080f70e3d06362b8853a81ff0e7c45683ef068a063204fc02b06a20d14378839f114a4b2c1b280ff019a027c39482330a1624f20c6c5ab0319062e2508cb118960a020bfc525164105ee1ff83a682eb0d4c051931e82e31b6c2f3416f8a460ae436e415f895a300a0a9c4db0901052e26981a882830954483413389760de2095c3f70c020a542b2859709c5047e01482ff14c90476251856105fe14bc532411982320ac2088c2b90a4648aa085c0a50a6a0dda084c48f0fd5041e216842281d300ac37840db883a3e4205bc001064a1caa04dc3f71961021e2d488030bba06d202cc60107ee01842b28368808333141e0402d826204cc5f081290df1003e02090f1005a021c1cf92cb09060104007809b14de22342108738805b021c456839f06ca0f74020805916be43e40168f468137010400890f2810f0104043801121da051c879408780820d3c876808700b30104007907680970104025839f030e426a025c0410096026c0a3805881370104007834f00b2026c9838ab903d1026e55c9068810f4c1c3f7404b8082004455c90b48083003c1a7804120fa011c05b839f030e4b2c1b288b90906036c02580e90002028407f81070bb20be404d83a5010e44b48928a4d124e44aa074c00f00820d3c83e93070531036e02082df016f003c020907d002202dc115910280f3123c03c40b7869e4c1c0854041816e044445c80e9001e0d3c020816509ca367c844404181b602dc088839f25960d941ee848301d206940078011023a028437880410ae603ec07c8108823b42141cf836507ba22e408e802d1e7504762fd8d9e81b702dc088800f00220d3c06d816520fd036e1cf836507ba004408e80a101b600247e9411d8022426479b8a7d0ebd044605b80e9001e04441cf92cb06ca0f742418011117206940e3834f023a04ac2fd811f0136009c08383a5010e1ca427b850b070224f420681c10282411481e8f93031e410a0a0c25f035a492c3dc412ba0822af48a7411f873e0d941ee88b9023e3c8c822874725061b1208fc39f06ca0f7496584831172097c2e1834711fa07040d687b9102e488c3628e751eb104761cf92cb090622e48448abd204d0446074801114fa1f9c81d41098212158403084351a9504260af80a1069e042207fc019028103a605b80e901fd021e01384a30ac216140ba8381010e0a9c106832d0612053c09640e9873e0d941ee92cb0906061c0748d4a8213137c0b8838101d615c413c83070c7604b2066c39f094604fc22e80cc81ff03fc05b41078b3a11740a040ff802207dc85140db80220d3c9838ede816f02dc06d834f002208ac983831281b7003c3f880b781b602dc3b8834f26a240d41268a3f2211036e0079078816f2ae406e80b700160d3c008822b260e182205bc00f1572361a03cc24701cd017e1b78d471845003e02f800f21e1017e06d80b7001e01e407f88b9073e04242f88ab5225a064c03083652596017c0e3810682130e7c965848310aa308c3ec84ad0702109c896842f1b76158407e40ff816e22e406d80b7038e0e7c03c800f01fe)) (q (ReplayFast.packedGroup 6 0x10c0c98133222a0dfc30b935120f504ce17880cf01e604cc0b680430326099e1a687e719d23d3c791861726a23cb20b6c18908ba3f3a021c0cf02660bc40798043022e44743f389e3048e40dc130911f07ca054c241849d011a03c2021c0cf02660bc4079816d03261f9c67481d51e46095413080431eb202340a9416d819e04cc17880f3069a18448ff8ce906661f547ad8f5726a2091c2128f2c82670bc407990ef00e20df2067c2f101e6033c9478fcb1f9e1f9c0998f930c6e3f4a067c2f101e600840b68267032609f404b8b990ef61ca43f388550b520e243ad880306e6103420891f1010241040fd80cf03560704379427d85e203cc0c9839a84cf0d0417880210c6e025c70a877b027e1304046846306c213cc23d416d86820bc4079816d21e60d34038834f0c2e059483b416da1f60bc401081a50c6e40cc5cc830102da155c87a889121fa100413e90f721f2191c133925686830f9c1fd82f101e6184401088550b521f9c3ad88030732025c3bd872907120dcc20691f1010207ec18a81ab038206840cf83410de50fee178863706670bc4079861123fe1f9c3ea9043208e40fc1238587084a120c199902687cf0bc407990fb21ee43fc2838829085a43cc70a90770ad613021e6c08b053e094c17381f506d90ede0069176865346f48e68373065206aa031c00d00c50de605191d286db008492d416d86a605b2028c05123a50cf67ae800d1e2105b68e980a3014a025c260877b027e02340b684630657134c23d430186a6186499389cf01464cd2178c01905c33f2c142c0091dad09ee882910304f60a1488042918e1200343964285a21e41e41f5874c84ef077439a844884b70034881421fa21a3f3431a90788433070419e4105820a10c2100c00d2201078e006910483c30024774418f879605c60c7836482a30d141cf80ff07de1ca43bd850b23a104ce1a68452823b002476e411588863daa085d12b225e161c89340f1a242161c88c40b980123baa022c1690abe0112044c463011102d679484c31f110236295821f08c613b203ec16903e20112039cfd300123b7a030c0611dfa00347594061801600247fb405f85e200a4019811d023e0a1200cc019001e011c1f68121073e03fc1f7848300c200240088ee11dbe3b9477182df06f2017a030c0111fb23f547e9872d1fae3c3c100805e8093227c2b040398022031c17a844480330fb421e82950266006401c80090092065403082e0809300241f6843d1dbe012409782de8093002402482e0807300e40ca8061060100e601c8fdf025e1cb201cc5f500fa3f5a00cc13307da00e475180190216065410c83fb23ee028c148401987da10f401c8ee102660a5476f80b50c06139c0978ee51dc60fec32c84fd0c8e2a4c8ff80e91d22488c421885f03aa1f544488ec3111600a412a808d063a00cc1ee8615022a047c0ef8389050a10cc0d18c5d0906047400c83cd04820db4039881b14bd02d61f680391d4604cc77583fb23fe03a43ea88291d86109405c896280933bac21383f700560da476182190906148c4b183b7104e02d4550403982660fb421e800900721194085819500c23eac7ef8fd7057248445188fdd10ee3e4c34b815310ca3f6a01cc0091faa34c414a83ed009205447ef8603025e3f647eb86590c8e2a4c787884310be1f9c0ea888b005200e47c9825d04ae0bd4448808d063a0f7430a8115023e078c0f0839308660cac07d933d01e2260a0a8cfd300fa3f5c8ff87e7024e3e4c0748fab0572148c3a48b3f0dce05c47ed407d9fa602dc21383f700fa00ac1b48c1d1f56120c25684bb0572148c1db88d71f2609040a8874f034104ce099827703cf002412d4133852a0fb409981e707ce3b741fd80a30c5a3b921f3c0091fa2117c7eb83e70fce07548f48f9304c2144c0a98fdc88bf12c43f38f9283cf04cc14a83ed03ce3b74775845f1d8614945908ee488bf38546748e9083cf00247e88fdf08be3eac29281e688bf385422ecce91e1d04ce14a83ed069a11740048edd1dbe3b94208813319d23adc74881650c2e3b0a22ec34d1fa63f44229cfd9082204cc6748f0f0c2e108a1f6c77307d910f6162843c88a3148c2f3444983ba4c9c6ca875d081e13d4150850e888f07740e9c1d3264d111654b9034887f13d4348443d83ba4c9c1d7875d09ea006a085c02b021510de1108282886b3a6c4458f048217109c08580a5045906560d98697025606cc0ca8732885f44748a98239226d08b60158535045a144441d850502610e567a983950212278c7a782610a6a054c7ac41098bea21ac084442d8a3e224a211c4231f25020e21582b701060c5435e42f58142031a094c6ff025204b2027c25f09760bd402785188853165428085410a11109e30083f70639108e0b28faa883f14cc0a942218442129220cc4471c5110560a18f48881f067c3ae84f5002d101e008910102a6050c29a910287f71f9c75b42e38c062b342bc82e287eb144c0a943f3a1e21f9c81c43eba206104488543e38bf6328a1acc41323f20d6433f43d3873a44021e2c319001d0efe3f39034877b07c40cf432786da0c9a1d3c38908990e961c785f7169a0d24233889a874741042f9903e87433b6c0059100873b441c7a491090cb2442a1aec07b06b90e6e3f38399869a44548898617073102c688c911b1e96) (q (ReplayFast.packedGroup 6 0x44c206bc5ff0e2e022c0fa80d70ad218aa067c07d0b7e160c3778385063607040b1820e817717fc38b8649011607d405d862a802b03bc00a80cf004603cc085c17b264e07746ca8c8b075e369c0854015a1de033c07780f30d5a0df4077802301e61ab40108b9921ee43d487c84110c8e04e4879811903f600545bd84bb1119046604b80210afe47c2009c119002603bc07983810266057c08d9121082e445208dc02301f203cc34b8cb1094202941ee8499259619dc2318517108e134c28485130782205450691208233004c10040f19962128471484992596183c33b407f9e4a028c3164013826603bc01180f900fe0464078801302b24c9c0ee81f1001a008c7a49111220a104c235811b0a3e08a425690350b661b1c10e4159831e078c006851f0bfa008c8838f491b9a48ec209846b221205f41e184b3095e022c0fa84830912204440a81c10b8647348de8a0d04ba095c94c81ab055e0e440fe87f28237104c011851910064a64091838907b6443a078c11900fe04cc0c7800d1e9217f423280f1063d046603f813301de01d4079861104cd01d60798611004603e434b8cb109420c0405280a309324b2c2318075036a19dc08c807d02b2211c3ad873b09a6142428d838503821c540cf407f804603bc07c8021012e014408d932703ba07d40f88735028a05e403f83af07620204184818d080a2264260411b804603bc02881330236062c0c7c00d2221062e2fe81e30a3e00341f591e6823700840798611023644ec0278617208e1bc4845411b80422e64079811b009e147c32a8abf01fa45120c4c7350bda410481f821b2079046e8989133226a21348e481d50fce10441b791cd2472095481d81fb16921f1c83f4051812e008407c83531c2a058c02881dd027e32c42508499036a046c30f40f782f616cc363813b01ee090424185610f561dac07a4133826643ba0b1c0630e6904ce0068132827f0d4c0318e15012e014445383b3027d04ce09990ed01de057e4e7932703ba0ebc0b14133a1da03bc1a681ff026643cc0af9351031203f483b4189882e45d20afc37721fd04ce07981ff00461a5c65884a108360bbc05184992596103433b867d08520a8c27886d309a61424322887a8263157c511804482332064402818b0045042e33985ee81fb10441098811102a4734414837318a62d6a07cc1d9049d03be00c828481831a74060409381f20764231801c80ab4b2c1b484590811010e1d781dd264e273c1a3801a8047008c02180551f96006445280991f99015602a8043004600644528093221a026611583188127008c02a8019026e010c452801109c2003412380110e12441433589e30c461ac43438255095a49b488740558086008c14288a5019d010e01180931f963f3c00c81371fae3f6427e880300863f4c04c868f1f99010e04980231f96006409b872d004a11940218fdf0266113a021c0931f963f6c0118019026e3f5c7ec872d008601547d582b9242228c439e8fdd07ea3e4a021c1371fae010c1818f0e8127008c07e8019026e024c2f4810b09c209f4301800d048e1c2488280ef23ee212c28982ab10921c2a085c02301fa006409b80930bd20094232844f001a042638480f18fce219a049c02301fa006409b810b0212042c01180fd003204dc0df802505820fe49198661063a120c2c08389031e0ac4078842f226e44740af809281e348cc2418137048e03c42d488030131042e01180fd003204dc0df810b001a21543ec846506a24444886824713c647dc212825f04c21b9422b9035221e101c0b283948217008c07e8019026e050402183f9246619844e784830712042c8a3911d229a3d5c15f9140821706fc425884910aa1f6412380f1047a19b42c782c70e0611348a84109801a444488691090212441207ec02321de43e414280fd0bd2033a07ec023026e43dc27e8803001a43b404c90ff004604dc87b90fb21da010c1818f468127024c31f4099804a0fe4330831d0712063c08c4043808648ca02ac0a50a6a1622021c49d02820fe417f82b10a9e026402a402380463f44021825a80c70d4c1bc402380860bc408584e100463f347ed8fd3001e3f3c031808b03ba3f541c7920f00ad018e0c48fd725460c9c1a44023801a008c02182f28047003417880430216018c4e6808b01fa093414f825305ce0b748829035221a03bc10f85130046028409840638086018c00680430216212c42482f101fa1f9c2709109221a40d4882810923ee03bc123821f22220aac289866d0e024d442d786fc821703f402182f108ca0d4c008810b1f9a3f3c0b6808b049a070443b91d306423c3a0b6c1891fae47241f092391aee3c3c8e981338fce21da085c04302da042c00682f282170bc408580fd00860934099416d821603f4021806302d909f6006910c82db1f9c099c00d0022119488088670829042e178810b079a2732085c19301fa1f9c02182f106a611948e9800d10cd03f602180c4819f0034876404385e203cc02190f101fa3f440679123032644ac247810b13c647dc077862323fe19ac12a82610556144c25688590d6244b433686ab0e0216ac37e40cf819e0bc40798192819f0bc4008804321e244ac7e880fd019e3d34079912713c60fcc130912d07ca120c24e810b08c205ec19c40cf8c6e0fca021c2b5069a0bc406780f302da) (ReplayFast.packedGroup 6 0x2214888860b2215020e00982f1009e00547e590ef21e6012408990fd015a43b2040c7e7208901f617880130226005203ac02507f22704330404f80260bc4011801503b604dc031827680930054011801305e200e609b8446802b00547ea81330046004c178801521ea00e413a811b114a445a00ac01305e204dc00a8049009e0264356404f809217c401c801306a2069403a404990aa1f6442691bd0092366400a803906b50126520801580260bc409b8015009217a43844049826e06fa00ac049002600e4178804f002a2294887910b071a3d2200ac02300260bc400a804f8046004c178804900fa065c330804f0712367c01c801305e204dc8a4911f229e0afc7ac407d8072367c887404f8092367c024801305e200e403e83511fba443c88f9157227248cc8ff804f0906474c414896314d501f6009802305e209d403183be8093004c178813721da43dc3308049114a0e2487c8f47089a43ba03ac5bf0b6100562158097002a47c418a82b680930bc405d80128073008c00982f1026e0d440d28049090e1a9445c83190be2257c03a8f4921da4444885819923fe00e40674075863200942158097024a0d0c04080830306043c1b6404980260bc409b835100923f5c7ec8fd51f9e01d47e986591e1e474c05d81471f9901d600982f1026e008c7eb8fcf1f963f6413a8075019a3f34787838f0899012600982f1026e0124080911700fa004c1789131011e1a3c883408f8046004c17890f505820fe43308015009e3074231903d095a1cec13986ae80fb004c17890f508ca1f9c4ff831880eb01d4047404980260bc403e80490bd202c2024c07d016203bc05f802305e20054009866108c61cec1c482c1026e06fc3f391ff01e2448488a831900922daa078c84d239a0dd416d81d481df004c01182f100fa09d4058c00d0161038605183188163004c178813707a501f605f801300460bc407c802506a2474c04b80e10cca1b2409a80b100f90386011801305e202ec1a891d3026e06fc06687e723fe11149a8800d019f41e443380492221033600982f1026e008c0df80bb06a2474c07c846500c6058c0e080cd021221343f38853206e155481f40cd80260bc409b81bf0fce27e203ec67b04a201f41988737019a029c30f80fb03361bca066c6030a72080c37f40bf80260bc409b90f721de43e405f8f47057e0e241c7866121d902fe00982f1026e008c87b864701f20d448e980bb21da051c8798163038215542e7885d081a1d6c23a91f081770fe491986610882041c454408f8c0600941b38533053602c45828a65017e159c1bd86ff011e1bd2058c53305f9023e38c866f25221aa203ac53305fa1992038c28b061a2be2026c0f90261012615c845080330d140b383ef073e03fc02480cc8027004c7e8800f009a00640fa93270026008c00c804d01ae03cc0f78fcd1fb23f3c20892b31fa9015e1c792b3241e104c78e404d80263f440098fd70046013402b801310e21f646ca8447048236ec7ee404d801e013400980711fe640447ff838f241e4062038c013009a01c47e68fcf074a3f52038c0131fa6004c026801900ae0d4c7e6816d1f9d01360098fd7001e17dc00c8057002601c40268fcf004602ec7e9823900ea3f7401180e10382074a03ac23900463f7407b8fde809b004c7e78019004632c434b801302f60b3405880a300ae1bb42e1804d0352154c250886f00ea159c2bb857b01023c3a03ac1db0c0a03c2038c01900ae01c40098fcf00263f4c2fb80130c2e1f9c1a6842304cd01c602b801900461a5c23280130bee01c43f38a0480e3008c067805100e9006600c80579f96004e00780ef00ae004c079825a80af004c03883b701de008c085805680e304fc038808f0026448c896838702c21234881408f832601c46cf80ef002604fc02b830101f901c6009813f00e245bc047916b178a13e4246915a811f004c02b808f060203ba07ec00d22f9038601186c70b661cdc08b80fd0d4e0e240708230827f008c223805681fb1b1c2d98737022e2f3c35340b181fa178a02bc01304b6004c88980ef0326004c01191252252449c32386591e9a21341f98021012e046400a886302f207ec0f4401581f207c4511807c802703bc0098b39016208040778013016204fc00a81dd1b2a0904006805707d6443c130823b0fa647348de837314ba0e240a28f48827f111c01141178e6e239a058c013016203ba07ec4d3051d02ee0ed81f1077a068c0eb83d08163042c0114013802602ec100401381760054077801301e6045c07e839b016103f60d2802309424b2c65883ff0aa61a5c07c83ad08c6159c2bb857909a627dc2bd85bf09ba1c64714807d0dde0c6c427820e8177005401180ef002603f405d80d7026600340c9910922160fac8828647101e073c81a839d09fa07540fd8803102e09543e3821320f102ee07e802301de004c05d813f042a04cc00681a5041e4424111910b07d6191c4488bac8267003488340fd802a03bc00980f3019e064c13380ef0026005406780f303260d3408c91d303f604cc89f9131009e03f456741338042008c07c80f30266013c0c486f1109a185c1af8328826744cc89a8411138a12dc43440cf804603e40d28697196212841ff92cb075a118c04685670af20a0426989f70af6201426e87190eb6033a08dd1430472)))) (q (q (ReplayFast.packedGroup 6 0x9d40d9406587960ba202ac697094206cc24a805480a34b2c1d483ad19620f7434b80a30aa648cc27890a100a2004481890d30ace12b4269806521a101461c480510ace12b40f2857b109e056479e40518022056c0288f3c82f30ae40bc414ba5960eb41d4814b0acd04b68e6813280a70ffc298805281d3002c225407f81461a5c855805900fe42bc84d812d0fb201f40749066836b0294397802983563cf200ac0290029033e01480ce80f300a403c40578052015a0d8c0290cfd06be014869e835700a467441438052050a0d4c0290a8d01060148040833300a40e1419780522a620cac02904dd02560148094810f00a4043419380522d0a0c7c0290c2d01960148064831700a42ba40e78052039a0c4c0292565060e014854882fb00a4407417b80520f1a0bcc029141905de01489e282db00a446e4167805247f20b1c02924410586014835682bf00a4611415b80521ada0acc0291841055e01491fe828b00a48e440ff805247da047c0290c7901a604d860107ee01a416182ed035203fc047403989064b2c1c482410cc600e20a0c0290449045608a9350825b00a442a41278052108208bd1d3022b004c125834d00f503ae150829f0de50366014835881670c8c0e6920909de278442d82e50b760b440dc404d80522dba011c1411eae07140e68ab913c248242778769009a093c04585ab0b7607b401b89b30166035c154809903720c540118f4b1e8e3d547ad8f4f1eb210ec0b78f4d05ea3cb2011c1170046028c0a7869701d604b4289847301b21c047aa8115005247fc7ac8b21024e056c7bf4141839a48243b4808b06464c0a09fc177025904ee0e585ff07aa157c1824135805224248da41338052213206bc1c50e2e035c02681cd24120c8c19886e3006e090a098c02909f104be0148bc4825700a44254125914a0062090c0290b51047e24182470b0d045e20c8022813b00a47898f1900ae3c5a011c11700263cf45f780a30002004427781cd13c21a4405985ab0b7602741a3808b1962008c08f8f491eaa3d4c29f8f4c823f00940088f7b1ef23d7c7938f33048a3dd208bc697067a1a5c08f8117001a3cc208bc11f0d2e009408b800d1ee5045e0148013022e3cf208fc02900263cf40128f1f1e16045e15c91ff0faa085c11e411384c62bfa069c1cd016613ba015c5350056029434b82d7028208b203fc0a30a66107c1718742804b00447a581130bc23d5403f8631004901fe08981c51ace00a42d48803004a104403f92b3001a3c6203fcf711a0e01fa012cf4d0022009405d8d5a804b02ec0128117090a034c089828d004a045c2428743095a046c0058e98823700a45a641178176028c22d40258226045c00886030a6602ec012811b00022c14532840d087215f437f82ab0c660cf208dc113017a0044301853301761214399874309fe1c342748597098a102c31384ee822f180c2dd8e28804b00942068116804b02ec7b88533076a29940008025001610d208bc029022602ec7b8828d25663e1a089c0131e79043e0d081a303e60f52085c48300061fea084c013213d041e0a38101801a21da07fc3ab040903f638d825281f7109c5f78a130abe066c37181b881f3428c07bc147213903c618583fd04d103be15082a50341038614b87ec817717a40ca408f87ee12741b1407580123b2a030c47f0902149c2d24029802602ec01481be8067002c00680611d5a055c75a402980ea00a405d808f06a217c40e686ad0066001c2d8893f0ed213bc55c81a105f2197c07081b925ae089c16082110e120c5c18481470dfe14cc18740e184820d4400385f104aa0a5c11d87d709220c3c14d80a3019b0d1c3484033804a0b7c004872c8053023c03a85f106a2278449f8075011e02ec17c86ad0be21a8432f83510e5a003438485e9036200a429c825902ca04a420682d3074500a605d808f00ea033407083a3005217a4019811f0352073407d840e81c302f4053888a819b06bc14840bb811e01d409b81cd038a1da427781a1017601641fb832501520da44d980bf8cea024205dc13707d902ce34889b30ba61ea2056c32304a5023e03a80ad011d02c60048fd8815b064c2fd81cd0116079c7ec409985ee09c42af408f832601d40e6808b053100de2a5803681070d9c15990bc810303947e4407d884a091c7da407b949e427203ad0a9156e17ec2f990a1214e293c84e812102560fdc4e7812e809f2fbc2af819f034609441ea404980123b12023cec500123ed201cc5d10341008e1ec891f07ad005676792b31d91004e00a8047002a004c1788025026e0d4401185f10d5a00e4024830f06ba197a024c5f10ec60be201cc01500260d4401185f10ec60bc409b86ad004a0be40df865f090a14cc0518a650746103430d8518804701f46cf804906b601f400982f100720054011811300f5008e03e802300260bc40278015026e0d443b185b30d8e074c30181c10276066c03a85c322023d2488582550ac612fa03ec02300260bc401c8015026e3f2c87790f300fa43b424684f9088e43f201cc04f0106367c027802300260bc400a803901060384040408380260bc48778f4721f2184c20e804921fa02cc327903321fe028c242404f8106367c02780830092004c1788015022601ec1a88699227101ee00982f1004a4414880910f04c20d7425c807b0c06) (q (ReplayFast.packedGroup 6 0x41f484589e10b7641fc842843b14d500d60288067006a01e44f085ab029213bc0ef85e1038a01140418a6b031e44b2041c093010501160338051014600d403c89e10b5605241b581c5224644cc4fc89ff035610447a7804506dd024e0608093224a115489f40c1a24e11548a24093850e04c4894848304f1020e05080a320fa41fc3299084807b082408c4035814627842d584ef039a48240e280a1013203c40dc8627006a053401e8085012501e60e684ef0ed2103c96b80d1037101a655c915880cf0314083806715724402033c36b00a2028c0e280a10002019c43390791f9a441c4f084ef0b76026413d910b221e01e40b7910d01f64442033c0510142219c83c8fcd2212055c03386e501fe033c8864067838a441c0a2923902ae20a40008067221e12e40cb88950a26440c30184ef221619041ec40678b76139c88582132205014608380512069019603880c080a30194028800f206d009e198832f065a029c0a78027020a063409f803724110196032805120710196318904080c3019c01280a680bf0094855405180a2017c030806500d240cc04180c320c2417c83190590202414c07e816f1d7a002435d410183ee0182061c08300c2030c081810103ee4152081c1c500c207dc828410180c240dc0c3821b0ead030e030808301fa0194061833f066e07e43d140c380c2020c07e806901863b040978eba81fb0b044f040c3805e0184041806501831da427781cd087d017e03080650106180c0a4920909de14440008603063a017c0664083802640b203ac6d901fd01468198061014a014405d8465208e410c43b9027057203fa034c069002627848164069802616ec8164065816e02ec00080b700d21caa030c07500c2004c81740618bc22ae403a904f20920194030807508ae00040d7407580c2290a038d209039a03ac39a4061a06a28f4080404583f60462019c18f214100563cb8799104e20540ca40038026018402285ff0066005400183510ec601c4855807500ce431425c84650216057a03ac48b001a04c47e340718bfe000c0098061008a0d443b182590a720612030c1c5000500ce00181c5002601141b389750f4a020a00ac01300e1000e009800306d601c2001c003002a0d9c0098044802b000c00a80130181005600180670026011412c840d002a42f417a817d205d00560098003008a25d40338259081a002c00a402da16a051c858400380ce17fc0d2802d000a0294050893f00c200cc038800300ea030c07e86fb0206125c0af410387d209ac37d8263015e062a07ed04b2306460409c917e80eb051c2014033805a00142ff893f014206941678032805b040c167807506a2082c17d8259079225d429c81a5006603f4016403386ce0bec12c840d079225d403385ff00e200cc0ab8829021e412c24b882b209d043e09991cd0332048c8c140338066100a081c06700c2043c0818003800604a2087c06109de07cc904825313c22d7c19140fd84060af413681cb037206f45af821080eb07b40e4819c80c307d404589cd01fa1d4c3d181c900c2094c19685a30275018604581c903ea1d4c0874045a1420554022807100c201d46de4061828e003459c811700ae3efa022c06702e2019c0aa8071008a2be403091bb021642f408a815b205901160aa82bb057a07d43d1804482ab019c0ac815480c312a428e80a500c105c629b810b0a26058c85e4159801205620aac0670c123b22038c0711572055411b807115720554033818082ab01c44ba800e80e3055406040038bfe071438b8003020607b40fa8067044205cc5f7855f040601c437b87370f021674252415589de07d403383a0825310dc001410f8b46055207ec2830bfe273431787a301f901d68dd8e3909fe14dc0338075095503060338d2a80eb17fc7148af901820a2a033c0670022043c03a8108821f019c71c8537004a0d342ff820b1c2a03cc386871b17c204a428282bd03da0c8c0b4407580ce004c15981b52141019e033810f00ea004c0b883dd056603cc850801302f200241f18fc282f30f8c7684075802601d20b8c36502e217fc944830b0baa05ca087c2b3001d03c6185817080cf17fc033810f057a03c4197832d04a64822087c5c90bfe019c079834d0416013c08782411c6a1db419b87a3029e05e415581570faa08f417041798bfe05c409486270ab501d67dc8b271f7203cc03a415b8976057a0acc00b1f6d04e62618182813706ac85040658b56278202ac0112166048425b90b6804b128401286d7196201940098055213501966588051004a128434b80a507ba1b5c00980552142419c292813880a332c401286d7013601442508ccf0a0210cc2698499191627da028c0250dae1284284836900ca014209cc3bb02f22052028c0250dae12841b4801300aa428402882410cfa0f3c0d1405189420da41ee80130f760294012801100a2056409c90b682b3004c1c190668297459c392916880a342cc1c1906c804b014401284a1196201560e28bef13c213bc2dd83cf108e19da028c013004a128485c80510101009600981590d2e32c40518055019a009485040cd89de07345f780cc804b004c02a8025094200440ad8fb92166014403a405589424b2c1d483ad0ace1a5c05185530022052c27480550af615dc427415b89424b2c1c48cb107ba056a0acc4a10e66) (ReplayFast.packedGroup 6 0x1e40e2831300a6417203cc0131ede01d681a80252086004c81681c5207a278490485bb048200c4822848301cd01c633b849906d1015e1aa805705960272000c00125dd01a600080e880cf0004070406580024c1a030c00116bd017600080de80a7000431640518002050a027c001010d012e000872e8093000416c404580021212018c001006101060008782807b0004063403b8002474a01ac001111500b60008480800f0004003400f805a4284007805c805b3f24072802780020c6200fc001022d006600990a0801f003c02590d2801f00040d58f3d022e0202002c00115f9000e1e280018026000400f800301ed000600088b9000a000c00990ac800b004c001801f08ca03e40098003000a00b400f801902da42ac0008125001d00160008ab9000a00040098049003e051c85f88b921c1001600280010026012400f8147000642fc871800f0002007c2328019017a00ec0534005800600040078013009200b400f801904c612f41ef9073028e42fc0008465013d000e55c8001805a00640018001003e012400990c9000a0ee40578ffc800b00040018049002617848644003805a007c00c800302da000488e8027000a006400180530026000405e806121962fbc01a848306d201940664035802600048658019005a007c10b87fc804f00b400f8019000605b413184bd00a600040b0815f02ce1ac42418241007a19ec8cf40058006014c0228001005a00648d18005233a00f412081a8800b00040228019017a014c00f84650026434c016800302da46945f780b701e6013c01380d28007000c00080450026434c2f091a68007004c0008003219a17848d0400380a6004c00080350082014400185e12195000e0098001000a082c001906c8083000400f8465233602dc001918d031e425201ac0350002447a01ac02d00a600f4120816704aa191c020801f0256210c02984650b7616dc50c803480a7004c000801f028e42ec02985e122f5014e000801f005a119400c84bd02da06a40b0812711e20432022c041003e00040168019223608fc2f0911e80830004084403d834606840ef821880030004020803c8003011400f802d028e006400089e1241207342d585bb0482019c0cc91850bd645f2028c01f08ca1bac00c403d803e00f407b801e8093012400c80bd0c320b1422440498026007c0e280f6808300b400c825f008206b409081c10032007c25d802d04be200c3c483750f8a032a020d1bd026500b600f8019005a010487a81c7028243ba020c289003d00b6020801f08ca051c009802d00d2006400f84bb06d6051c0208e051c0e1194009802d000204cc090817d02be473495792230c4211c41c48391072615142ae868b13c2164c07685ab0b761d9406580c90332228c119916104ca05aa022c0190282007a020c01f007a004c84d8ab921dd00f60a08018803f004c01e804100a2007c0298045038a278490481cd0b7609040339142808b01241c4838f0bc248240e6804504824b2c033910e8093178400c809500e219740bb82550012006405e9209039a1da471a81b904a6012477440718032482412087dd22a6009413f40678032130c3ee87c50225014e00f806700a5019600c80bd00c9019e01e804100a200640388fdd098604e408d806680e3178400f40679f9a00947ed4053838a3f5200fcfb500a200f40208067003e0034850805300e2431c0718411218101c601290ab003e01d4029401f8012003484e90a10052006405e801f00e2048425b8ed080e3009485580a5003202f404b90a509821dec09c86930112023485683610655017e02f909c80cf014c006909d004a02ec03a90aa80a702948334051807a010484d801913c216ec7e590f921fa003400484c321da3b5c160859121e1012619780710421010600890ef00223f3c00680110032427c8808025223a27842dd895102ed00f601e8013214500f601e81cd1572459400c819f0342090402081a9062100d600c80bd0069011600c80bd24121714345403d834a43cc85185e1007901060cd81bd036e06ea01ed0a3003248241209139006f130c3ee8113071203b4345403581ea0b243554019802600d44fd8037007a0cd401b800f00a200dc01e80a30032054201ec013006a03da01bc03d002600d402090a10a4200dc0a3804516424302022c03d002600d40198041806a004c01e8fb500a2028c0a3909d016e429c0a3909d000201241cb9233215242bc2418aa709f900f6009803514a900de084803580ce00d401b8ab9052a03cc88c403780ce07dc01b803500a2028c88a4037957200dc01a911a806f181c0288079006e00d40338ab92412073407e8f4b01d600f41de4037806a019c02881c5034a016c0208ab913c248240e684ef0ed203f42d585bb03be07ac02283bd04a600dc13881b9062e014c1b483dd14ee445a029c2410142028c000848325c2092402985610cea1564042851701aa150c61b8c3317ca489c58c814b05261a140d34045865e09b410881d08083181c03c8050806b01440518067006a03f405b8078806b00d4033805101460114020912f227614847ef8655229603cc05c4041808a0144051804113c216ec891820d21e10106022852500ce014405189e1241216ec120808321f227e415c8040810702ac40a87d5084a43cc22a90fc808b00d402880a30142))) (q (ReplayFast.packedGroup 6 0x1c0008073000e000400990a3220a27842dd9139226a071489881f7001a03cc002913300363d3a000c001002642744f085bb221e442c004800d026618948e6910301b600d47a440098002004c06e40018022007400680130002002479e809b003a003400480131e7a011c00980f30cc2005c85340098bc2170400e800d0012005401084ef004e008c0e692090ed20c8c01e89b304a6003c03884830262058c18391568047211c0ae8bef0d9d0086097912c802b007400680090bc204bc7ee912d0bd20782004c01d001a0d340d5818f028a00240118f2d24723d4c9a88e91046a3d52004c1ab02823c8a000c01300420004004806120cd00260098035006500061a6801100420074006803b000200d42dd8025023a0074006834d000200d42dd8025007600540048ec2802b0074006834d000200d42dd802500760054366914e802b001c290801d001a170425c8455002a19540bd91451dca0f7407890f902224542012cfab1fb23f4422a8fdc804327840098035009642840c79066803b004c1a68ab9003a0194023401d9572004c83380470026229401940118022441c00990a5003a3d4401085bd0b76003489f9143025a036a010c01313c2429200ec34d000200d4840818f224900460e2802b038a00440098f3d000a10f200bc3a72151004602d8042801b003488989f522020a54003834d222a063c032907a801b0ed4009800d2226427c0088007039a00d40138323007a27843b484ef241216ec120911521de440483d806b02ae059c81b805d04aa44840dc825301ae4b5a008d09f006a073401381a1033e1da412089b3001e4b5c0dc825502ce43ba007c3f7015202fc1b4400d801a004c0e290bb038a349a006c00d0085001e0088007087a003a008c0070602003e007801300f5003e0e28006801b00d4889400780420044003800d004a1f4488c911b222e447409588430026427c2f0911f0d6604d42e581c10712192c0cf400d800e00441a9800d00760e82006c0070022446c00380111e96440401091190bbe444c01383a0800f004c010800d001e001c2f090a6801f17848544007800e0034018849d004a05145aa8013002e191c00781ab083a1134036808f071212b43918365005a0a742dd90a107e2153a007c00d0026178479e800f2135003601080070242205c00b8353003a00348a78f59229200ec01a8ee9046a44b2006c017000e008400e800d228a3d4c01a8631224d003600b8007003a00341a980291eaa00ec0588ee4805305145aa812b1086048440180250c8e00a401b85cb005e1acc208912b006a3d5a01bc38906ca0f745fa8a76805f0bac1b840298c8e04ac42488430242205c009805f1e7a1acc09a85cb03820e2416a83650ca2012200ec0130042007485390a9003642b200ec1ab025621240128021003a454c8a4912d0176455c0e682d4803b04844018025004200a48a2841d06e60e240e6801d24121da40484029835604ac4248843004a006c8a691290d6602ec8a887030cd200e4333401b828a2d540958843083a11340368647011e0e2434183650b9a0f740e08d6f14ed001e0098017001a00841a991092216427432380291e9210742f0910f028a113403681cd000e2d541c48891003a067c047801b05521a0c01f822f027a3272014d10b02420d4c01d8ed90042442440b8235006a440a00bc00d220e44fc00b8021227a001401a8ee10716449200bc00d220e44fc7a88021227a11340d58389224a19847ea80091dc100360068029002e00bc0139124805f0d4c01d880d1ea100a6156800d801a0e3c00b800b1dca11340278e9107c200d476e400d803e009c0068028802f008489e800b00420d4c00b8ef122e600ec7b1841d0311005e00b8355004200343b08063004e00a602b8188804300440148021021100a6014802180422d9c1f640298052008401b80130032010484e801700c600ba020c0131e7a03640154037802604dc034818080530084876802921e204dc3f74029804243b4009909b0052104487c40298312071487a4021805200840798044804300a4012802080530044084801300b2428402a800f005100860e6808b06a6001c9048769015a0734010402b80264272010c19f0eba068404c81b900a201dc033400f806e0d4c00b803b0026048440b800f21523b1484e90a700fe08d4850400f806e00ac01080110b7e004c00b83530c92003c854909d00fe42840b2817f20cd00de1a9803b005f004c11b40218026005c0ba802102a6144c590803521410086009801702ea0d4c0038021168100ae009802b038a293a015c1c506a6004c015803b087a4272015c0130086427200bc02b002e00ac2f0802b005e014c0209209048200da020c02b06960114887402f802200bc0208eda808b00941a989e10b76011401840418056005e0e68353000e13bc01f801701de0102028c207041205a2022c1cd000e48240c885c500de06e2017c02f054d00ae00990a900a201140128059215602ec01590a7170a003c83387d500f901163b78a4f00a204dc022800f213a3ed485380252156047c919405180a200440844051802601d400f8f3d00a2428203ac013008d014e0299039002640b401a80270ece009c02c80b280934284024800e80a701e403a89e10b76002c189801100a60e3c08d920f0362175c00f80b480a7) (q (ReplayFast.packedGroup 2 0x7c00980050002000c006804d0326002479e80d900d20062004c01f000600340028001038a0734013808b00120cec8969143074a4522004c003001a000481c903f101a3c8a003c013000a0004001800d009a002c7628ee9039a0cec0c98eb680072ae4009800700063b12003c00b0001001600389cb0003) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37719 : (runProg 6 (evenMask 217) (s37719,get4 s37719 0) p37719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h68 h74 h82 h85 h89 h110 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s37719 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7264 u74 74),(R u65 Z28 65)⟩,⟨Z1167,Z5067,Z1167,Z1167⟩,⟨Z1966,Z5697,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R (R Z6490 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3855,(R (R Z7428 u21 21) u85 85),(R Z348 u67 67)⟩,⟨(R Z1412 u89 89),Z5196,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2135 u121 121),Z5813,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z2999,(R Z6696 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z621,Z4652,(R (R Z7643 u21 21) u85 85),Z621⟩,⟨(R u32 Z1580 32),Z5333,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z6084,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,(R Z7005 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z772,Z4916,Z7751,Z772⟩,⟨(R Z1813 u67 67),Z5525,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2437 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3418,(R Z7154 u119 119),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3680,(R Z7290 u74 74),(R u65 Z221 65)⟩,⟨(R u32 Z1218 32),Z5108,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1999,Z5728,Z1999,Z1999⟩,⟨Z2774,(R Z6554 u119 119),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z443 65),Z3873,(R (R Z7570 u21 21) u85 85),(R u65 Z443 65)⟩,⟨(R u96 Z1451 96),Z5230,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,Z5834,Z2170,Z2170⟩,⟨Z3044,(R Z6904 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z658,Z4751,(R (R Z7659 u21 21) u85 85),Z658⟩,⟨(R u32 Z1632 32),Z5376,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2313,Z6160,Z2313,Z2313⟩,⟨(R Z3210 u110 110),Z7055,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4946,(R Z7792 u119 119),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u68 Z1851 68),Z5551,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2483 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3452,(R (R Z7184 u74 74) u119 119),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z277,Z3760,(R (R (R Z7339 u21 21) u85 85) u119 119),Z277⟩,⟨Z1307,Z5141,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z5751,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2810 u51 51),Z6594,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z519,Z4004,(R Z7593 u119 119),Z519⟩,⟨(R (R Z1514 u85 85) u89 89),Z5264,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2208,Z5863,Z2208,Z2208⟩,⟨Z3075,Z6930,Z3075,Z3075⟩⟩,⟨⟨Z689,Z4814,(R (R Z7675 u21 21) u85 85),Z689⟩,⟨(R u96 Z1653 96),Z5409,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2345 u110 110),(R Z6206 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3262 u119 119),Z7100,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z989,Z5001,Z989,Z989⟩,⟨(R (R Z1896 u5 5) u33 33),Z5576,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2628,Z6448,Z2628,Z2628⟩,⟨Z3512,(R Z7222 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z310,Z3813,Z7390,Z310⟩,⟨Z1375,Z5170,Z1375,Z1375⟩,⟨(R u112 Z2074 112),Z5781,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,(R Z6640 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z557,Z4308,Z7621,Z557⟩,⟨(R u96 Z1548 96),Z5293,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2235,Z5943,Z2235,Z2235⟩,⟨Z3121,(R (R Z6976 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z742,Z4888,(R Z7695 u89 89),Z742⟩,⟨Z1749,Z5476,Z1749,Z1749⟩,⟨(R u48 Z2405 48),(R (R Z6248 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,(R Z7120 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1111,Z5050,Z1111,Z1111⟩,⟨Z1930,Z5649,Z1930,Z1930⟩,⟨Z2672,(R (R Z6468 u21 21) u85 85),Z2672,Z2672⟩,⟨Z3575,(R (R Z7238 u74 74) u89 89),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3654,(R Z7270 u74 74),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1191,Z5071,Z1191,Z1191⟩,⟨(R Z1974 u110 110),Z5705,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2736,(R Z6512 u89 89),Z2736,Z2736⟩⟩,⟨⟨Z353,Z3859,(R (R Z7432 u21 21) u85 85),Z353⟩,⟨(R u32 Z1420 32),Z5203,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2143,Z5819,Z2143,Z2143⟩,⟨Z3018,Z6708,Z3018,Z3018⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4716,(R (R Z7647 u21 21) u85 85),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5338,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2280 112),Z6096,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3175,(R Z7037 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z777,Z4921,Z7771,Z777⟩,⟨Z1818,Z5534,Z1818,Z1818⟩,⟨(R u48 Z2462 48),Z6314,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3428,(R Z7168 u119 119),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3703,Z7297,(R u65 Z233 65)⟩,⟨(R u96 Z1235 96),Z5116,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2014,Z5734,Z2014,Z2014⟩,⟨(R Z2781 u114 114),Z6564,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u2 Z470 2),Z3877,(R (R (R Z7574 u21 21) u85 85) u119 119),(R u2 Z470 2)⟩,⟨(R u96 Z1458 96),Z5240,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2187 u74 74) u110 110),Z5842,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R Z3048 u121 121),(R Z6909 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z665,Z4758,(R (R (R Z7663 u21 21) u85 85) u119 119),Z665⟩,⟨(R u32 Z1640 32),Z5390,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2332,(R Z6182 u74 74),Z2332,Z2332⟩,⟨Z3224,(R Z7064 u119 119),Z3224,Z3224⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4965,(R Z7808 u119 119),(R (R Z958 u17 17) u51 51)⟩,⟨(R u68 Z1857 68),Z5560,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6414,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3460,(R Z7189 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z287,Z3764,Z7353,Z287⟩,⟨(R Z1329 u18 18),Z5145,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u48 Z2045 48),Z5759,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2853,Z6602,Z2853,Z2853⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4084,Z7599,(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5269,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2218,Z5867,Z2218,Z2218⟩,⟨Z3081,Z6961,Z3081,Z3081⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4825,(R (R Z7680 u21 21) u85 85),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1657 96),Z5416,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2351 48),(R Z6214 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7108 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u82 Z1016 82),Z5015,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1901,Z5582,Z1901,Z1901⟩,⟨Z2648,(R (R Z6453 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3531,(R Z7226 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z325 u3 3),Z3824,(R Z7412 u89 89),(R Z325 u3 3)⟩,⟨Z1382,Z5177,Z1382,Z1382⟩,⟨(R (R Z2104 u33 33) u57 57),Z5786,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6660 u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4516,Z7626,(R Z563 u67 67)⟩,⟨(R u96 Z1558 96),Z5302,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2240,Z6032,Z2240,Z2240⟩,⟨(R Z3131 u57 57),(R (R Z6980 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z747,Z4902,(R Z7703 u89 89),Z747⟩,⟨(R (R Z1763 u66 66) u114 114),Z5493,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2409 48),Z6270,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,(R Z7127 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R Z1121 u18 18),Z5055,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1937,Z5663,Z1937,Z1937⟩,⟨(R Z2676 u114 114),(R (R Z6473 u21 21) u85 85),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3614,(R (R (R Z7244 u74 74) u89 89) u119 119),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3663,(R Z7278 u74 74),(R u68 Z185 68)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5087,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1989,Z5715,Z1989,Z1989⟩,⟨Z2754,(R Z6532 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z377,Z3863,Z7453,Z377⟩,⟨(R u32 Z1430 32),Z5217,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2153,Z5826,Z2153,Z2153⟩,⟨Z3030,(R (R Z6889 u21 21) u85 85),Z3030,Z3030⟩⟩,⟨⟨Z647,Z4733,(R (R Z7651 u21 21) u85 85),Z647⟩,⟨(R u96 Z1604 96),Z5359,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2287 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,(R (R Z7042 u74 74) u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4930,Z7779,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1824,Z5539,Z1824,Z1824⟩,⟨(R u48 Z2468 48),Z6328,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3436,(R Z7175 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3710,Z7323,(R u2 Z259 2)⟩,⟨(R u96 Z1242 96),Z5126,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2024 u119 119),Z5743,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2786 u114 114),Z6574,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u2 Z474 2),Z3881,(R Z7578 u89 89),(R u2 Z474 2)⟩,⟨Z1476,Z5253,Z1476,Z1476⟩,⟨Z2193,Z5851,Z2193,Z2193⟩,⟨Z3052,(R (R Z6913 u74 74) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z669,Z4767,(R (R Z7667 u21 21) u85 85),Z669⟩,⟨(R u96 Z1645 96),Z5396,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2336,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2336,Z2336⟩,⟨Z3235,Z7072,Z3235,Z3235⟩⟩,⟨⟨Z967,Z4975,(R Z7845 u119 119),Z967⟩,⟨(R u68 Z1863 68),Z5564,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z6426,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,⟨Z3467,(R Z7197 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3771,Z7364,(R Z294 u66 66)⟩,⟨(R u82 Z1351 82),Z5156,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2058 112),Z5771,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2866,(R Z6614 u119 119),Z2866,Z2866⟩⟩,⟨⟨Z541,Z4168,Z7603,Z541⟩,⟨(R u32 Z1523 32),Z5281,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2226,Z5871,Z2226,Z2226⟩,⟨Z3101,(R Z6967 u119 119),Z3101,Z3101⟩⟩,⟨⟨Z724,Z4854,(R (R (R Z7684 u21 21) u85 85) u119 119),Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5430,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2361 48),(R Z6224 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7112 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u68 Z1023 68),Z5030,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1912,Z5586,Z1912,Z1912⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6457 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3553,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z330,Z3830,Z7416,Z330⟩,⟨Z1403,Z5183,Z1403,Z1403⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5794,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z6672,Z2985,Z2985⟩⟩,⟨⟨(R Z587 u4 4),Z4536,(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z587 u4 4)⟩,⟨Z1572,Z5306,Z1572,Z1572⟩,⟨(R u48 Z2249 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3145,(R Z6987 u89 89),Z3145,Z3145⟩⟩,⟨⟨Z763,Z4907,(R Z7713 u89 89),Z763⟩,⟨(R (R Z1787 u3 3) u33 33),Z5502,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2429 112),(R Z6278 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,Z7135,Z3393,Z3393⟩⟩,⟨⟨(R u82 Z1138 82),Z5059,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1951,Z5679,Z1951,Z1951⟩,⟨Z2681,(R (R (R Z6478 u21 21) u85 85) u119 119),Z2681,Z2681⟩,⟨Z3618,(R Z7251 u74 74),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3670,(R (R Z7283 u74 74) u119 119),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u32 Z1209 32),Z5100,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1993,Z5722,Z1993,Z1993⟩,⟨Z2763,Z6542,Z2763,Z2763⟩⟩,⟨⟨Z383,Z3869,(R Z7470 u119 119),Z383⟩,⟨(R u96 Z1444 96),Z5225,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2159,Z5830,Z2159,Z2159⟩,⟨Z3034,Z6895,Z3034,Z3034⟩⟩,⟨⟨Z652,Z4743,(R (R Z7655 u21 21) u85 85),Z652⟩,⟨(R u96 Z1608 96),Z5368,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2308,Z6142,Z2308,Z2308⟩,⟨Z3191,(R Z7047 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4935,(R Z7787 u119 119),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1845,Z5545,Z1845,Z1845⟩,⟨(R u112 Z2475 112),(R Z6336 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3446,(R Z7180 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u2 Z264 2),Z3733,(R (R Z7335 u21 21) u85 85),(R u2 Z264 2)⟩,⟨Z1255,Z5136,Z1255,Z1255⟩,⟨(R Z2028 u119 119),Z5747,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2797,Z6584,Z2797,Z2797⟩⟩,⟨⟨(R u2 Z479 2),Z3886,(R Z7587 u89 89),(R u2 Z479 2)⟩,⟨Z1485,Z5260,Z1485,Z1485⟩,⟨Z2203,Z5859,Z2203,Z2203⟩,⟨Z3067,Z6922,Z3067,Z3067⟩⟩,⟨⟨Z677,Z4779,(R (R Z7671 u21 21) u85 85),Z677⟩,⟨(R u96 Z1649 96),Z5405,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2341,(R Z6196 u74 74),Z2341,Z2341⟩,⟨Z3253,(R Z7078 u119 119),Z3253,Z3253⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4995,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1879,Z5571,Z1879,Z1879⟩,⟨(R u113 Z2615 113),(R Z6436 u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3505,(R Z7218 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3794,Z7378,(R Z299 u66 66)⟩,⟨Z1363,Z5163,Z1363,Z1363⟩,⟨(R u112 Z2067 112),Z5777,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2891 u119 119),Z6624,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z548,Z4224,Z7611,Z548⟩,⟨(R u32 Z1534 32),Z5287,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2230,(R (R Z5906 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3107,(R (R Z6972 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨Z738,Z4875,(R Z7688 u89 89),Z738⟩,⟨(R u2 Z1725 2),Z5459,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨Z2401,Z6236,Z2401,Z2401⟩,⟨Z3324,(R (R Z7116 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨(R u82 (R u68 Z1029 68) 82),Z5036,(R u82 (R u68 Z1029 68) 82),(R u82 (R u68 Z1029 68) 82)⟩,⟨Z1922,Z5624,Z1922,Z1922⟩,⟨Z2662,(R (R Z6462 u21 21) u85 85),Z2662,Z2662⟩,⟨Z3561,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z341,Z3847,(R (R Z7424 u21 21) u85 85),Z341⟩,⟨(R Z1408 u89 89),Z5188,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2122,Z5807,Z2122,Z2122⟩,⟨(R (R Z2994 u114 114) u121 121),Z6686,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u68 Z599 68),Z4600,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R u68 Z599 68)⟩,⟨(R u32 Z1576 32),Z5310,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2259 48),Z6064,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3154 u121 121),Z6996,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z767,Z4911,Z7738,Z767⟩,⟨Z1796,Z5507,Z1796,Z1796⟩,⟨(R u112 Z2433 112),Z6290,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3399,Z7143,Z3399,Z3399⟩⟩,⟨⟨(R Z1145 u85 85),Z5063,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1957,Z5685,Z1957,Z1957⟩,⟨(R u49 Z2692 49),(R (R Z6484 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3639,(R Z7255 u74 74),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7267 u74 74),(R u65 Z30 65)⟩,⟨Z1168,Z5068,Z1168,Z1168⟩,⟨Z1969,Z5701,Z1969,Z1969⟩,⟨(R u113 Z2724 113),(R (R Z6492 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3856,(R (R Z7429 u21 21) u85 85),(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),Z5197,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2136,Z5815,Z2136,Z2136⟩,⟨Z3005,(R Z6698 u119 119),Z3005,Z3005⟩⟩,⟨⟨Z622,Z4668,(R (R Z7644 u21 21) u85 85),Z622⟩,⟨(R u32 Z1581 32),Z5334,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2274 112),(R Z6088 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3163,Z7008,Z3163,Z3163⟩⟩,⟨⟨Z773,Z4917,Z7752,Z773⟩,⟨(R Z1814 u67 67),Z5526,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2456 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3422,Z7156,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3697,(R Z7291 u74 74),(R u65 Z225 65)⟩,⟨(R u32 Z1219 32),Z5110,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,Z5730,Z2004,Z2004⟩,⟨Z2775,(R Z6556 u119 119),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R (R Z7571 u21 21) u85 85),(R u65 Z447 65)⟩,⟨(R u96 Z1452 96),Z5231,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2176,Z5836,Z2176,Z2176⟩,⟨Z3045,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3045,Z3045⟩⟩,⟨⟨Z659,Z4754,(R (R Z7660 u21 21) u85 85),Z659⟩,⟨(R u32 Z1633 32),Z5377,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2314,Z6168,Z2314,Z2314⟩,⟨Z3211,(R (R Z7056 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4950,(R Z7793 u119 119),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u68 Z1853 68),Z5555,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2484 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3454,(R Z7185 u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z281,Z3761,(R (R Z7340 u21 21) u85 85),Z281⟩,⟨Z1311,Z5142,Z1311,Z1311⟩,⟨(R u48 Z2039 48),Z5752,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2813 u51 51),Z6596,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z522,Z4024,Z7594,Z522⟩,⟨(R Z1515 u89 89),Z5265,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2209,Z5864,Z2209,Z2209⟩,⟨Z3077,(R (R Z6934 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z694,Z4819,(R (R Z7676 u21 21) u85 85),Z694⟩,⟨(R u96 Z1654 96),Z5410,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2346 u110 110),(R Z6208 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3264,(R Z7103 u119 119),Z3264,Z3264⟩⟩,⟨⟨Z996,Z5005,Z996,Z996⟩,⟨(R (R Z1897 u5 5) u33 33),Z5579,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2645,(R (R (R Z6449 u21 21) u85 85) u89 89),Z2645,Z2645⟩,⟨Z3514,(R (R Z7223 u74 74) u119 119),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z320,Z3820,Z7391,Z320⟩,⟨Z1376,Z5171,Z1376,Z1376⟩,⟨(R u112 Z2076 112),Z5782,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,Z6648,Z2962,Z2962⟩⟩,⟨⟨(R Z559 u67 67),Z4416,Z7622,(R Z559 u67 67)⟩,⟨(R u96 Z1549 96),Z5297,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2236,Z5946,Z2236,Z2236⟩,⟨(R Z3126 u57 57),(R (R Z6977 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z743,Z4898,(R Z7697 u89 89),Z743⟩,⟨(R Z1759 u114 114),Z5480,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2406 48),(R Z6252 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,(R Z7123 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z1115,Z5051,Z1115,Z1115⟩,⟨Z1931,Z5652,Z1931,Z1931⟩,⟨Z2673,(R (R Z6469 u21 21) u85 85),Z2673,Z2673⟩,⟨Z3578,(R (R Z7240 u74 74) u89 89),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3656,(R Z7271 u74 74),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1195 u85 85),Z5072,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1976 u110 110),Z5706,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2748,(R Z6516 u89 89),Z2748,Z2748⟩⟩,⟨⟨Z356,Z3860,(R (R Z7433 u21 21) u85 85),Z356⟩,⟨(R u32 Z1424 32),Z5206,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2144,Z5823,Z2144,Z2144⟩,⟨(R (R Z3021 u51 51) u57 57),Z6710,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4720,(R (R (R Z7648 u21 21) u85 85) u119 119),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z5353,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2281 112),Z6098,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3176,(R Z7038 u74 74),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4923,(R Z7772 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1819,Z5536,Z1819,Z1819⟩,⟨(R u48 Z2465 48),Z6320,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3432,(R Z7169 u119 119),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3704,Z7305,(R u65 Z238 65)⟩,⟨(R u96 Z1236 96),Z5120,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z5738,Z2016,Z2016⟩,⟨(R Z2782 u114 114),Z6568,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z471,Z3878,(R (R Z7575 u21 21) u85 85),Z471⟩,⟨Z1466,Z5242,Z1466,Z1466⟩,⟨(R (R Z2188 u74 74) u110 110),Z5846,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R Z3049 u121 121),(R Z6910 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z666,Z4760,(R (R Z7664 u21 21) u85 85),Z666⟩,⟨(R u32 Z1642 32),Z5391,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2333,(R Z6184 u74 74),Z2333,Z2333⟩,⟨Z3228,Z7066,Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4971,Z7811,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1858,Z5561,Z1858,Z1858⟩,⟨(R u113 Z2511 113),Z6416,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z288,Z3765,Z7355,Z288⟩,⟨Z1330,Z5146,Z1330,Z1330⟩,⟨(R u48 Z2047 48),Z5760,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2856,Z6604,Z2856,Z2856⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4116,Z7600,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5272,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2219,Z5868,Z2219,Z2219⟩,⟨Z3087,Z6962,Z3087,Z3087⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4831,(R (R Z7681 u21 21) u85 85),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1658 96),Z5417,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2352 48),(R Z6216 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7109 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u82 Z1017 82),Z5025,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1905,Z5583,Z1905,Z1905⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6454 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3533,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3827,Z7413,(R (R Z326 u3 3) u5 5)⟩,⟨Z1385,Z5178,Z1385,Z1385⟩,⟨(R (R Z2105 u9 9) u33 33),Z5787,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6664,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4520,(R Z7629 u119 119),(R Z564 u67 67)⟩,⟨(R u96 Z1559 96),Z5303,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2243 48),Z6044,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3133,(R (R Z6981 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z748,Z4903,(R Z7705 u89 89),Z748⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u48 Z2410 48),Z6272,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,Z7128,Z3385,Z3385⟩⟩,⟨⟨(R u82 Z1133 82),Z5056,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1943,Z5668,Z1943,Z1943⟩,⟨(R Z2677 u114 114),(R (R Z6474 u21 21) u85 85),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3615,(R (R Z7246 u74 74) u89 89),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3665,(R (R Z7279 u74 74) u119 119),(R u68 Z186 68)⟩,⟨(R Z1199 u119 119),Z5091,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1990,Z5716,Z1990,Z1990⟩,⟨(R Z2755 u50 50),Z6534,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z378 u4 4),Z3864,Z7454,(R Z378 u4 4)⟩,⟨(R u32 Z1431 32),Z5221,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2154,Z5827,Z2154,Z2154⟩,⟨Z3031,(R Z6890 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z648,Z4734,(R (R Z7652 u21 21) u85 85),Z648⟩,⟨(R u96 Z1605 96),Z5360,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,(R (R Z6124 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3182,(R Z7043 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4931,Z7780,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1826,Z5540,Z1826,Z1826⟩,⟨(R u48 Z2471 48),Z6330,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3437,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z261,Z3715,(R (R (R Z7332 u21 21) u85 85) u89 89),Z261⟩,⟨(R u96 Z1244 96),Z5127,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2025,Z5744,Z2025,Z2025⟩,⟨Z2789,Z6578,Z2789,Z2789⟩⟩,⟨⟨Z475,Z3882,(R Z7579 u89 89),Z475⟩,⟨Z1478,Z5257,Z1478,Z1478⟩,⟨Z2200,Z5852,Z2200,Z2200⟩,⟨Z3054,(R Z6914 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z670,Z4773,(R (R Z7668 u21 21) u85 85),Z670⟩,⟨(R u96 Z1646 96),Z5397,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2338,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2338,Z2338⟩,⟨Z3236,Z7073,Z3236,Z3236⟩⟩,⟨⟨Z969,Z4982,Z969,Z969⟩,⟨Z1865,Z5565,Z1865,Z1865⟩,⟨(R u113 Z2603 113),Z6428,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,(R Z7201 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3773,Z7365,(R Z295 u66 66)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5158,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2061 112),Z5774,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2878,(R Z6616 u119 119),Z2878,Z2878⟩⟩,⟨⟨Z542,Z4172,Z7604,Z542⟩,⟨(R u32 Z1531 32),Z5283,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2227,Z5872,Z2227,Z2227⟩,⟨Z3103,Z6968,Z3103,Z3103⟩⟩,⟨⟨Z735,Z4858,(R (R Z7685 u21 21) u85 85),Z735⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2362 48),(R Z6228 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7113 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u68 Z1025 68),Z5032,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1918,Z5597,Z1918,Z1918⟩,⟨Z2659,(R (R Z6458 u21 21) u85 85),Z2659,Z2659⟩,⟨Z3555,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z335,Z3831,Z7417,Z335⟩,⟨Z1405,Z5184,Z1405,Z1405⟩,⟨Z2110,Z5800,Z2110,Z2110⟩,⟨Z2988,(R Z6676 u119 119),Z2988,Z2988⟩⟩,⟨⟨Z588,Z4548,(R (R (R Z7636 u21 21) u85 85) u89 89),Z588⟩,⟨(R u32 Z1573 32),Z5307,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2253 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3151,(R (R Z6988 u89 89) u119 119),Z3151,Z3151⟩⟩,⟨⟨Z764,Z4908,(R (R Z7723 u89 89) u119 119),Z764⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5503,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),Z6282,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,Z7136,Z3394,Z3394⟩⟩,⟨⟨(R u82 Z1139 82),Z5060,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1953,Z5680,Z1953,Z1953⟩,⟨(R u49 Z2682 49),(R (R (R Z6480 u21 21) u85 85) u119 119),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,(R Z7252 u74 74),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3672,(R Z7286 u74 74),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1210 32),Z5101,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1995,Z5723,Z1995,Z1995⟩,⟨Z2764,Z6544,Z2764,Z2764⟩⟩,⟨⟨(R u68 Z385 68),Z3870,(R (R (R Z7567 u21 21) u85 85) u89 89),(R u68 Z385 68)⟩,⟨(R u96 Z1445 96),Z5227,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2162,Z5831,Z2162,Z2162⟩,⟨Z3035,Z6899,Z3035,Z3035⟩⟩,⟨⟨Z653,Z4744,(R (R (R Z7656 u21 21) u85 85) u119 119),Z653⟩,⟨Z1624,Z5371,Z1624,Z1624⟩,⟨Z2310,Z6148,Z2310,Z2310⟩,⟨Z3193,(R Z7048 u74 74),Z3193,Z3193⟩⟩,⟨⟨(R u82 Z920 82),Z4936,Z7789,(R u82 Z920 82)⟩,⟨Z1846,Z5547,Z1846,Z1846⟩,⟨(R u112 Z2476 112),Z6338,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3447,(R Z7181 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3756,(R (R Z7336 u21 21) u85 85),(R u2 Z265 2)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5137,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2029 u119 119),Z5748,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2807,(R Z6586 u119 119),Z2807,Z2807⟩⟩,⟨⟨(R Z482 u9 9),Z3976,Z7588,(R Z482 u9 9)⟩,⟨Z1502,Z5261,Z1502,Z1502⟩,⟨Z2204,Z5860,Z2204,Z2204⟩,⟨Z3068,Z6925,Z3068,Z3068⟩⟩,⟨⟨Z678,Z4783,(R (R Z7672 u21 21) u85 85),Z678⟩,⟨(R u96 Z1650 96),Z5406,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2342 u110 110),(R Z6198 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3256,Z7080,Z3256,Z3256⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4996,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R Z1892 u33 33),Z5573,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2616 113),Z6440,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,(R Z7219 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z300,Z3799,Z7380,Z300⟩,⟨Z1364,Z5164,Z1364,Z1364⟩,⟨(R u112 Z2070 112),Z5778,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2892,Z6628,Z2892,Z2892⟩⟩,⟨⟨Z550,Z4232,(R Z7614 u119 119),Z550⟩,⟨(R u32 Z1535 32),Z5288,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2231,Z5914,Z2231,Z2231⟩,⟨Z3108,(R (R Z6973 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z739,Z4876,(R Z7689 u89 89),Z739⟩,⟨(R u2 Z1727 2),Z5464,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2402 48),Z6244,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,(R (R Z7117 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u82 Z1030 82),Z5041,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1923,Z5628,Z1923,Z1923⟩,⟨Z2663,(R (R Z6464 u21 21) u85 85),Z2663,Z2663⟩,⟨Z3564,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z342,Z3848,(R (R Z7425 u21 21) u85 85),Z342⟩,⟨(R Z1409 u89 89),Z5189,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2130 u121 121),Z5809,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z2996 u114 114) u121 121),Z6688,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u68 Z600 68),Z4616,(R (R (R Z7640 u21 21) u85 85) u89 89),(R u68 Z600 68)⟩,⟨(R u32 Z1577 32),Z5312,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2260 48),Z6066,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3155,(R Z6997 u119 119),Z3155,Z3155⟩⟩,⟨⟨Z768,Z4913,Z7739,Z768⟩,⟨Z1797,Z5508,Z1797,Z1797⟩,⟨(R u112 Z2434 112),Z6292,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3412,Z7144,Z3412,Z3412⟩⟩,⟨⟨Z1148,Z5064,Z1148,Z1148⟩,⟨Z1960,Z5686,Z1960,Z1960⟩,⟨(R u49 Z2693 49),(R (R Z6485 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3642,(R Z7258 u74 74),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R (R Z7268 u74 74) u119 119),(R u65 Z32 65)⟩,⟨Z1173,Z5069,Z1173,Z1173⟩,⟨(R Z1971 u110 110),Z5702,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z6493 u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R Z351 u67 67),Z3857,(R (R (R Z7430 u21 21) u85 85) u119 119),(R Z351 u67 67)⟩,⟨(R u32 Z1418 32),Z5201,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2138,Z5816,Z2138,Z2138⟩,⟨Z3006,(R Z6700 u119 119),Z3006,Z3006⟩⟩,⟨⟨Z628,Z4688,(R (R Z7645 u21 21) u85 85),Z628⟩,⟨(R u32 Z1582 32),Z5336,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2275 112),Z6090,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3166,Z7014,Z3166,Z3166⟩⟩,⟨⟨Z774,Z4918,(R Z7764 u119 119),Z774⟩,⟨(R Z1815 u67 67),Z5529,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u48 Z2457 48),Z6310,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3424,Z7157,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3699,(R Z7292 u74 74),(R u65 Z227 65)⟩,⟨(R u32 Z1221 32),Z5113,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z5731,Z2007,Z2007⟩,⟨Z2776,Z6558,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R (R Z7572 u21 21) u85 85),(R u65 Z450 65)⟩,⟨(R u96 Z1456 96),Z5234,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2184 u74 74) u110 110),Z5837,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R Z3046 u121 121),(R (R Z6906 u74 74) u89 89),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z660,Z4755,(R (R Z7661 u21 21) u85 85),Z660⟩,⟨(R u32 Z1636 32),Z5381,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2315,(R Z6174 u74 74),Z2315,Z2315⟩,⟨Z3222,Z7058,Z3222,Z3222⟩⟩,⟨⟨Z936,Z4951,Z7795,Z936⟩,⟨(R u68 Z1854 68),Z5558,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2485 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3455,(R Z7186 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z282,Z3762,(R (R Z7341 u21 21) u85 85),Z282⟩,⟨Z1314,Z5143,Z1314,Z1314⟩,⟨(R u48 Z2041 48),Z5757,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2840,Z6598,Z2840,Z2840⟩⟩,⟨⟨Z531,Z4028,Z7595,Z531⟩,⟨(R Z1516 u85 85),Z5266,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2214,Z5865,Z2214,Z2214⟩,⟨Z3078,(R (R Z6959 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z695,Z4820,(R (R (R Z7678 u21 21) u85 85) u119 119),Z695⟩,⟨(R u96 Z1655 96),Z5411,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2349 48),(R Z6210 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7105,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1014 u4 4),Z5007,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1899,Z5580,Z1899,Z1899⟩,⟨Z2646,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2646,Z2646⟩,⟨Z3515,(R Z7224 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3821,Z7397,(R (R Z322 u3 3) u5 5)⟩,⟨Z1379,Z5173,Z1379,Z1379⟩,⟨Z2083,Z5783,Z2083,Z2083⟩,⟨Z2965,Z6652,Z2965,Z2965⟩⟩,⟨⟨(R Z560 u67 67),Z4508,(R Z7623 u119 119),(R Z560 u67 67)⟩,⟨(R u96 Z1556 96),Z5298,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2237,Z5950,Z2237,Z2237⟩,⟨(R Z3128 u57 57),(R (R (R Z6978 u21 21) u85 85) u119 119),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z745,Z4900,(R Z7698 u89 89),Z745⟩,⟨(R (R Z1761 u66 66) u114 114),Z5484,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2407 48),Z6262,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,(R (R Z7124 u89 89) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1116 u18 18) u21 21),Z5053,(R (R Z1116 u18 18) u21 21),(R (R Z1116 u18 18) u21 21)⟩,⟨Z1932,Z5658,Z1932,Z1932⟩,⟨Z2674,(R (R Z6470 u21 21) u85 85),Z2674,Z2674⟩,⟨Z3579,(R (R Z7241 u74 74) u89 89),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3658,(R Z7272 u74 74),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5077,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨Z2749,(R Z6524 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z357,Z3861,(R Z7434 u89 89),Z357⟩,⟨(R u32 Z1425 32),Z5211,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2145,Z5824,Z2145,Z2145⟩,⟨(R (R Z3023 u51 51) u57 57),Z6712,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4724,(R (R Z7649 u21 21) u85 85),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z5356,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2285 112),Z6112,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3179,(R Z7040 u74 74),Z3179,Z3179⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4926,Z7774,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1820,Z5537,Z1820,Z1820⟩,⟨(R u48 Z2466 48),Z6324,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,Z7172,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3706,(R (R Z7320 u21 21) u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1238 96),Z5122,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2018,Z5739,Z2018,Z2018⟩,⟨(R Z2783 u114 114),Z6570,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z472,Z3879,(R (R Z7576 u21 21) u85 85),Z472⟩,⟨Z1472,Z5247,Z1472,Z1472⟩,⟨Z2189,Z5849,Z2189,Z2189⟩,⟨Z3050,(R Z6911 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z667,Z4762,(R (R Z7665 u21 21) u85 85),Z667⟩,⟨(R u96 Z1643 96),Z5393,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2334,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2334,Z2334⟩,⟨Z3233,(R (R Z7070 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4972,(R Z7828 u119 119),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1859 68),Z5562,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2513 113),Z6418,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,(R (R Z7191 u74 74) u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z289,Z3767,Z7359,Z289⟩,⟨(R Z1333 u18 18),Z5147,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u48 Z2048 48),Z5764,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2864,Z6608,Z2864,Z2864⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4124,(R Z7601 u119 119),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5276,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2223,Z5869,Z2223,Z2223⟩,⟨Z3092,Z6964,Z3092,Z3092⟩⟩,⟨⟨(R Z721 u110 110),Z4842,(R (R (R Z7682 u21 21) u85 85) u119 119),(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5427,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2359 48),(R (R Z6218 u74 74) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7110 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u82 (R u68 Z1018 68) 82),Z5027,(R u82 (R u68 Z1018 68) 82),(R u82 (R u68 Z1018 68) 82)⟩,⟨Z1906,Z5584,Z1906,Z1906⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6455 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3536,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z328,Z3828,Z7414,Z328⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5788,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6668,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z4524,(R (R (R Z7633 u21 21) u85 85) u89 89),Z565⟩,⟨(R u96 Z1560 96),Z5304,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2247 48),Z6052,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3139,(R Z6982 u89 89),Z3139,Z3139⟩⟩,⟨⟨Z749,Z4904,(R (R Z7708 u89 89) u119 119),Z749⟩,⟨Z1770,Z5499,Z1770,Z1770⟩,⟨(R u48 Z2411 48),Z6274,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,Z7132,Z3388,Z3388⟩⟩,⟨⟨(R u82 Z1134 82),Z5057,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1948,Z5669,Z1948,Z1948⟩,⟨(R Z2678 u114 114),(R (R Z6476 u21 21) u85 85),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3616,(R (R Z7247 u74 74) u89 89),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3666,(R Z7281 u74 74),(R u68 Z187 68)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5093,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1991,Z5720,Z1991,Z1991⟩,⟨(R Z2757 u50 50),Z6536,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z379 u4 4),Z3866,Z7459,(R Z379 u4 4)⟩,⟨(R u32 Z1432 32),Z5223,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2155,Z5828,Z2155,Z2155⟩,⟨Z3032,Z6891,Z3032,Z3032⟩⟩,⟨⟨Z650,Z4737,(R (R Z7653 u21 21) u85 85),Z650⟩,⟨(R u96 Z1606 96),Z5361,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2305,Z6134,Z2305,Z2305⟩,⟨Z3184,(R Z7044 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4932,Z7781,(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1843 u4 4),Z5541,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2473 112),Z6332,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3439,(R Z7178 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z262,Z3716,(R (R Z7333 u21 21) u85 85),Z262⟩,⟨(R u96 Z1245 96),Z5132,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2026 u119 119),Z5745,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2795,Z6580,Z2795,Z2795⟩⟩,⟨⟨(R u2 Z476 2),Z3883,(R Z7581 u89 89),(R u2 Z476 2)⟩,⟨Z1479,Z5258,Z1479,Z1479⟩,⟨Z2201,Z5853,Z2201,Z2201⟩,⟨Z3061,(R Z6915 u74 74),Z3061,Z3061⟩⟩,⟨⟨Z671,Z4777,(R (R (R Z7669 u21 21) u85 85) u119 119),Z671⟩,⟨(R u96 Z1647 96),Z5402,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2339,(R (R Z6192 u74 74) u89 89),Z2339,Z2339⟩,⟨Z3249,Z7074,Z3249,Z3249⟩⟩,⟨⟨Z971,Z4984,Z971,Z971⟩,⟨Z1871,Z5566,Z1871,Z1871⟩,⟨(R u113 Z2604 113),Z6430,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3501,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3774,(R Z7366 u119 119),(R Z296 u66 66)⟩,⟨Z1360,Z5160,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z5775,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2888 u119 119),Z6620,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z544,Z4184,Z7605,Z544⟩,⟨(R u32 Z1532 32),Z5284,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2228,Z5879,Z2228,Z2228⟩,⟨Z3104,Z6970,Z3104,Z3104⟩⟩,⟨⟨Z736,Z4860,(R (R Z7686 u21 21) u85 85),Z736⟩,⟨Z1712,Z5453,Z1712,Z1712⟩,⟨(R u48 Z2363 48),(R Z6230 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3320,Z3320⟩⟩,⟨⟨(R u82 (R u68 Z1027 68) 82),Z5034,(R u82 (R u68 Z1027 68) 82),(R u82 (R u68 Z1027 68) 82)⟩,⟨Z1919,Z5603,Z1919,Z1919⟩,⟨Z2660,(R (R Z6460 u21 21) u85 85),Z2660,Z2660⟩,⟨Z3559,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z336,Z3832,Z7422,Z336⟩,⟨Z1406,Z5185,Z1406,Z1406⟩,⟨Z2113,Z5801,Z2113,Z2113⟩,⟨Z2991,Z6680,Z2991,Z2991⟩⟩,⟨⟨(R Z590 u4 4),Z4568,(R (R (R Z7637 u21 21) u85 85) u89 89),(R Z590 u4 4)⟩,⟨(R u32 Z1574 32),Z5308,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2254 48),(R Z6060 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3152 u121 121),Z6994,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z765,Z4909,(R (R Z7729 u89 89) u119 119),Z765⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5505,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z6284,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3395,Z7140,Z3395,Z3395⟩⟩,⟨⟨(R u82 Z1140 82),Z5061,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1954,Z5681,Z1954,Z1954⟩,⟨(R u49 Z2686 49),(R (R Z6481 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3620,(R (R Z7253 u74 74) u119 119),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3675,(R (R Z7288 u74 74) u119 119),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1215 32),Z5104,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1996,Z5724,Z1996,Z1996⟩,⟨Z2769,Z6548,Z2769,Z2769⟩⟩,⟨⟨(R u68 Z392 68),Z3871,(R (R Z7568 u21 21) u85 85),(R u68 Z392 68)⟩,⟨(R u96 Z1446 96),Z5228,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2164,Z5832,Z2164,Z2164⟩,⟨Z3042,(R Z6901 u74 74),Z3042,Z3042⟩⟩,⟨⟨Z656,Z4746,(R (R Z7657 u21 21) u85 85),Z656⟩,⟨(R u32 Z1628 32),Z5372,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2311,(R Z6154 u119 119),Z2311,Z2311⟩,⟨(R Z3207 u110 110),(R (R Z7049 u74 74) u119 119),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4940,Z7790,(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1847,Z5548,Z1847,Z1847⟩,⟨(R u112 Z2481 112),Z6344,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3449,(R Z7182 u74 74),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z267,Z3758,(R (R Z7337 u21 21) u85 85),Z267⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5138,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z5749,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2808 u51 51),(R Z6588 u119 119),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z512,Z3980,Z7590,Z512⟩,⟨Z1508,Z5262,Z1508,Z1508⟩,⟨Z2205,Z5861,Z2205,Z2205⟩,⟨Z3073,Z6927,Z3073,Z3073⟩⟩,⟨⟨Z679,Z4798,(R (R Z7673 u21 21) u85 85),Z679⟩,⟨(R u96 Z1651 96),Z5407,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2343 u110 110),(R Z6200 u74 74),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3260,(R (R Z7095 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4998,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5574,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2617 113),Z6444,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3509,(R Z7220 u74 74),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z308,Z3800,(R Z7384 u119 119),Z308⟩,⟨Z1371,Z5167,Z1371,Z1371⟩,⟨(R u112 Z2071 112),Z5779,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,Z6632,Z2946,Z2946⟩⟩,⟨⟨Z551,Z4236,Z7615,Z551⟩,⟨(R u96 Z1546 96),Z5291,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2232,Z5922,Z2232,Z2232⟩,⟨Z3109,(R (R Z6974 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z740,Z4878,(R Z7690 u89 89),Z740⟩,⟨(R u2 Z1730 2),Z5472,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2403 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,(R Z7118 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R u82 (R u68 Z1031 68) 82),Z5043,(R u82 (R u68 Z1031 68) 82),(R u82 (R u68 Z1031 68) 82)⟩,⟨Z1924,Z5634,Z1924,Z1924⟩,⟨Z2664,(R (R Z6465 u21 21) u85 85),Z2664,Z2664⟩,⟨Z3566,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z346,Z3852,(R (R Z7426 u21 21) u85 85),Z346⟩,⟨(R Z1410 u89 89),Z5191,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2133 u121 121),Z5810,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6692 u119 119),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z614 u74 74),Z4620,(R (R (R Z7641 u21 21) u85 85) u89 89),(R Z614 u74 74)⟩,⟨(R u32 Z1578 32),Z5330,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),Z6076,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3156 u121 121),Z6998,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z770,Z4914,Z7746,Z770⟩,⟨Z1799,Z5521,Z1799,Z1799⟩,⟨(R u112 Z2435 112),Z6300,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3413,Z7150,Z3413,Z3413⟩⟩,⟨⟨Z1154,Z5065,Z1154,Z1154⟩,⟨Z1962,Z5687,Z1962,Z1962⟩,⟨(R u49 Z2698 49),(R (R Z6488 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3644,(R Z7259 u74 74),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3652,(R Z7269 u74 74),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1180,Z5070,Z1180,Z1180⟩,⟨(R Z1972 u110 110),Z5704,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2734,(R Z6495 u89 89),Z2734,Z2734⟩⟩,⟨⟨(R Z352 u67 67),Z3858,(R (R Z7431 u21 21) u85 85),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),Z5202,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2141,Z5817,Z2141,Z2141⟩,⟨Z3009,Z6704,Z3009,Z3009⟩⟩,⟨⟨Z634,Z4692,(R (R Z7646 u21 21) u85 85),Z634⟩,⟨(R u96 Z1599 96),Z5337,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2279 112),Z6092,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3167,(R Z7032 u119 119),Z3167,Z3167⟩⟩,⟨⟨Z775,Z4920,Z7769,Z775⟩,⟨(R Z1817 u67 67),Z5531,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u48 Z2461 48),Z6312,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3427,Z7161,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3701,(R (R Z7295 u21 21) u85 85),(R u65 Z231 65)⟩,⟨(R u96 Z1229 96),Z5114,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,Z5733,Z2010,Z2010⟩,⟨Z2780,Z6560,Z2780,Z2780⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3876,(R (R Z7573 u21 21) u85 85),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1457 96),Z5236,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5840,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R Z3047 u121 121),(R Z6908 u74 74),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z663,Z4757,(R (R Z7662 u21 21) u85 85),Z663⟩,⟨(R u32 Z1638 32),Z5389,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2319,(R Z6176 u74 74),Z2319,Z2319⟩,⟨Z3223,Z7059,Z3223,Z3223⟩⟩,⟨⟨Z941,Z4957,Z7796,Z941⟩,⟨Z1856,Z5559,Z1856,Z1856⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6408 u89 89),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3456,(R Z7187 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z283,Z3763,(R (R Z7342 u21 21) u85 85),Z283⟩,⟨Z1317,Z5144,Z1317,Z1317⟩,⟨(R u48 Z2044 48),Z5758,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2841,Z6600,Z2841,Z2841⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4080,Z7596,(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5267,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2217,Z5866,Z2217,Z2217⟩,⟨Z3080,(R Z6960 u89 89),Z3080,Z3080⟩⟩,⟨⟨Z697,Z4822,(R (R Z7679 u21 21) u85 85),Z697⟩,⟨(R u96 Z1656 96),Z5414,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2350 48),(R Z6212 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5011,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1900,Z5581,Z1900,Z1900⟩,⟨Z2647,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2647,Z2647⟩,⟨Z3528,(R Z7225 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3823,(R (R Z7411 u21 21) u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨Z1380,Z5176,Z1380,Z1380⟩,⟨Z2084,Z5785,Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),Z6656,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4512,Z7624,(R Z562 u67 67)⟩,⟨(R u96 Z1557 96),Z5301,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2238,Z5951,Z2238,Z2238⟩,⟨(R Z3130 u57 57),(R (R Z6979 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z746,Z4901,(R (R Z7701 u89 89) u119 119),Z746⟩,⟨(R (R Z1762 u66 66) u114 114),Z5487,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2408 48),Z6268,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3341,(R Z7126 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R Z1119 u21 21),Z5054,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1934,Z5661,Z1934,Z1934⟩,⟨(R Z2675 u114 114),(R (R Z6472 u21 21) u85 85),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3613,(R (R Z7242 u74 74) u89 89),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3660,(R Z7273 u74 74),(R u68 Z184 68)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5083,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1984,Z5712,Z1984,Z1984⟩,⟨Z2750,(R Z6528 u89 89),Z2750,Z2750⟩⟩,⟨⟨(R Z375 u4 4),Z3862,Z7446,(R Z375 u4 4)⟩,⟨(R u32 Z1426 32),Z5213,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2146,Z5825,Z2146,Z2146⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6884 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z645,Z4732,(R (R Z7650 u21 21) u85 85),Z645⟩,⟨(R u96 Z1603 96),Z5357,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2286 112),(R (R Z6121 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3180,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4929,Z7775,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,Z5538,Z1821,Z1821⟩,⟨(R u48 Z2467 48),Z6326,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3434,(R Z7173 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z247,Z3708,Z7322,Z247⟩,⟨(R u96 Z1241 96),Z5125,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2021,Z5742,Z2021,Z2021⟩,⟨(R Z2785 u114 114),Z6572,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u2 Z473 2),Z3880,(R (R Z7577 u21 21) u85 85),(R u2 Z473 2)⟩,⟨Z1473,Z5251,Z1473,Z1473⟩,⟨Z2191,Z5850,Z2191,Z2191⟩,⟨(R Z3051 u121 121),(R Z6912 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z668,Z4763,(R (R Z7666 u21 21) u85 85),Z668⟩,⟨(R u96 Z1644 96),Z5395,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2335,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2335,Z2335⟩,⟨Z3234,(R Z7071 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4973,(R Z7844 u119 119),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1860 68),Z5563,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2516 113),Z6422,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R Z7195 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z293,Z3769,Z7360,Z293⟩,⟨(R u82 Z1348 82),Z5152,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2050 48),Z5767,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2865,Z6612,Z2865,Z2865⟩⟩,⟨⟨Z539,Z4148,Z7602,Z539⟩,⟨(R u32 Z1522 32),Z5280,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2224,Z5870,Z2224,Z2224⟩,⟨Z3099,Z6965,Z3099,Z3099⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4848,(R (R (R Z7683 u21 21) u85 85) u119 119),(R (R Z723 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5429,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2360 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7111 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u82 Z1019 82),Z5028,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1907,Z5585,Z1907,Z1907⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6456 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3543,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z329,Z3829,Z7415,Z329⟩,⟨Z1396,Z5182,Z1396,Z1396⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5792,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z6670,Z2984,Z2984⟩⟩,⟨⟨Z569,Z4532,(R (R (R Z7634 u21 21) u85 85) u89 89),Z569⟩,⟨(R u96 Z1561 96),Z5305,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2248 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3140,(R Z6985 u89 89),Z3140,Z3140⟩⟩,⟨⟨Z761,Z4905,(R Z7710 u89 89),Z761⟩,⟨(R (R Z1786 u33 33) u51 51),Z5501,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6276,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3392,(R Z7133 u119 119),Z3392,Z3392⟩⟩,⟨⟨Z1137,Z5058,Z1137,Z1137⟩,⟨Z1950,Z5671,Z1950,Z1950⟩,⟨(R Z2680 u114 114),(R (R (R Z6477 u21 21) u85 85) u119 119),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3617,(R Z7250 u74 74),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3668,(R Z7282 u74 74),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1206 32),Z5097,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1992,Z5721,Z1992,Z1992⟩,⟨(R Z2759 u50 50),Z6540,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u68 Z380 68),Z3868,Z7460,(R u68 Z380 68)⟩,⟨(R u96 Z1440 96),Z5224,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2156,Z5829,Z2156,Z2156⟩,⟨Z3033,Z6892,Z3033,Z3033⟩⟩,⟨⟨Z651,Z4738,(R (R Z7654 u21 21) u85 85),Z651⟩,⟨(R u96 Z1607 96),Z5362,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2306,Z6138,Z2306,Z2306⟩,⟨Z3189,(R Z7045 u74 74),Z3189,Z3189⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4933,Z7785,(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1844 u4 4),Z5543,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2474 112),(R Z6334 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3445,(R Z7179 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z263,Z3719,(R (R Z7334 u21 21) u85 85),Z263⟩,⟨(R u96 Z1247 96),Z5133,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2027 u119 119),Z5746,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2796,Z6582,Z2796,Z2796⟩⟩,⟨⟨Z478,Z3885,(R (R Z7584 u89 89) u119 119),Z478⟩,⟨Z1482,Z5259,Z1482,Z1482⟩,⟨Z2202,Z5857,Z2202,Z2202⟩,⟨Z3066,(R (R Z6920 u21 21) u85 85),Z3066,Z3066⟩⟩,⟨⟨Z676,Z4778,(R (R Z7670 u21 21) u85 85),Z676⟩,⟨(R u96 Z1648 96),Z5404,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2340,(R Z6194 u74 74),Z2340,Z2340⟩,⟨Z3250,Z7075,Z3250,Z3250⟩⟩,⟨⟨Z980,Z4994,Z980,Z980⟩,⟨Z1873,Z5570,Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z6434 u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3503,(R Z7217 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3793,Z7375,(R Z298 u66 66)⟩,⟨Z1362,Z5161,Z1362,Z1362⟩,⟨(R u112 Z2065 112),Z5776,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2890 u119 119),Z6622,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z545,Z4212,(R Z7608 u119 119),Z545⟩,⟨(R u32 Z1533 32),Z5285,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2229,(R Z5887 u74 74),Z2229,Z2229⟩,⟨Z3105,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z737,Z4867,(R (R Z7687 u21 21) u85 85),Z737⟩,⟨Z1723,Z5455,Z1723,Z1723⟩,⟨(R u48 Z2364 48),(R Z6232 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3322,(R (R Z7115 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u82 Z1028 82),Z5035,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1920,Z5608,Z1920,Z1920⟩,⟨Z2661,(R (R Z6461 u21 21) u85 85),Z2661,Z2661⟩,⟨Z3560,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z340,Z3842,(R (R (R Z7423 u21 21) u85 85) u89 89),Z340⟩,⟨(R Z1407 u89 89),Z5186,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2116,Z5803,Z2116,Z2116⟩,⟨(R (R Z2993 u114 114) u121 121),Z6684,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z591 u4 4),Z4584,(R (R (R Z7638 u21 21) u85 85) u89 89),(R Z591 u4 4)⟩,⟨(R u32 Z1575 32),Z5309,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2255 48),Z6062,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3153 u121 121),Z6995,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z766,Z4910,Z7733,Z766⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5506,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),Z6288,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3397,Z7142,Z3397,Z3397⟩⟩,⟨⟨Z1141,Z5062,Z1141,Z1141⟩,⟨Z1956,Z5683,Z1956,Z1956⟩,⟨(R u49 Z2687 49),(R (R Z6482 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3632,(R Z7254 u74 74),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3677,(R (R Z7289 u74 74) u119 119),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u32 Z1216 32),Z5107,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1997,Z5727,Z1997,Z1997⟩,⟨Z2770,Z6552,Z2770,Z2770⟩⟩,⟨⟨Z403,Z3872,(R (R Z7569 u21 21) u85 85),Z403⟩,⟨(R u96 Z1450 96),Z5229,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2165,Z5833,Z2165,Z2165⟩,⟨Z3043,(R Z6902 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z657,Z4750,(R (R Z7658 u21 21) u85 85),Z657⟩,⟨(R u32 Z1629 32),Z5373,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2312,(R Z6156 u119 119),Z2312,Z2312⟩,⟨(R Z3208 u110 110),(R Z7052 u74 74),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4943,(R Z7791 u119 119),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u68 Z1848 68),Z5550,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2482 112),Z6348,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3451,(R Z7183 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z276,Z3759,(R (R Z7338 u21 21) u85 85),Z276⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5139,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5750,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2809 u51 51),Z6590,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z518,Z3984,Z7591,Z518⟩,⟨(R (R Z1513 u85 85) u89 89),Z5263,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2206,Z5862,Z2206,Z2206⟩,⟨Z3074,(R Z6928 u119 119),Z3074,Z3074⟩⟩,⟨⟨Z680,Z4812,(R (R (R Z7674 u21 21) u85 85) u119 119),Z680⟩,⟨(R u96 Z1652 96),Z5408,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2344 u110 110),(R Z6202 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3261 u119 119),Z7097,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5000,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5575,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2626 u119 119),Z6446,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3510,(R Z7221 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z309,Z3810,(R Z7388 u119 119),Z309⟩,⟨Z1374,Z5168,Z1374,Z1374⟩,⟨(R u112 Z2073 112),Z5780,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,(R Z6638 u119 119),Z2958,Z2958⟩⟩,⟨⟨Z554,Z4276,Z7617,Z554⟩,⟨(R u96 Z1547 96),Z5292,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2233,Z5930,Z2233,Z2233⟩,⟨Z3115,(R (R Z6975 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z741,Z4879,(R (R Z7693 u89 89) u119 119),Z741⟩,⟨(R (R Z1733 u33 33) u50 50),Z5473,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,(R Z7119 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z1095,Z5046,Z1095,Z1095⟩,⟨Z1927,Z5643,Z1927,Z1927⟩,⟨Z2671,(R (R Z6466 u21 21) u85 85),Z2671,Z2671⟩,⟨Z3572,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3854,(R (R Z7427 u21 21) u85 85),(R Z347 u67 67)⟩,⟨Z1411,Z5192,Z1411,Z1411⟩,⟨(R Z2134 u121 121),Z5811,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R Z2998 u114 114),(R Z6694 u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z618,Z4628,(R (R (R Z7642 u21 21) u85 85) u89 89),Z618⟩,⟨(R u32 Z1579 32),Z5332,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2269 112),Z6080,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3157 u121 121),Z6999,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z771,Z4915,Z7748,Z771⟩,⟨Z1808,Z5524,Z1808,Z1808⟩,⟨(R u112 Z2436 112),(R (R Z6301 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3415,Z7151,Z3415,Z3415⟩⟩,⟨⟨Z1155,Z5066,Z1155,Z1155⟩,⟨Z1963,Z5692,Z1963,Z1963⟩,⟨(R u113 Z2712 113),(R (R Z6489 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3645,(R Z7260 u74 74),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37719 ok37719)
