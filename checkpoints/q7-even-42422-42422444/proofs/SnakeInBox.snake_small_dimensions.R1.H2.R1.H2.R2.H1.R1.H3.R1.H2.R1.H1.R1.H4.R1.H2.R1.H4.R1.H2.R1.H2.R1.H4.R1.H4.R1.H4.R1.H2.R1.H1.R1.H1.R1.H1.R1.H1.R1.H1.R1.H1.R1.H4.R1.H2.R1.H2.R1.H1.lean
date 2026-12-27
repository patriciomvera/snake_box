import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s34129 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3490121) (lf 286731) (lf 286731)) (node (lf 128104984289447) (lf 6198817663272125448220) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929432590) (lf 141298384551956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080992568731861164) (lf 8781541969884674048014) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686377) (lf 9371729702649489375262) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 1318986) (lf 1761367) (lf 1761367)) (node (lf 205617131094135) (lf 9076545764274534137878) (lf 205617131094135) (lf 205617131094135))) (node (node (lf 14429708439) (lf 878304192522305566) (lf 14429708439) (lf 14429708439)) (node (lf 8389107771) (lf 7822347324439237607470) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356763) (lf 9076545756577952743432) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711704186634616894) (lf 11140677670) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431771) (lf 6420169578360718196752) (lf 52231030431771) (lf 52231030431771)) (node (lf 47834058006599) (lf 88519813898248) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 945832893065281548) (lf 1810593) (lf 1810593)) (lf 3375385))) (node (node (node (lf 1188989885655154697) (lf 3277139) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 33538124849165) (lf 6862945485923151052828) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465169) (lf 10805755926) (lf 5436465169) (lf 5436465169)) (node (lf 132507192090831) (lf 9224416950041839468558) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9961593105863934074890) (lf 3383707) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1098981675520925860) (lf 7600977379558972555294) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804653068499) (lf 16778535034) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641238745) (lf 9224416954439885979670) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 810742494416699427) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 7822347327737772490804) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 9224470989938833129480) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 8560235097389424853030) (lf 1056881) (lf 1056881))) (node (node (lf 270361) (lf 7527055287578597376016) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877768) (lf 891801246032773128) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2007269) (lf 747675606019375118) (lf 2007269) (lf 2007269)) (lf 3490079))) (node (node (node (lf 1006739467) (lf 3228003) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567662002214) (lf 7600896313666168111132) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16174948497) (lf 1157533966220705818) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991730552880) (lf 1098968476816801812) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 1080943082922598416) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 9150368779262130241576) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 137449758998602) (lf 5973401625) (lf 5973401625)) (node (lf 13946297033705294348346) (lf 127553684439066) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 120409073885339) (lf 981891933633462330) (lf 120409073885339) (lf 120409073885339)) (node (lf 516157) (lf 9371927876426256826426) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 1125976880844013580) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 16375513162) (lf 3416479) (lf 3416479))) (node (node (lf 99517145063557) (lf 8043708236831480463376) (lf 99517145063557) (lf 99517145063557)) (node (lf 43435877294091) (lf 88520081883148) (lf 43435877294091) (lf 43435877294091)) (node (lf 136905372803241) (lf 6051225688587089690638) (lf 136905372803241) (lf 136905372803241)) (lf 3391789))) (node (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719401) (lf 9150566931048665137180) (lf 3288719401) (lf 3288719401)) (node (lf 5704933397) (lf 1157552658589745188) (lf 5704933397) (lf 5704933397)) (node (lf 1675407238955171892) (lf 1108013059601661972) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 46731190542357) (lf 1080947480969109528) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624193450011) (lf 9372062974519473537064) (lf 67624193450011) (lf 67624193450011)) (node (lf 9150562459341049888920) (lf 6051171642093026263048) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14020102025499227619388) (lf 127554355527716) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85837127663781805736280084) (lf 1117009263874179107) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 9372081008709192351820) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 91268860657676) (lf 778321) (lf 778321)) (node (lf 3408145) (lf 137455329034356) (lf 3408145) (lf 3408145))) (node (node (lf 1384489) (lf 7379472332187444281368) (lf 1384489) (lf 1384489)) (node (lf 5167996941) (lf 17248141326) (lf 5167996941) (lf 5167996941)) (node (lf 16175161517) (lf 747675608435441678) (lf 16175161517) (lf 16175161517)) (lf 3473729)))) (node (node (node (node (lf 1597579) (lf 3244363) (lf 1597579) (lf 1597579)) (node (lf 128104984289445) (lf 6862900449926877265948) (lf 128104984289445) (lf 128104984289445)) (node (lf 131406606491847) (lf 108862456250388) (lf 131406606491847) (lf 131406606491847)) (node (lf 1957999) (lf 945833992576909326) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 7379535385880762466334) (lf 1482805) (lf 1482805)) (node (lf 65427317907539) (lf 14094180434) (lf 65427317907539) (lf 65427317907539)) (node (lf 17114800375) (lf 127553416003606) (lf 17114800375) (lf 17114800375))) (node (node (lf 31337759301653) (lf 981891931754414110) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 7896161322331974303790) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051418) (lf 127552476479496) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 140204578824415) (lf 134151559610406) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 86441664369572614550798350) (lf 7822122127965194256400) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118211393167559) (lf 137449759055994) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 8560235083095773691916) (lf 2105553) (lf 2105553)) (lf 3490073))) (node (node (node (lf 110510650499205) (lf 3359067) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068316686594672459788) (lf 7822194192156302082076) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965257) (lf 88520752971798) (lf 7583965257) (lf 7583965257)) (node (lf 132507191861423) (lf 9076897040647423164430) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113811198697611) (lf 107212584542232) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577405079) (lf 9371873817837565493278) (lf 16577405079) (lf 16577405079)) (node (lf 135804116164759) (lf 1044943976006484038) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812229816) (lf 9224470997635414523926) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738724379) (lf 927837185984806947) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 9150548929844295155764) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 8559928838321111941132) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 9224317884044176670758) (lf 2105585) (lf 2105585))) (node (node (lf 1319065) (lf 9371729694952907980816) (lf 1319065) (lf 1319065)) (node (lf 119310502125705) (lf 1044923633363648520) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642313) (lf 945833992576466958) (lf 66528037642313) (lf 66528037642313)) (lf 3309861))) (node (node (node (lf 5033287691) (lf 3178857) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221927) (lf 9150422815860589019164) (lf 131403519221927) (lf 131403519221927)) (node (lf 185823237144659) (lf 1044923634571608090) (lf 185823237144659) (lf 185823237144659)) (node (lf 16175194289) (lf 1071947978161569812) (lf 16175194289) (lf 16175194289))) (node (node (lf 114908697059469) (lf 711652306357305368) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515701) (lf 8043618178033072422952) (lf 1515701) (lf 1515701)) (node (lf 5973286937) (lf 1157559260223012968) (lf 5973286937) (lf 5973286937)) (node (lf 139105067163835) (lf 137449289236506) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 120409073868939) (lf 954873077803057187) (lf 120409073868939) (lf 120409073868939)) (node (lf 499761) (lf 9150512912042392404040) (lf 499761) (lf 499761)) (node (lf 14967070935) (lf 7748308127873434304524) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 130855977467986) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 9372080975723843518480) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 1098966829160628236) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621449384) (lf 9002704740385986658318) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3522861))) (node (node (node (lf 9887797121271134789642) (lf 3277173) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3288702993) (lf 9372080982320913285148) (lf 3288702993) (lf 3288702993)) (node (lf 6241820693) (lf 11141128230) (lf 6241820693) (lf 6241820693)) (node (lf 136905641074869) (lf 1126034055449444372) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1243039678521868309) (lf 711654505380560924) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12685107355) (lf 7822338316140471222316) (lf 12685107355) (lf 12685107355)) (node (lf 67626341195803) (lf 9002650693891923230728) (lf 67626341195803) (lf 67626341195803)) (node (lf 16980599029) (lf 137449960325156) (lf 16980599029) (lf 16980599029))) (node (node (lf 121506572230797) (lf 1117010363385823267) (lf 121506572230797) (lf 121506572230797)) (node (lf 1450145) (lf 9372081009808703979598) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 108861046964236) (lf 729169) (lf 729169)) (node (lf 3522833) (lf 1126034055449444426) (lf 3522833) (lf 3522833))) (node (node (lf 57727112241161) (lf 7379535382582227583000) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432077) (lf 141296774234126) (lf 14027432077) (lf 14027432077)) (node (lf 16980517093) (lf 9002758783581515202574) (lf 16980517093) (lf 16980517093)) (lf 3178821)))) (node (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289417) (lf 7822131141761518780444) (lf 128104984289417) (lf 128104984289417)) (node (lf 1071978771065200838) (lf 141302814277652) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 69826572574767) (lf 1107963581578166286) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17043571204107) (lf 3375485) (lf 17043571204107) (lf 17043571204107)) (node (lf 11363716799950966136868) (lf 7896044219945569435678) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65427317907527) (lf 15973228654) (lf 65427317907527) (lf 65427317907527)) (node (lf 2039929) (lf 137449020801046) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107194376) (lf 1144001175226703902) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 9372026949020989390894) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 137448081276936) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099734106334) (lf 7748524314949199642662) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606218076303) (lf 7379409277394614468624) (lf 122606218076303) (lf 122606218076303)) (node (lf 117661570228418) (lf 141296371138568) (lf 117661570228418) (lf 117661570228418)) (node (lf 23757406242) (lf 8781695091172493295628) (lf 23757406242) (lf 23757406242)) (lf 3277083))) (node (node (node (lf 110512261177481) (lf 3408225) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460010125) (lf 7379481341585722294300) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448521) (lf 1157559254720086038) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788374734) (lf 1107967979624251412) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 927837190414786698) (lf 711647908310794256) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1368215) (lf 9150566932148176764958) (lf 1368215) (lf 1368215)) (node (lf 9076798002144061571222) (lf 1157562556476244038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827377979483) (lf 9224110711864247484442) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738707979) (lf 1116988373152940067) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325087) (lf 8043699252721969889338) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 747674506507747340) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 7822320286348798918672) (lf 1351717) (lf 1351717)) (node (lf 1044953874766045382) (lf 1157559253780561928) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621361844068098120) (lf 1125977980355641358) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3260711))) (node (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 855780697969049742) (lf 7822338307344378200092) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 981902380739748034) (lf 1157562553523453978) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9445818464106941382832) (lf 14093533204) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 97316510998665) (lf 810731499300347928) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622761) (lf 9371846801737359360040) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 5682227753418909384712) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663447770) (lf 9224470999834437779482) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 981886983818403978) (lf 1144024264971190307) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564861) (lf 9372026963314640552008) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 9076473701182937939980) (lf 14967038159) (lf 14967038159)) (node (lf 3293449) (lf 130857453863016) (lf 3293449) (lf 3293449))) (node (node (lf 1026919682362613892) (lf 8043483061248158040088) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12175328519692063703115) (lf 141296773791758) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1925227) (lf 738668409180684302) (lf 1925227) (lf 1925227)) (lf 3424565))) (node (node (node (lf 86321394720901) (lf 3211639) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702701) (lf 6862963501421172195358) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771155) (lf 945847192018108454) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982748884) (lf 7305649325995941199894) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 47830836387863) (lf 918820090991108124) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845889723) (lf 7600869301964008489006) (lf 16845889723) (lf 16845889723)) (node (lf 67626072629275) (lf 84671522357256) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980549853) (lf 945846087204814884) (lf 16980549853) (lf 16980549853))) (node (node (lf 8117414157133615939724) (lf 1144046255204073507) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 9372081013107238862932) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 130851279847436) (lf 1827037) (lf 1827037)) (lf 3277077)) (node (node (lf 89464347826474012186542088) (lf 9371846792941266337816) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 61028197556295) (lf 1098966829294845966) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980517037) (lf 115458251046926) (lf 16980517037) (lf 16980517037)) (lf 3293509)))) (node (node (node (node (lf 40133852274697) (lf 3457359) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118005452542083208) (lf 9150296715071022415900) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092566125265038) (lf 1157509776696098838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438094895) (lf 9002956941965119864846) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 25840603750411) (lf 3473789) (lf 25840603750411) (lf 25840603750411)) (node (lf 16443220149) (lf 9297996769550045495326) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748119) (lf 16509747233) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445145505848) (lf 1107967979624677398) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972865490711134344) (lf 954870334661230632) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16980091061) (lf 7600959377255090946100) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 9076842994153359736840) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 945847186716442662) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843072142) (lf 6420241635954756255760) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7047028807) (lf 9127075848) (lf 7047028807) (lf 7047028807)) (node (lf 15705342146) (lf 9224470992137856385036) (lf 15705342146) (lf 15705342146)) (lf 3473693))) (node (node (node (lf 900812294115631236) (lf 3514795) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 846773498580074636) (lf 6862999529118679597084) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948557) (lf 1157516374034399258) (lf 16174948557) (lf 16174948557)) (node (lf 1144045712696787118) (lf 11006148628) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 9346855575561) (lf 900827137522073616) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577257623) (lf 9372080983420424912926) (lf 16577257623) (lf 16577257623)) (node (lf 1777753) (lf 130852689133642) (lf 1777753) (lf 1777753)) (node (lf 69827243630683) (lf 9224119719063502241818) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 10404369013426501148682) (lf 954862082686615587) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2089151) (lf 8043735281518988918842) (lf 2089151) (lf 2089151)) (node (lf 6376087631) (lf 945832893064839180) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 137452242026566) (lf 3293443) (lf 3293443))) (node (node (lf 1315079681447600162) (lf 9298059812248247402512) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 8560262142083443769480) (lf 725164211797442572) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 675618014397382670) (lf 132506789388489) (lf 132506789388489)) (lf 3457321))) (node (node (node (lf 42333143932939) (lf 3375473) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781505959783715618958) (lf 8043708243428550230044) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 11006910500) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 16509747220) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850316) (lf 954846689523687448) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 8855392010868080934952) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 8559919828922833928200) (lf 14564368537) (lf 14564368537)) (node (lf 1144052309766652090) (lf 7748380198661611896868) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 33537051025429) (lf 963886874261880867) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105535) (lf 9371900864724097204300) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 8559982881516640485388) (lf 14966972575) (lf 14966972575)) (node (lf 3326221) (lf 134156391448686) (lf 3326221) (lf 3326221))) (node (node (lf 161630893957154) (lf 7379409281792660979736) (lf 161630893957154) (lf 161630893957154)) (node (lf 12175328519692063694858) (lf 1157515273717448718) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1958123) (lf 9002749776382260445198) (lf 1958123) (lf 1958123)) (lf 3350935))) (node (node (node (lf 112710479126669) (lf 3309943) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686313) (lf 7379481342685233922078) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716114) (lf 13288128545) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135041811574325428) (lf 91269531746326) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 152837887819799) (lf 1116978477548199964) (lf 152837887819799) (lf 152837887819799)) (node (lf 1548349) (lf 9150485876150976970798) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 90169080578056) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243729007) (lf 9002956954059747770404) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 34636696870935) (lf 5756068777307456864272) (lf 34636696870935) (lf 34636696870935)) (node (lf 21743894600) (lf 9372081016405773746266) (lf 21743894600) (lf 21743894600)) (node (lf 1826977) (lf 7748524300655548481548) (lf 1826977) (lf 1826977)) (lf 3211543)) (node (node (lf 101716168335525) (lf 9298113859841822457880) (lf 101716168335525) (lf 101716168335525)) (node (lf 52232104501263) (lf 1157562552718147598) (lf 52232104501263) (lf 52232104501263)) (node (lf 15369609389) (lf 135249460641806) (lf 15369609389) (lf 15369609389)) (lf 3227975))))) (node (node (node (node (node (lf 17314365450) (lf 3539273) (lf 17314365450) (lf 17314365450)) (node (lf 101716168335497) (lf 6346391615862070296604) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967751) (lf 270356) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135039063197843628) (lf 9002902898769591320590) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 6862999530218191224862) (lf 16174686353) (lf 16174686353)) (node (lf 65426915254355) (lf 1056842) (lf 65426915254355) (lf 65426915254355)) (node (lf 205616728432726) (lf 108861718052886) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 117658348617879) (lf 900827138461597726) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094074909) (lf 8043708253324154880046) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 108860778528776) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186097745982) (lf 115459861659686) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 52228882882575) (lf 6862891436130552741904) (lf 52228882882575) (lf 52228882882575)) (node (lf 179225630408775) (lf 88520082333708) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777873) (lf 1044912086343827468) (lf 1777873) (lf 1777873)) (lf 3408153))) (node (node (node (lf 1188989886728962057) (lf 3293523) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11068316686594672459788) (lf 7379454319987958022172) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436448841) (lf 10067386390) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 9003083042754686468110) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961593105864873598986) (lf 3473791) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1515687) (lf 8043699237328807100446) (lf 1515687) (lf 1515687)) (node (lf 122609976631447) (lf 17249026170) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641238713) (lf 9003083047152732979222) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 17044376608779) (lf 954870334929666092) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228341791) (lf 7896134304032744914996) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 639588114242846732) (lf 14832853205) (lf 14832853205)) (node (lf 2105599) (lf 8781596026274342125606) (lf 2105599) (lf 2105599))) (node (node (lf 270353) (lf 7600842263873569800208) (lf 270353) (lf 270353)) (node (lf 128107132035271) (lf 1157533965012746248) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876133) (lf 9529622542) (lf 1876133) (lf 1876133)) (lf 3178789))) (node (node (node (lf 1812045835) (lf 3260771) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 7822257242551085383708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 88521021407258) (lf 1728595) (lf 1728595)) (node (lf 13577380161131920359472) (lf 11140382740) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907429036952849055752) (lf 1116971880478433296) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 7379508369780556333096) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 1157552661676752978) (lf 8120901717) (lf 8120901717)) (node (lf 13946306040904549089338) (lf 130852219371546) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 102815008776331) (lf 1080966172666970147) (lf 102815008776331) (lf 102815008776331)) (node (lf 516153) (lf 9372026955618059157562) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 82472767504396) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 16509747274) (lf 3449251) (lf 3449251))) (node (node (lf 125905424130181) (lf 8855364976076177129488) (lf 125905424130181) (lf 125905424130181)) (node (lf 58829979623499) (lf 945844441829752844) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789159081) (lf 6125012664882062114830) (lf 132506789159081) (lf 132506789159081)) (lf 3440941))) (node (node (node (lf 9887652997286160605194) (lf 3506545) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288719377) (lf 9298140883638609985564) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158293) (lf 1157559255659610148) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 1126027458379579412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46732801155093) (lf 1116976278524944408) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371881811994) (lf 9372080988917983051816) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1794139) (lf 78074452492296) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 130852890460196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 1117009268907638868) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 9150666037728258162766) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 7748380185467472363532) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 137455463252086) (lf 3440913) (lf 3440913))) (node (node (lf 31338833174565) (lf 7600842268271616311320) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436448781) (lf 891801246435426318) (lf 5436448781) (lf 5436448781)) (node (lf 16980467917) (lf 7748380186566983991310) (lf 16980467917) (lf 16980467917)) (lf 3506497)))) (node (node (node (node (lf 13020250244) (lf 3260747) (lf 13020250244) (lf 13020250244)) (node (lf 101716168319113) (lf 7379409283991684235292) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609439662223) (lf 10805133332) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574827) (lf 1044913185855455246) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538661720085) (lf 7527109338470707314718) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426781003847) (lf 17248698450) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 130851950936086) (lf 16712130775) (lf 16712130775))) (node (node (lf 84626873552489231146975240) (lf 1080950779503992862) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107741) (lf 8855392014166615818286) (lf 8389107741) (lf 8389107741)) (node (lf 1126020867820241050) (lf 130851011411976) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 140204578824383) (lf 135251071254566) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86441664369572614550765582) (lf 8043483056850111528976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 963883583378350274) (lf 1157502079175065608) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1712289) (lf 8781596011980690964492) (lf 1712289) (lf 1712289)) (lf 3522841))) (node (node (node (lf 110512261111941) (lf 3391835) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318390243469) (lf 8043555121041219354652) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 945844442500841494) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485263) (lf 9224470993237368012814) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113811198828687) (lf 116561319460899) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564839) (lf 8043735266125826129950) (lf 1564839) (lf 1564839)) (node (lf 135804116066455) (lf 1157552660871446598) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302006923448) (lf 90170288537626) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 32437673615371) (lf 927848737299611694) (lf 32437673615371) (lf 32437673615371)) (node (lf 8523341855) (lf 9372026952319524274228) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 9002650696090946486284) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 9076843010646034153510) (lf 3162371) (lf 3162371))) (node (node (lf 1319057) (lf 7379508356586416799760) (lf 1319057) (lf 1319057)) (node (lf 128106595147913) (lf 1157552656710696968) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 1071934784021889038) (lf 66528037642281) (lf 66528037642281)) (lf 3326245))) (node (node (node (lf 5033385995) (lf 3211625) (lf 5033385995) (lf 5033385995)) (node (lf 131403519221903) (lf 9297996768450533867548) (lf 131403519221903) (lf 131403519221903)) (node (lf 185823505580115) (lf 1157552657918656538) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175145169) (lf 1098969576328445972) (lf 16175145169) (lf 16175145169))) (node (node (lf 97316511015049) (lf 756688302966595608) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515689) (lf 7600959370658021179432) (lf 1515689) (lf 1515689)) (node (lf 8120901657) (lf 1126030759531855982) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 8560181047596826542106) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 837756402579759242) (lf 963880277192015907) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 466993) (lf 9371873840927309676616) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 8559964867118130970636) (lf 14967070927) (lf 14967070927)) (node (lf 3383707) (lf 134154512400466) (lf 3383707) (lf 3383707))) (node (node (lf 810742502202318980) (lf 5829873772398985314328) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 50033081278475) (lf 1157559254048997388) (lf 50033081278475) (lf 50033081278475)) (node (lf 1080992018976014504) (lf 6125057700878335901710) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359023))) (node (node (node (lf 95117487743115) (lf 3309941) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288670225) (lf 6862945487022662680606) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045589) (lf 17248337958) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 84672461881366) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243039680132481045) (lf 878288799225069596) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16845873339) (lf 9372026947921477763116) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694859) (lf 9126969352) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 891802891139465252) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730843) (lf 1144031961552699427) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105521) (lf 9371927890719907987540) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 9395847180) (lf 1056857) (lf 1056857)) (node (lf 3178773) (lf 9224480053213180903534) (lf 3178773) (lf 3178773))) (node (node (lf 57727112224777) (lf 8043618169236979400728) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738445) (lf 1044923633766301710) (lf 14832738445) (lf 14832738445)) (node (lf 16175112397) (lf 9076545759876487626766) (lf 16175112397) (lf 16175112397)) (lf 3195205)))) (node (node (node (node (lf 90169349832837) (lf 3457357) (lf 90169349832837) (lf 90169349832837)) (node (lf 6789194545579406164104) (lf 7895918118056491204636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 999913480378695822) (lf 141303619682324) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 62129856700463) (lf 1125977980356083726) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622757) (lf 8043618172535514284062) (lf 12416622757) (lf 12416622757)) (node (lf 65426780905495) (lf 17248927854) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 1044917583901966358) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 119307280507017) (lf 774711497837576227) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091067) (lf 9372062977818008420398) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1044909887320571912) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099733975230) (lf 8560181054193896308774) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7010483411371519295630) (lf 7526983229984559317008) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1646665) (lf 725162012505718792) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 9003083041655174840332) (lf 1925349) (lf 1925349)) (lf 3375389))) (node (node (node (lf 110512261243017) (lf 3440993) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992677) (lf 7527055294175667142684) (lf 12684992677) (lf 12684992677)) (node (lf 16174948559) (lf 1107974029086474262) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788374702) (lf 738675003700232212) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 927837191354318991) (lf 756683904920084496) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 2023591) (lf 9298140884738121613342) (lf 2023591) (lf 2023591)) (node (lf 9076770979996205891734) (lf 115459526115402) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827377979451) (lf 91269800181786) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10404224882845128286218) (lf 1144009971319816227) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325179) (lf 9371864826031473524794) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 9395404812) (lf 14832738461) (lf 14832738461)) (node (lf 3227907) (lf 130855172161606) (lf 3227907) (lf 3227907))) (node (node (lf 29140078370853) (lf 7896107262643771342864) (lf 29140078370853) (lf 29140078370853)) (node (lf 972891882211819656) (lf 1107974028146950152) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1621361844068098088) (lf 5682272792713718054926) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309863))) (node (node (node (lf 84671925944459) (lf 3211631) (lf 84671925944459) (lf 84671925944459)) (node (lf 1071961176731410598) (lf 8043699236229295472668) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 117661972979906) (lf 1157516374705487908) (lf 117661972979906) (lf 117661972979906)) (node (lf 2007157) (lf 15570108436) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 837753097467224088) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622745) (lf 9371864816135868874792) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 76974940848136) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663447738) (lf 91270471270436) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 981886983952621706) (lf 1080977167783411747) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564857) (lf 9372062992111659581512) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 84671790792716) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 134155988795496) (lf 3326217) (lf 3326217))) (node (node (lf 1026919682631049348) (lf 9297861658262689251352) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12175256455500821782538) (lf 725162012908371982) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8255299691) (lf 7748371179367729233934) (lf 8255299691) (lf 8255299691)) (lf 3359035))) (node (node (node (lf 95117487743109) (lf 3228023) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702697) (lf 7527046288075924013086) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206611) (lf 1157559255793827878) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982748852) (lf 738672807227195414) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 152834129723415) (lf 954848888546943004) (lf 152834129723415) (lf 152834129723415)) (node (lf 138001528610971) (lf 8043618181331607306286) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357961290) (lf 7305604282303086018568) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549821) (lf 1071946878650236964) (lf 16980549821) (lf 16980549821))) (node (node (lf 990895282853224588) (lf 1144046259834699888) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1728707) (lf 9372026971011221946454) (lf 1728707) (lf 1728707)) (node (lf 1827033) (lf 134149814779916) (lf 1827033) (lf 1827033)) (lf 3293461)) (node (node (lf 89464347826477860678582280) (lf 9371864807339775852568) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 43435743043599) (lf 1157559254183215118) (lf 43435743043599) (lf 43435743043599)) (node (lf 16174915757) (lf 127552879132686) (lf 16174915757) (lf 16174915757)) (lf 3342661)))) (node (node (node (node (lf 40134926016521) (lf 3162451) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 9297870667660967264284) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1071978770998018190) (lf 738678859641421846) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13503584177088541573166) (lf 9076743918260092289038) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 43432789794827) (lf 3506557) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443154597) (lf 9371783745845017919518) (lf 16443154597) (lf 16443154597)) (node (lf 135804250415303) (lf 16510099574) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955257345633878072) (lf 1125982378402594838) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 972878685320454294) (lf 963862685005709347) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12684992669) (lf 7822320306140008218676) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 9224416946743304585224) (lf 6241820701) (lf 6241820701)) (node (lf 1056895) (lf 1071947978161864742) (lf 1056895) (lf 1056895))) (node (node (lf 1318945) (lf 7600833256674315042832) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 10805641224) (lf 4899528713) (lf 4899528713)) (node (lf 1908965) (lf 675618010907705358) (lf 1908965) (lf 1908965)) (lf 3490077))) (node (node (node (lf 900812294652502148) (lf 3539297) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1433647) (lf 8043591149838238384156) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 10335035418) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 891802890870751252) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 927820693310300176) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974287171734) (lf 7379481348182792060968) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5973401685) (lf 141303216980042) (lf 5973401685) (lf 5973401685)) (node (lf 69827243630651) (lf 108861986488346) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 102815008792731) (lf 1116991671687872547) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 8855419042361449857082) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 1044912086343385100) (lf 8523604059) (lf 8523604059)) (node (lf 3318163) (lf 14093533258) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 7600977371862391160848) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874766045320) (lf 9395511308) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 132506789388457) (lf 8559964868217642598414) (lf 132506789388457) (lf 132506789388457)) (lf 3506473))) (node (node (node (lf 24740957921293) (lf 3408241) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 8043735265026314502172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973385299) (lf 17248321572) (lf 5973385299) (lf 5973385299)) (node (lf 1675407239156768852) (lf 16778215444) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7674638256168252850312) (lf 954870333587488792) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622809) (lf 9150539916047970631720) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 9002641686692668473352) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 108862657576996) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069845) (lf 963886881576763476) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548473) (lf 9371927886321861476428) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 9002704739286475030540) (lf 17114587295) (lf 17114587295)) (node (lf 3211535) (lf 135255903092846) (lf 3211535) (lf 3211535))) (node (node (lf 161631296610338) (lf 7895918115857467949080) (lf 161631296610338) (lf 161631296610338)) (node (lf 1679437) (lf 1157516373229092878) (lf 1679437) (lf 1679437)) (node (lf 2056427) (lf 9076536752677232869390) (lf 2056427) (lf 2056427)) (lf 3375425))) (node (node (node (lf 112711552868493) (lf 3342711) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 7600842271570151194654) (lf 11879686289) (lf 11879686289)) (node (lf 134154915848402) (lf 13288874054) (lf 134154915848402) (lf 134154915848402)) (node (lf 2023543) (lf 7305658333195195957270) (lf 2023543) (lf 2023543))) (node (node (lf 152837887868951) (lf 1144000075715076124) (lf 152837887868951) (lf 152837887868951)) (node (lf 4094124085) (lf 9371846805035894243374) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139035) (lf 91268592222216) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243728959) (lf 9224317882944665042980) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 52228882915351) (lf 7379382255796850196496) (lf 52228882915351) (lf 52228882915351)) (node (lf 21743960136) (lf 9372063014101892137072) (lf 21743960136) (lf 21743960136)) (node (lf 1810649) (lf 8560181039900245147660) (lf 1810649) (lf 1810649)) (lf 3277079)) (node (node (lf 92919941079177) (lf 9371927857734559154200) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197523471) (lf 141297310679060) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980222125) (lf 137448483930126) (lf 16980222125) (lf 16980222125)) (lf 3260743))))) (node (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 6420178592157042720796) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858267791) (lf 1318932) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135035764260307116) (lf 9076689875064563744782) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1532085) (lf 7379508364282998194206) (lf 1532085) (lf 1532085)) (node (lf 48934106587159) (lf 2105418) (lf 48934106587159) (lf 48934106587159)) (node (lf 205617131085910) (lf 10066935830) (lf 205617131085910) (lf 205617131085910))) (node (node (lf 1253401) (lf 927828389891694622) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 9150512897748741242926) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967399051474) (lf 9127411720) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578889967) (lf 127554489745446) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 86441664234464075638292494) (lf 7379400270195359711248) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 179226167279687) (lf 10805583946) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105561) (lf 1098955282677579788) (lf 2105561) (lf 2105561)) (lf 3424537))) (node (node (node (lf 84122371432581) (lf 3342675) (lf 84122371432581) (lf 84122371432581)) (node (lf 1351112876781576228) (lf 8043537106642709839900) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 7583965261) (lf 17248206870) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 9076870019049658892302) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515671) (lf 8043708244528061857822) (lf 1515671) (lf 1515671)) (node (lf 135804116164807) (lf 141300532330566) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641107641) (lf 9224443976037650251798) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 32437673631771) (lf 1116987273641295907) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 8855392017465150701620) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 78074720927756) (lf 14832853197) (lf 14832853197)) (node (lf 2105597) (lf 9002956955159259398182) (lf 2105597) (lf 2105597))) (node (node (lf 1319071) (lf 8043564121643404345360) (lf 1319071) (lf 1319071)) (node (lf 114912455614601) (lf 88519813447688) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 891790796242714638) (lf 16443547813) (lf 16443547813)) (lf 3195173))) (node (node (node (lf 5033271307) (lf 3309923) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 8043618171436002656284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 141297579540506) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 945847186716147732) (lf 16175194345) (lf 16175194345))) (node (node (lf 79724190736521) (lf 1143993478645309456) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 7822230227550390878248) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 1108000967859552338) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140443) (lf 134150754304026) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 120407194820747) (lf 1116994970222805027) (lf 120407194820747) (lf 120407194820747)) (node (lf 516145) (lf 9372080998813587701818) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 7305586270103599759372) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 16778215498) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 9371873810140984098832) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060747) (lf 1157552656979132428) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835670185) (lf 84671925010446) (lf 136904835670185) (lf 136904835670185)) (lf 3457325))) (node (node (node (lf 9887797112474236461066) (lf 3539313) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 7583703087) (lf 9371927859933582409756) (lf 7583703087) (lf 7583703087)) (node (lf 5973385237) (lf 11140382753) (lf 5973385237) (lf 5973385237)) (node (lf 139104933028021) (lf 1099009158747635732) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46732801187861) (lf 1134990677302861848) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414197357364871227) (lf 7527055302971760164908) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 67626206978075) (lf 639585918843469832) (lf 67626206978075) (lf 67626206978075)) (node (lf 14020102025499227422780) (lf 134151425392676) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736230924) (lf 1135023662652096547) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 9372026966613175435342) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 9002758782482003574796) (lf 761937) (lf 761937)) (node (lf 3457297) (lf 1099005860212703306) (lf 3457297) (lf 3457297))) (node (node (lf 22542605918217) (lf 7379508360984463310872) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241755149) (lf 78070291898382) (lf 6241755149) (lf 6241755149)) (node (lf 16980467885) (lf 8560036925811680657422) (lf 16980467885) (lf 16980467885)) (lf 3522881)))) (node (node (node (node (lf 9463472261) (lf 3293515) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 7526983236581629083676) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532684431) (lf 141301337702420) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856929839) (lf 1071934784022331406) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7527046286980976582788) (lf 3244411) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64324987297813) (lf 7600896314765679738910) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 15570575464) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783959) (lf 134150485868566) (lf 17114783959) (lf 17114783959))) (node (node (lf 84628054252200188107210772) (lf 1116979577059827742) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 9371900848231422787630) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331868826) (lf 134149546344456) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140204578693311) (lf 137450094542886) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 87421577519247) (lf 6346391609265000529936) (lf 87421577519247) (lf 87421577519247)) (node (lf 113263121064130) (lf 725157614459142152) (lf 113263121064130) (lf 113263121064130)) (node (lf 9445732885817342951584) (lf 9002956940865608237068) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162395))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686309) (lf 9297933718055750565916) (lf 11879686309) (lf 11879686309)) (node (lf 7583965201) (lf 1044923634303172630) (lf 7583965201) (lf 7583965201)) (node (lf 131407411798191) (lf 10066509844) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 783713206245908618) (lf 684626310546522128) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564823) (lf 8043744273325080887326) (lf 1564823) (lf 1564823)) (node (lf 9076798002144061571270) (lf 1157555959406379078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 738675006250450970) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50029859659787) (lf 954870335063883822) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564859) (lf 9372080995515052818484) (lf 1564859) (lf 1564859)) (node (lf 16980353237) (lf 675616911396077580) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 13288161350) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 8043618164838932889616) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 1071945231127920648) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 1098956382188765198) (lf 62129453998121) (lf 62129453998121)) (lf 3162407))) (node (node (node (lf 9597722763) (lf 3260777) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 9371783744745506291740) (lf 105015105872015) (lf 105015105872015)) (node (lf 185823505596499) (lf 1071945232335880218) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175145137) (lf 13288128532) (lf 16175145137) (lf 16175145137))) (node (node (lf 114908697059465) (lf 774702701744513048) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515673) (lf 7822320299542938452008) (lf 1515673) (lf 1515673)) (node (lf 14564384981) (lf 1126035157578367094) (lf 14564384981) (lf 14564384981)) (node (lf 140204578660539) (lf 8781695098869074690074) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 981871590655615114) (lf 1080973874818842696) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1056825) (lf 8855392028460266979400) (lf 1056825) (lf 1056825)) (node (lf 17114587355) (lf 8781325796003048243212) (lf 17114587355) (lf 17114587355)) (node (lf 3178761) (lf 135254024044626) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682631073957) (lf 6862891440528599253016) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 58829174300683) (lf 1125988426924900364) (lf 58829174300683) (lf 58829174300683)) (node (lf 1117020815994978472) (lf 90169483231246) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3457327))) (node (node (node (lf 112709673787531) (lf 3342709) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703081) (lf 7379454321087469649950) (lf 7583703081) (lf 7583703081)) (node (lf 7852433429) (lf 91270270238758) (lf 7852433429) (lf 7852433429)) (node (lf 139104664330421) (lf 8559982887014198624278) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1243039680132513813) (lf 878304192388087836) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 138001394393243) (lf 9372080991117006307372) (lf 138001394393243) (lf 138001394393243)) (node (lf 50033349713947) (lf 82472499068936) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599005) (lf 8781541981979301953572) (lf 16980599005) (lf 16980599005))) (node (node (lf 846764701413228684) (lf 1117024657037197347) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105505) (lf 9150666041026793046100) (lf 2105505) (lf 2105505)) (node (lf 1056849) (lf 115458116829196) (lf 1056849) (lf 1056849)) (lf 3195157)) (node (node (lf 89462576903014139050622984) (lf 7527172385566955733016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 120960239378572) (lf 1157552657113350158) (lf 120960239378572) (lf 120960239378572)) (node (lf 16175112365) (lf 108861181181966) (lf 16175112365) (lf 16175112365)) (lf 3227973)))) (node (node (node (node (lf 1122313) (lf 3490125) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 8043492070646436053020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071971074416623758) (lf 141303753916436) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826438324303) (lf 8560235084195285319694) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 8855274911780210950174) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748167) (lf 16375881844) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 1071939182068842518) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 119309428007049) (lf 900827139132686376) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 9372080992216517935150) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 1098953083654324232) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099197104318) (lf 8781541983078813581350) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140627843104918) (lf 8043492064049366286352) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436416071) (lf 725164211529007112) (lf 5436416071) (lf 5436416071)) (node (lf 1876163) (lf 9224443970540092112908) (lf 1876163) (lf 1876163)) (lf 3391773))) (node (node (node (lf 756688309946753156) (lf 3473761) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11611185293) (lf 7600842270470639566876) (lf 11611185293) (lf 11611185293)) (node (lf 14027448465) (lf 1125988427595989014) (lf 14027448465) (lf 14027448465)) (node (lf 1080995317913600174) (lf 10334978068) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 927837191354310794) (lf 783705503086960656) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 2023575) (lf 9371927861033094037534) (lf 2023575) (lf 2023575)) (node (lf 9076798002144061472918) (lf 127554154201162) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732002907) (lf 747682205505208346) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 10404368998033204142090) (lf 900818886352863267) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564847) (lf 8043708259921224646714) (lf 1564847) (lf 1564847)) (node (lf 16980353181) (lf 891789696731086860) (lf 16980353181) (lf 16980353181)) (node (lf 3252619) (lf 134153707094086) (lf 3252619) (lf 3252619))) (node (node (lf 1315075283132653602) (lf 8043681215233716191248) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1044949476249747592) (lf 1125988426656464904) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621357445551554600) (lf 6051207674188580175886) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3326247))) (node (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 1071953480082833550) (lf 9371864809538799108124) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119860996235458) (lf 11006148641) (lf 119860996235458) (lf 119860996235458)) (node (lf 68727597867093) (lf 15972810772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6493974569610265067656) (lf 900803493189935128) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622837) (lf 8855364989270316662824) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 630578719588712456) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663316666) (lf 7305658340891777351716) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1286173) (lf 1117005965339246627) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 9372081006510169096264) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 693631313395269644) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 135255500439656) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 9371648634557661675544) (lf 1368103) (lf 1368103)) (node (lf 12175328513094859710474) (lf 1157509776159227918) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7449960523) (lf 8560027918612425900046) (lf 7449960523) (lf 7449960523)) (lf 3440955))) (node (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702673) (lf 8043555122140730982430) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854716114) (lf 1125991177113255974) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982617780) (lf 9076536757075279380502) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1252047977422454807) (lf 963856087935901724) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16845856923) (lf 7600959373956556062766) (lf 16845856923) (lf 16845856923)) (node (lf 104576584825608357357895706) (lf 8559982879317617229832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 1107975676206071844) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 1144050653250650147) (lf 1302559) (lf 1302559)) (node (lf 5704884297) (lf 9372081014206750490710) (lf 5704884297) (lf 5704884297)) (node (lf 1827025) (lf 135249326424076) (lf 1827025) (lf 1827025)) (lf 3326229)) (node (node (lf 89464347826477860678565896) (lf 7896134288639582126104) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 52232104534031) (lf 1107974028549603342) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980418765) (lf 130851414065166) (lf 16980418765) (lf 16980418765)) (lf 3162439)))) (node (node (node (node (lf 40134926082057) (lf 3195219) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 9371657643955939688476) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465229) (lf 1157515274254319638) (lf 5436465229) (lf 5436465229)) (node (lf 13503521126143666798638) (lf 8781695092272004923406) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 43433863536651) (lf 3539325) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702591025317) (lf 7600959365160463040542) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 17248993398) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554793) (lf 8781695096670051434518) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7969822190145161576584) (lf 1116985074618007587) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091053) (lf 7896107282434980642868) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 9003083039456151584776) (lf 8389369933) (lf 8389369933)) (node (lf 1056893) (lf 1107976775717699622) (lf 1056893) (lf 1056893))) (node (node (lf 270367) (lf 7822194185559232315408) (lf 270367) (lf 270367)) (node (lf 57729259986953) (lf 9127862280) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 693632409685622798) (lf 16443580645) (lf 16443580645)) (lf 3359007))) (node (node (node (lf 900812294652559497) (lf 3162467) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 61027123585063) (lf 7379535384781250838556) (lf 61027123585063) (lf 61027123585063)) (node (lf 16174948553) (lf 10805788698) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132323209296) (lf 945846087204503572) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 82208726765350394861289480) (lf 927848735286345744) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1515577) (lf 7600842277067709333544) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 134151224066122) (lf 5973401673) (lf 5973401673)) (node (lf 69827243499579) (lf 10335371290) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120407194837147) (lf 1144013269854748707) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 9150566947541339553850) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 1098955282677137420) (lf 6376087583) (lf 6376087583)) (node (lf 3326211) (lf 15570108490) (lf 3326211) (lf 3326211))) (node (node (lf 95119098552453) (lf 7822338300747308433424) (lf 95119098552453) (lf 95119098552453)) (node (lf 50033081294923) (lf 10805673996) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108474212521) (lf 8781325797102559870990) (lf 128108474212521) (lf 128108474212521)) (lf 3522857))) (node (node (node (lf 42333143965709) (lf 3441009) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 8043744272225569259548) (lf 1450033) (lf 1450033)) (node (lf 6241820755) (lf 1157533966891794468) (lf 6241820755) (lf 6241820755)) (node (lf 1675407239156768820) (lf 127550328750100) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7674638256168252833928) (lf 963853888912646168) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 9150666016837537234984) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 9076428662987640897544) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084829) (lf 11006459940) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 33537051025421) (lf 981901280086278228) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548465) (lf 9372026965513663807564) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 9224065668171392303116) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 137454926381166) (lf 3244303) (lf 3244303))) (node (node (lf 11745435815) (lf 8043492068447412797464) (lf 11745435815) (lf 11745435815)) (node (lf 5436448843) (lf 9529729038) (lf 5436448843) (lf 5436448843)) (node (lf 16846282987) (lf 9224110705267177717774) (lf 16846282987) (lf 16846282987)) (lf 3408193))) (node (node (node (lf 95118293049477) (lf 3408249) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 8043564129339985739806) (lf 16174686381) (lf 16174686381)) (node (lf 134155184283858) (lf 17248600134) (lf 134155184283858) (lf 134155184283858)) (node (lf 69827109511255) (lf 7748380190965030502422) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10671562903) (lf 783713199668355102) (lf 10671562903) (lf 10671562903)) (node (lf 4094124077) (lf 7600977388355065577518) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356819) (lf 7305658325498614562824) (lf 138003676356819) (lf 138003676356819)) (node (lf 69826975227999) (lf 9224443983734231646244) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 34636696870927) (lf 7895891089861657165840) (lf 34636696870927) (lf 34636696870927)) (node (lf 21743960140) (lf 9372081028500401651824) (lf 21743960140) (lf 21743960140)) (node (lf 1810641) (lf 9002902897670079692812) (lf 1810641) (lf 1810641)) (lf 3293463)) (node (node (lf 128104447402149) (lf 9372026936926361485336) (lf 128104447402149) (lf 128104447402149)) (node (lf 61029271330831) (lf 141297579147284) (lf 61029271330831) (lf 61029271330831)) (node (lf 1135039063198040268) (lf 891790796511559694) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3293511))))) (node (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 6641539521041959993372) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405666967695) (lf 2105364) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039062795190444) (lf 9224263827654508593166) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1523892) (lf 8043591150937750011934) (lf 1523892) (lf 1523892)) (node (lf 65426915254343) (lf 14093533217) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204444672215) (lf 115458787917846) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 13745439023113) (lf 927848736225869854) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 9371873826633658515502) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867162) (lf 115457848393736) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204578889919) (lf 130853024677926) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 86441664369572614550798358) (lf 7600761199080276983824) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 179226167328839) (lf 134151224172660) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777825) (lf 1125976880844455948) (lf 1777825) (lf 1777825)) (lf 3473689))) (node (node (node (lf 92918464454789) (lf 3424597) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351112876781576204) (lf 6862963500321660567580) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5436448785) (lf 891801246972297238) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735727) (lf 9224443971639603740686) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 2023609) (lf 8855364983772758523934) (lf 2023609) (lf 2023609)) (node (lf 118211661586583) (lf 945864784204152902) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 9076897045045469675542) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50029859676187) (lf 1135001672419213347) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 9150539922645040398388) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 639588117866725388) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 9076743931454231822374) (lf 2105593) (lf 2105593))) (node (node (lf 1319069) (lf 8855220860888101011472) (lf 1319069) (lf 1319069)) (node (lf 128107668906183) (lf 945844441561317384) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 78070291791886) (lf 1908841) (lf 1908841)) (lf 3260709))) (node (node (node (lf 1812062219) (lf 3342691) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 8855274910680699322396) (lf 97318524477583) (lf 97318524477583)) (node (lf 1522266157846528083) (lf 945844442769276954) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16175194321) (lf 1044926379994693652) (lf 16175194321) (lf 16175194321))) (node (node (lf 97316511015053) (lf 702645107102547992) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 7379535391378320605224) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 1099005863232700520) (lf 8120901705) (lf 8120901705)) (node (lf 139105067163867) (lf 135250265948186) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120409073901723) (lf 927851487487967304) (lf 120409073901723) (lf 120409073901723)) (node (lf 499769) (lf 8855365006862502707272) (lf 499769) (lf 499769)) (node (lf 8523603999) (lf 675616914885754892) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 127557442535506) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 9372026932528314974224) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829040082955) (lf 1098955282677243916) (lf 58829040082955) (lf 58829040082955)) (node (lf 1117024664621449416) (lf 8559982882616152113166) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506477))) (node (node (node (lf 9887797121270329483274) (lf 3178869) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288703017) (lf 9372026939125384740892) (lf 3288703017) (lf 3288703017)) (node (lf 7852499029) (lf 11141390374) (lf 7852499029) (lf 7852499029)) (node (lf 136905641205973) (lf 1108019656671526932) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1243022086335823893) (lf 1143997876691820568) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 11585104751533025091610) (lf 8043618180232095678508) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909840411) (lf 8559928836122088685576) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020102025498824769596) (lf 135250937036836) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 103914386186381) (lf 1144030862041055267) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105529) (lf 9372062995410194464846) (lf 2105529) (lf 2105529)) (node (lf 1056861) (lf 9076545758776975998988) (lf 1056861) (lf 1056861)) (node (lf 3490065) (lf 1126027458379579466) (lf 3490065) (lf 3490065))) (node (node (lf 57727112241189) (lf 7822230218754297856024) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052440094493458444) (lf 78073983221774) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15772262573) (lf 8781397854696597929998) (lf 15772262573) (lf 15772262573)) (lf 3547567)))) (node (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 7600770212876601507868) (lf 128104447385737) (lf 128104447385737)) (node (lf 131406606491791) (lf 127554154201108) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826572574799) (lf 1098956382189207566) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171471) (lf 3277179) (lf 1171471) (lf 1171471)) (node (lf 11363464596172608667668) (lf 7822257243650597011486) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 65426781003799) (lf 17248878696) (lf 65426781003799) (lf 65426781003799)) (node (lf 139654621749462) (lf 135249997512726) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 84628054252200188107210760) (lf 1134993975837745182) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 9150666020136072118318) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 135249057988616) (lf 6241869909) (lf 6241869909)) (node (lf 140204310388927) (lf 891803990651093030) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014032031887) (lf 6862900443329807499280) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661167575234) (lf 88519813005320) (lf 117661167575234) (lf 117661167575234)) (node (lf 876579) (lf 9076743917160580661260) (lf 876579) (lf 876579)) (lf 3244315))) (node (node (node (lf 110511187435657) (lf 3375457) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686285) (lf 6862972507520915324956) (lf 11879686285) (lf 11879686285)) (node (lf 14027448525) (lf 1157552657650221078) (lf 14027448525) (lf 14027448525)) (node (lf 140203773255855) (lf 82468338319380) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 927828394321764490) (lf 702640709056036880) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2023615) (lf 8855419026968287068190) (lf 2023615) (lf 2023615)) (node (lf 8191327264458147414166) (lf 1107994370789785670) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 7748371185964799000602) (lf 2056315) (lf 2056315))) (node (node (lf 50031738740763) (lf 1080959575597105187) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 8043681238323460374586) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 693631310173995020) (lf 14832803997) (lf 14832803997)) (node (lf 3195139) (lf 115462009143366) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 7600959357463881646096) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 1098966828892192776) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 1107963581577723918) (lf 66527500509225) (lf 66527500509225)) (lf 3211559))) (node (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 8043681221830785957916) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953392339) (lf 1157559254988521498) (lf 120410953392339) (lf 120410953392339)) (node (lf 16174948529) (lf 606228) (lf 16174948529) (lf 16174948529))) (node (node (lf 114910844559503) (lf 783709901133471768) (lf 114910844559503) (lf 114910844559503)) (node (lf 2039993) (lf 9150485872852442087464) (lf 2039993) (lf 2039993)) (node (lf 14564384969) (lf 630578715964833800) (lf 14564384969) (lf 14564384969)) (node (lf 138004481663163) (lf 9003083049351756234778) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 981886983952629915) (lf 1117002666804314147) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 9150539933640156676168) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 9002686724887965515788) (lf 14967070879) (lf 14967070879)) (node (lf 3211529) (lf 137453047332946) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284316102788) (lf 7379400274593406222360) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 58829979607051) (lf 88520215658510) (lf 58829979607051) (lf 58829979607051)) (node (lf 1117024664621220008) (lf 7305649321597894688782) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391797))) (node (node (node (lf 112711552835723) (lf 3162487) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703057) (lf 8043537107742221467678) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632852) (lf 141298384846886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705544077493) (lf 90170020102166) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 900805692213190684) (lf 1237015) (lf 1237015)) (node (lf 12819325083) (lf 7379508373079091216430) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694811) (lf 675614715862499336) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980598973) (lf 9224263839749136498724) (lf 16980598973) (lf 16980598973))) (node (node (lf 990895282853224602) (lf 1135039055815114787) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9445588753034933305504) (lf 9372026969911710318676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 127552744914956) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227925)) (node (node (lf 89464347826477860678582308) (lf 7822320290746845429784) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695823) (lf 1157555955648282638) (lf 1695823) (lf 1695823)) (node (lf 16980517069) (lf 9530064910) (lf 16980517069) (lf 16980517069)) (lf 3260741)))) (node (node (node (node (lf 22541666230281) (lf 3359055) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560081976655523119240) (lf 8855148809891132719132) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1071978771065200782) (lf 137449758998548) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 61030076637231) (lf 8781596013080202592270) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 43433863553039) (lf 3441021) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 9150422816960100646942) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415315) (lf 17248977012) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 1098960780235718678) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 828750302635278472) (lf 954855485616750627) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058205) (lf 8043618184630142189620) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 8781695088973470040072) (lf 6241820749) (lf 6241820749)) (node (lf 9445881518900173848766) (lf 9076689888258703278118) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140627843104910) (lf 7527028265980833103888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5973286983) (lf 738678858701897736) (lf 5973286983) (lf 5973286983)) (node (lf 1925315) (lf 9076897039547911536652) (lf 1925315) (lf 1925315)) (lf 3440925))) (node (node (node (lf 900803498022609028) (lf 3490145) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12684992653) (lf 8043564128240474112028) (lf 12684992653) (lf 12684992653)) (node (lf 14027432137) (lf 738678859909857306) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788145326) (lf 1125984577425457172) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1187857) (lf 900799095143424016) (lf 1187857) (lf 1187857)) (node (lf 16577454231) (lf 9372026940224896368670) (lf 16577454231) (lf 16577454231)) (node (lf 9076798001593970114710) (lf 141302814277706) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727731871803) (lf 7748380193164053757978) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10404369013426366930954) (lf 918833285130780707) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564831) (lf 7896161328929044070458) (lf 1564831) (lf 1564831)) (node (lf 6376087639) (lf 76970780164108) (lf 6376087639) (lf 6376087639)) (node (lf 3260675) (lf 135253218738246) (lf 3260675) (lf 3260675))) (node (node (lf 1315079681179164706) (lf 9150485859658302554128) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1044953874296258696) (lf 141296639574028) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1621361843598065704) (lf 82472901722126) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424553))) (node (node (node (lf 15944059559947) (lf 3285391) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176731410574) (lf 7896134290838605381660) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 119861130453186) (lf 11007172644) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727597867061) (lf 16375513108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674566190327676371080) (lf 918817891967852568) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416524441) (lf 9150512894450206359592) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 7748263089678137262088) (lf 16711885013) (lf 16711885013)) (node (lf 1135045110511911098) (lf 747687703063347236) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 15944730714125) (lf 1144027563506122787) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564833) (lf 9371873843126332932172) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 7748326142271943819276) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 137454523727976) (lf 3244301) (lf 3244301))) (node (node (lf 1324083581899038754) (lf 6862900447727854010392) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 12175328519691929477130) (lf 738678859104550926) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 8255266891) (lf 8781388847497343172622) (lf 8255266891) (lf 8255266891)) (lf 3473723))) (node (node (node (lf 95118293082253) (lf 3277175) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686383) (lf 6862972508620426952734) (lf 16174686383) (lf 16174686383)) (node (lf 120960776315090) (lf 1157562554328760358) (lf 120960776315090) (lf 120960776315090)) (node (lf 1117027413064843444) (lf 9224110709665224228886) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1252047977422454807) (lf 981891931620196380) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1126004373065261210) (lf 8855337970971087274030) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139091) (lf 6125057697579801018376) (lf 138003542139091) (lf 138003542139091)) (node (lf 2089087) (lf 1125990074983989284) (lf 2089087) (lf 2089087))) (node (node (lf 17044242358287) (lf 1144052856904466556) (lf 17044242358287) (lf 17044242358287)) (node (lf 178126521466952) (lf 9372026973210245202010) (lf 178126521466952) (lf 178126521466952)) (node (lf 2105567) (lf 137448349712396) (lf 2105567) (lf 2105567)) (lf 3162391)) (node (node (lf 97318121824421) (lf 9150539907251877609496) (lf 97318121824421) (lf 97318121824421)) (node (lf 61028197556239) (lf 1157560353694859278) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980418733) (lf 134149948997646) (lf 16980418733) (lf 16980418733)) (lf 3211591)))) (node (node (node (node (lf 1188972293469110281) (lf 3227987) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1417261) (lf 6641584557038233780252) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 10066599958) (lf 7583965263) (lf 7583965263)) (node (lf 13503584176538449985582) (lf 9076842997451894620174) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460773) (lf 8043681222930297585694) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 16778215457) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456473) (lf 9076843001849941131286) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320454280) (lf 1144006672784883747) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091037) (lf 9371864822732938641460) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 9076897037348888281096) (lf 6241755165) (lf 6241755165)) (node (lf 1056889) (lf 1125991174495617062) (lf 1056889) (lf 1056889))) (node (node (lf 270365) (lf 7379481334988652527632) (lf 270365) (lf 270365)) (node (lf 7047028745) (lf 17248092168) (lf 7047028745) (lf 7047028745)) (node (lf 15638241445) (lf 738668406630416398) (lf 15638241445) (lf 15638241445)) (lf 3408159))) (node (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 7527109337371195686940) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399313) (lf 17248239642) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161132323012656) (lf 1044925280483049492) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072140) (lf 954842291477176336) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 8855220874082240544808) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 135250735710282) (lf 8120901719) (lf 8120901719)) (node (lf 13946306041455445885018) (lf 115459056353306) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 102814874558603) (lf 954870335869190202) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325151) (lf 9298140900131284402234) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 1107962482066096140) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 15972810826) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 9371864802941729341456) (lf 125905692598437) (lf 125905692598437)) (node (lf 58829174317131) (lf 17248124940) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905372803273) (lf 9224047654872394416142) (lf 136905372803273) (lf 136905372803273)) (lf 3375405))) (node (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 8855419025868775440412) (lf 3288719405) (lf 3288719405)) (node (lf 7852433491) (lf 1044925284308811812) (lf 7852433491) (lf 7852433491)) (node (lf 1675405039931916340) (lf 1071984262045827092) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 29139004497941) (lf 981868287690563608) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232283) (lf 9372026945722454507560) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 9224002615577585745928) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227619420) (lf 115459727441956) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51129237069837) (lf 1080980466318344227) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548449) (lf 9372062994310682837068) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 90169349013516) (lf 778329) (lf 778329)) (node (lf 3375377) (lf 135256305746036) (lf 3375377) (lf 3375377))) (node (node (lf 11678318759) (lf 6641584554839210524696) (lf 11678318759) (lf 11678318759)) (node (lf 6241755211) (lf 10805690382) (lf 6241755211) (lf 6241755211)) (node (lf 16175161549) (lf 91268994875406) (lf 16175161549) (lf 16175161549)) (lf 3440961))) (node (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879653521) (lf 8855220868584682405918) (lf 11879653521) (lf 11879653521)) (node (lf 134155184308437) (lf 606241) (lf 134155184308437) (lf 134155184308437)) (node (lf 1684415537923154006) (lf 8560036930209727168534) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14429659287) (lf 810734797835231262) (lf 14429659287) (lf 14429659287)) (node (lf 4094124061) (lf 9371864819434403758126) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066907) (lf 8560036922513145774088) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826975227967) (lf 108862791794726) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 52228882915343) (lf 5829873768000938803216) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 9372081032898448162936) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 9076689873965052117004) (lf 2105565) (lf 2105565)) (lf 3326231)) (node (node (lf 97318121824393) (lf 9372080980121890029592) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929465358) (lf 90170758299668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063198040236) (lf 8560181040999756775438) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p34129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6a0e3c5911f4a0f5203bc7270e462d7c3948b5d0e4a180c03b8607038e16847f685c915a616ac64741c780ee1c94394860306d60d844f982390e461c9c5af872516c219545ac860700ee1ca43018b5d0376071c56985fd0b56409464749f38c0e01dc39287290c061c8c3938b5f16ba26fc0dd81c715a616ac2e48cc88c0f1c94391872716be2d8458f8607204526fe3928729208e180a03bc7250e52180c11a89f300ee325c303c7270e4a1684339407780aa1c943948603046a181c00a89f30e462d7438c85890aee0dac1ac8b5b0b4217f441085db1666295403b89bf034609bc21680c31f121d9c12b84170e8e2bfc5ab88630c2618fa5adc7250e52180c11a904493e71c9c3918b5f0e4a2d841b383610ca6195c1508b1e8f2b1e5444a87828c0f1c9c3918b5f0e4a2d844f986570c0e2c7a4f9c7250e52180c11a872306d60d9c5ad821d13e62b4a5adc7250e52180c02a872316ba1c642c4857706d60d642d3859b0bfa20842ed8b3314aa01dc4df81a304de10b432188630e8e1d9c05f808f04ae105c57f809716ad2cce391872516c21c642bf857706c20d640cf852106161b9c44d87470f36058c09082f70a122ccc0948b5a93e71c9439486030e4e1c8c5af8b6116ba1c64162826d0b5627cc03b8a550a420c2c81886e70ad2226432190498e8a217a4f9c7270e462d7c3948b5d0b5609b416287190b0a0db41b389bf085a190c42e874310fe1a6c265811f13e5181e39283670e52180c11a83610ca60a82301c6070b26180a823c36b06c208e2822c36706c20a82821c7290e4e172401985c698c71ca43938cc918c6083c2e74ba397460e645d55041846a17fa81fc59b0b8d40f6006800a8f7b1d243de503b870a0dec81ccf970fe940de137842d018540d6137842d0c8540ce18286e6a0630c2c290869b0dce21f4817c895112540b63d487f1905a1fc2815c1bb054140a63a4878aa04f16842cc4c15982a1a4c60850258b261ca439387250b1217240dd8a9d0c0d408e32b8c96a043171c80fc5a9191d314635b8c50a03b0de43f4c5910fd2222441e501b80920f527cdc5a51f354066028815290431ca439285d90bf91cde001882110ae1cda80bc5890b0a00341dd472b8006008c3a6872aa02b1eb43a6c8890e99076e3d781da9f9f1c9439186d10a062b723dac7b51f9e0e12809c4a707214046028800aa01f0a340dc500d8b821ab2516c2790376084a184c30906020bf45164309944e0c24525439186e20e42805c437076540261ac8577032d04fe09f800aa00f069c0b75003834e14a48015005834e0c44196836ea007152c2c64a9d8a560fb23eec7dd069d29e654e8097012a29e254eca9d01262bd2800c37100153ffe02780829ffb1d2441d4ffb8e8621fa3e0c8950f8120de3a388370add3fe62b98412902b20e440a489f9142227a3bcc88b0ef13bee77d84ed1ded3fde26d86aa9feb207c3c7c8750f1d3fce2ed86049fe317143564fef8bb618027f6c279062a06ec11c4feb83523f842c2836e9fd3166c2cc4fe7862a09e41b741178352045a0c9c1a503253f962ed85989fc7319c635836e9f273e4c3bc4c07980a301c1b7411d8352137408e4fe1835204727efc7f910ea1d723e9c8a10fa53f762ee859887170dc41c54fdb912a1e527ecc34f10be21843f04fd7903e3f5643a888c907f16942cc48179142205a3e8c83f0b21159e3e787d10e821d0c3ee8797069e159c0b24fcb8f621dee42b877a9ee308fc5f04add83aa1ca439287230afe15dc1b5835915ba177436886310c660fbc11d8251081a141c1b98599035e31f42d1859b191e3dc41cc8fca9f933f241c147fd905a1ff27e9c7270b0a15fc329847f08da2d3a39fc73f0f693f463da83871f9f1cfc3ff475b91161d6a7e6c1af0e521c9c2e385c9072607847e5c38303ae3f263fe882d0f653f1e39b80029f8b122c7e1c387089a3f063fb8f9391162072404c87510112b7639287231f262b743684fbf86fa1cb63f4872d1f7b1cac00147ab8e7e1eaa56ec57f0aee2b742834fbb9f2e206a7c5c0031f1606e27dcc78d0ed722243b541378086055c09b4fb3835e3eca411c82d1045210e42185909f6f1644225884390863ed642b88208f5f16443d7888b107d3ece11f81da95bb3e4c56e4fb183ce07627d7c0e318253eb62c2857f08fd3eae0ab80ec9f53210c2c84fa791121e8a3aac8890ea93e967bb88088e6721d43994fa3818a3e8602680b09f3f17546424f9b8e4e1c9414d867295c33e6c1ec4add86e6166456e8c92901b20b44064add83aa0d641b582530b1216142bb83670b42168c2cd821515ba3e5420883b1190a3dc46478c7d07e20e645654add9ee20d9c1b581d5042a327456e8c970d26323a56ec7290e4e1c8c5708add0c222b0239ac3d710121cd47cec73300053e6e7be88089f333dfc4034f9791121fa27cac7270e46129434747318e621eba7c9cc851f2630fa39dc591108a1ce639d873900053e4e02585d11f2306bc2c888450e761ce40d780029f1f06dc7c6c0031f171e8c444872a9f1300342cb8f87809a002a7c2c3871f071fdc398c7310e5f1cbc0014f81907e3dfe44587f69efb1cd4420c8410b213dee34782b5095d3de625384569eef21d44204f7591161eba7b9c1af18d53dc664781e718b53dbe0d781da9edb16242c283890761) (ReplayFast.packedGroup 6 0x3de20c2c5a10bfd05867ec8642817704a40928ab480ef0d841b58f9b047101b639487230afe0db41b0806d00ee05cc533407780da1c8c394858906da0dac1b3836106b202ec077816101ba3fac4e389fd030a01dc02e8b8b020e2eda0c2c58900da418a0b0c06d0b1215fc0b083ed00ed058603683db02c23e6c4df41618e461ca400a8185017603bc39287230e522df418585210e4e2dec38c85850afe15dc1b6836706b2195426181610242065455b812716ee142428386af08861b8c44b8743104e11bc07084be82c31c8c393872916f61c945be80bb01de0c2c290858506da0d9c25f84c3033e0b1c07081110f2a058225fc11b13f9061e227847681771ca4391872516fa1c9c5bd830b01761d0444985210e321b9c32a8b6f0ca63eb20c2cfad16dd02ee3918729033e01b43938b7b0e3216242c2857f06da0dac3c1887d017627f426582c7021e043400a80e101ba2dbc4e3801916a20eec23f86530b4e1a6a05dc58506da0d9c08d806d0e461c9c3948b7b0b120db41b580ff16e612fc0c389c701ba0614016802f0b9e2f1460881570175061e391872901fe2dcc41887230e4e1ca45bd84bf0e4a2df4290819f00da1c6407e8ab70a8615bc213906500ed0616016802f15a102ee418879f0e4a1c8c3948b7d0a42067c03687190b120db41b580fd156e150c2b78185011e02ec06c89c680db1c94391872916fa1c9c5bd8055030e27f40d084cb058e01b45958adf17f215fc1b6836102de1c8c39487cf12e62cca588c1a10a42037c82d4adf8e521c8c0c389fd16222adc0368b2b0f9e25cc2bf836d06c2002c026804f17b6037c5fe817717a101b63e787230e522c4455b806d0e4e2dec0c389fd058e132c02a872516fa25cc2c2857f0aee0db41b08c4105662d947cd800b009a013c56f816f14ce14841858c3901c22dbc60c80ef01e22dcc258844f050a2ddc36a8b43024e314260cc7230e520d842bf836d0f9e25cc036800b009e05bc5338b11156e0ac41428c19024a2d0a5b2c7cf0e461ca44b98c4500161c8c3948b11156e15fc1b68361009a013c5f9816f189e05dc5338b651861311639187290e4a2df43938b7b0b0a15fc32a847f16dd305660a8c1295bf1ca4391858906da0dac1b38015043a036c56f8017138d3106036836706c2295415086530b4e1f3c39187270e522dec0c389fd058e132c3928b7d12e61c642bf836d06c2002c027816f2062299a3dcc8610f7130e60d0905295d70d3c08787df0f0b22043c247cf8e461c9c3948b7b030e27f400887cf0ca60b1c265871906d600341b38c41043a169c34d887f0e861f7c2ce8aeb16b11f3e39287230e522df43938b7b0b0a15fc1b383610f9d2c463ce87230e5225cc0058011030e27f43928b7d0e4e2dec2c2857f06ce0d843e78c391f36194c39187270e522dec0c389fd058e132c38c836b06ce0034620821d0b4e1a6c43f87430fbe2bae03687230e4e1ca45bd818713fa0b1c0d0872516fa1c6414281dd16862c441808321069e098c12f89c700e62baa620c00d030e1ca43939025202e16742e44c399f361e740c387290e4625cc393872506d60d9c339859d0016003480b821d20492fe6533852101be416c3ca810c97ab1f7c1a7479d86da0134655406d8e521c8c4b98bd500161ca4392872306da0dac1ac804d009e1e74128900916222adc04989c700da01ac3014bdb82de299a5eac7230e52061c4fe872516fa1c9c5bd85850afe0dac1b38361002200341099025202e17242ce87cf88fe0a845b78faf16551e7639287230e522df42bf857706c20d64026804f17b62b7417b850917f22d0c35b8b768e97068408880c30e8f1e14440876288f3167c2e34187a0d2419c07780550e521c8c4b9857f0aee0db41b5836706c20d64005804d009e1f3c8048a67156e11e407f8b730a86061c0938b770a122b741588fe2830f1c94391872916fa0c2c290819f0e320d841ac81630f261e6c3a587470f3a226c0c386e306461abc17b8b4296cb1c8c394836d20122adc2bf8577189e049c5bb850915ba0ac463944798e461ca41b69009156e1c945be89730e4e2dec2c2857f0aee194c32a865716de2cac23c8b6508ae0ac4142850916862b740928c3896cb1c8c394836d20122adc2c48577089e129c5bb8413024e2d945ea8c4507e63102834c58506da0d9c006811e8f9f15fc1b683610f9d419e1b683670b0a046a832c58920c715fc1f6506190721e2282fcc7d0732323a823c5ad208d41763948723049e18ca82dc30b02c940ce32b9032a09b0b0434d4ad18e521c8c56885a920992b46394872315a22d4282cc56f20af1e1444088328e8b1d143b2505591421e72829c1110f2a0592438c88b10e141460fd904aa09f16943394cab809e40225d1cba3073e32aa826c5af15bd412e2d281d095a316ac568504780362eaa822c7250e461c9c5bf872916fa16242c283bb16aa16a400c8baa99570e6c65550258e521c9c2e7872316f627f456f8b510b5e00745d550238e521c9c2c485850766171a7d7c6571f5d3e961be902d036d2d7e3948727040a17223a4c7490ed12d760bb8bec96b73e042c84b598e4e1c943394b33809e002a3e7c04f02dd0a463a087cf05212c7e2c4836d06d600c406e4aff8e4e1ca42e44ad391061a6a52ac59f0e521c9c0fe85c893e720f42c84607897e)) (q (ReplayFast.packedGroup 6 0x117c7ca8c0c84db00ac392872312ee0db42c2857f0aee0d9c08f89ff0ad200441368b911826005c571869714aa300423f8b7108be30340058455009e2b74284469780561c94391872716fe0dac1b38c150566086a136c7250e460db41b38585023e27fc015857f04da1a5a3c4c7230e4a0db41b38585023e27fc015801917620b045c845698e461c941b683670b0a047c4ff802b0afe0d840b985690d2f1e24534402f8e461c942c4836b06da00bc06d89c90e521c9c2c283b30d2e2d5423c8ba28d2f1e6c2cd90228ad32edc5c880b917a109b6392872312ee0db42bf8361104d00be39287230e4e2dfc03685890b0a00bc2d385a907622d520c1c02b0e4a1c8c3938b7f05663052017c7250e461c9c5bf818312e6060c1368697005e1c8c392878b10be2184441872716fe1c642b48ae30066083c4ff84cb08d61a6a3c5c06d0e32190a2b4c1e100f71ca4393859b0b9101e6070851b187100be00a802b0e4a1c8c3938b7f00da0db42c485850afe0dac2b48565085a10944e48b6101b200c4017807b00f2015457189ff15da29a4162830718721e26070879c8d2f060c31ec5890b0a0ec2233cc1105420a34596426d80da1c94391826d04de2b8c01889c8830700ac0c18cc918220b0601587250e4616142bf846d0f39060e3918725030627fc3938b7f16aa131c036842900561ca438c836706c2173c102820f005a0a844e48b2d04de0b0423386090c82217c430846b15a5119e2c4857706d60d6434b4183830603bc39287230e4e2dfc5aa84c7002a1ca438c81a1058e043c3c48839110a1a6c23385cf041e11ae01587250e461c9c5bf85850afe0d9c1b082a108fe2cb432c8b7088cf1c94391872716fe1c641638b55098e00540c180ef0342043c3c4883900da10a43c587e710060e8441d88630b1215dc5f684670ade0fe45b484190c1218f2233c7250e462d5400a872716fe131c07781a1058e043c38c87891072221434d802b0b0a15fc233879c83071c943918b55002a00ac1b6857706b2066455c906713fe11ac6648bed030630ba235c7230e4a419c4ff8b55002a1ca439385cf041e1f3c3928723005616142bf836706c20a84596846b1826038c3ce47cf8e461c9483389ff0aee0d641b6819915722d5400a802b18c630740c18bd888d71c94391857706b20db40cc8ab9051a2fec5e881838306067439287230e4e2dfc263806d0b5210a401587190b0a15fc2bb82c701e22dd425a867b0d3221fc4428881107220cc3c4856f022211ac3cec47f16e11a5e20c82590e4a1c8c5b4806d162a184c392872316d21ca458a8637012e2fba303c863083f20e43b3426584de10b405f40718332060c55c402b8056169c2d086530e4a1c8c3938b7f0e521c64038841f04ca27fc16384cb0d3621fc440885d0c0e2c7c2e446078b4e01b439287230e3240d44e44265805609942d09042883f00ac13285a10e4a1c8c20f904313fd107e02a8265002a00ac2d386530e4a1c8c3938b7f00da1c640d082c709961a6c43f88810ec6107c81b89c8883f1c9c132802b00e2168439480310b9105be391872513fe25dc1b685850afe0d84599816f14d203845b88477094e002c3ce810284cb107c39287230e4e2dfc329836d06ce161408f89ff058e00ac2d3871909961a6c43f88810fbe06842d0806d06d601dc57f801116b2084c14281dd168a2c541328321069e0bfc17e8a6900fa2bb220fc0710e4a1c8c3938b7f0ca60db41b38585023e27fc163802b0b4e1c64265869b10fe220441981a10b4225dc036857f06c2181c03b869707122da420f867108ee113c5bc800b0a72013c2b7816f0a2a29a234bc60700ee1c8c39285850b4225dc39385890afe15dc1c886710b3211dc0058457009e013428485dd082d181e03882438b0a16241d940718e4e00ac2d087290b8d00ae39287230e4e2dfc4bb806d06da16142bf836706c200ac0b78173009e090c08f89ff0c0e2d542d48bab00322724038800a8c0f161412185890775090e1b0857f06da00ac0b9816f009e1c943918977207900ae391872511262cb43938b7f12ee01b41b685890b0a0dac1b3802b023e0eec4ff8b55208a16a44e48bab00ee036c00e804d15c608740e0800a80571c8c3928a69033e194c3938b7f12ee01b438c836706b2005430382c709961f3c2d485ab16aa2b8c015803100ee272402a826f085a030c3af87670eca228441c88610f9622143c38697021e19ec077800b0f3a2ae40788b751eda0aec0ee8b6903aa2c5404a83270c26090a3e7c7250e461c9c5bf860709960b1c00a8a69033e194c4bb87190d36221441c8789021e01dc006800b0e4a1c8c3ce804f009a2ae45ae8c4a8c0f0054392872314d2067c329872716fe01b438c836d0b1216141b389ff023626fc1d8802f006601dc4e48ae300aa09bc21685ab058a030c3e78767094e20e45ba88850c0d26fe39187250e4e2dfc43e806c8f9f1c9439185850afe11dc3e78b7092e70b141638ae3006627fa449c5a105122d6243ed01f16a9209e599816e8f9f30442308cc28f3f16742cc479b80da1c9439185890b0a0dac1b3821d07722b8c8238b548f07148482d87830dcd1e56253810280ef01dc394872520ca180a3c1c89b0e8720e43cd474186e212fe2ed9026817702ec5328a4d025e287205dc0bb1536049c5a0446f86e2) (ReplayFast.packedGroup 6 0x1d4e3ec87528efb20b43be4773905a1dca3a8c82d0ea1206643088189027218440947cd90c21f323e2c8610f8920ae44a882a902322544084829914220a2422c85710d11e4642b87908ee3215c3b8475790ea1d5a41dc88b10951d3e445874e906b22244334831911221222c8c8450b2115be41d856e905f20d42b747e3906215ba3f0c82f0add0d3e3f1834e8e7b1f841a740038e7a000a0c4c19d031103060d180c083b306bc0ec41d7835e075a0c5c19d0315131e2a584c68ad31c8c2b444698e4a11a255dc7271fed19060d5864088d706ac235402f835200ba132c1a304c92ae63909034956f003c8284a9d835a403a516c4d5201522061688a2c907b10dc54e40dd8356037206bc1ab01ad03560d580d481b706ac06d40d9835603620b6c1a702d905c60d38170833306940cc4195834a0652328c7290ca1114e1b9845288a30dcc228438f86e20e3a1c6c371071911561b9845488af0dcc22b411f8352047a08cc1a90231046e0d4811a8d5b1c9c35647178e461c5a355c7270d551aa639386a88d4f1c9c3534197834a065a38ac7230e291c4e39187128e231c8c38846f58e4a1bd21dbc1ab076d0db60d4836c8fbf0d3c3ef87b791021eda3f2c34f0ade3ff43f247a38b221e8c41e47db8fb60d3a554c34f0fce1f92553c18d015d2a06206839094ff0134062808694d3063480c4a4d835e3ec2419c051106521562458a4c883716447bb8854882b08fc77f425b883615d420a425584aa0d5412d479d81261e72533cb5f2045187e2e9861e8f9722843e54a659efe1e920c1c1af030529362758fc2943b1c9c39185850aee3dea42fc85f07e22fa243fc5d30df221fa4ffc5d30bae32ea4fec00d166527267c18382938f124c1c349c59552024c4e24733808e1cca4e1cfcf18d526fe3498682908f1ca442389bf0b5e16ac5a349bf8e521c9c5b185ad169126ee339847e935f0e1c4d4c6830ff621de42b8876837306b40dc488f90ae223a4d3c9a9012a2a0242ec72710b9211e3948727108d217e4d789a71959217642e885f158216a455d49af87ee0fec65249a787e632ea3fbc88b0fee0e0a4d2c1ad1f4926861c3861d11261fe24bbcfd11edd1d9639487230ec925ce7e48f6e912721d442a47a391121e8c0da488d9eea1faa43fc6c31efa223242ec7290e4e21720edc1af03b521f65b38b050c222d8a42fc5ab0b5a2be242ecb0f157e16bc57b484390861132429c7af03b1211e56a8ad70b522b2a30fc6f90c3d20ce0c680b4904f222c4294803908e16423e7c60f134e025453f47b58c32184c036479d8c22270a3cdc9a11376027c4c9478b8f12265404f89a48f13025404b8a7c8ed31ca43918aa9154e184453d47678b223e041c1476595ea2d2c3088b468ebb29e44d7473382ee028c00187330eb91c660cf80e10586044234bc01904d2016c3a5466b8cd61662320c27b01b115a62a68716876f110414180da876b0ed42c183b6898f10bc20944c3886e14942c644798e421902235c43f01b111a6336852d0de9119e39282d50cca1aa20b9c1a702e510a61b782930471109618586e486db03fc166802e8583133c2a884310b1905960cf830700b60592136c2c7099615bc82b810c805f134c08d402b84da1c8c392802b005e0134160402b801a0044015426d8afe16241f6826c858325dc005426d80da1c8c3928b61084a09b43938b7f0e520dac1b086030472168c1b689c9058200c4107887c85831c94391872716fe01b43948ae30b9216ac160436d84da0054017808f0e4a1c8c3938b7f00da1c641b6857f06c2068c13780c10ece1d9441c886110c61e1c81a85a90b562d5457180331fda27fc59682c70996044406f817314d109b639287230e4e2dfc03685890b0a41945b0826d07762d542d482c1996e0f845e2426d8b4e1c8c392906516c216241b5836d01ba27240d1802f011e01b438c903510c620e43b3826507c232120c1c7b503b101c611c83ed0c0500be038802f04da060c1d5802b80561c94391836d0b0a15fc1b383610542047c235847f165a27fc1608c12830709b4038802b0e4a1c8c3938b7f00da16142bf836b06ce0d841508429165a16ac571821d042a00cc0c1847f13fe0b060718b7084db09b416044298056332463087250e460d9c1b08466858301b4392872316aa10a43938b7f098e00bc1bf85a90742200441c888500e200ac38c836706c20a84235904d165909b6392872316aa0db42c4836b002a036c3c489c882df2fcc5f6869317ed01c60d8802f00561c94391872716fe01b4394836d0b120dac03889c901b605bc5aa85a918c611e4160416f80561c94391872716fe01b41d5803105822b8c2d58cc880e300bc01587250e461c9c5bf806d06da16142bf836104da003c038817314d205bc1d5847f05822dc46648c13179603942d5805b165a2b8c0dd8aec82df1c94391826d002a01b4216802f06fe1c9c5bf871916aa16a426383a1100220e4431903480e30054036842d04de068c017837f0e4a1c8c3938b7f00aa030c3b487650fce218441d88030f0e01c45aa85a9098e0e82038c015005e00ac39287230e4e2dfc036871906da16142bf857706b20eac23f8b71098615a41608bf3199216ac2348ae30ade00cc4ff816f058e01c408742c18e4a1c8c3938b7f005616142bf847f16e20b042b4cc13182a))) (q (q (ReplayFast.packedGroup 6 0x176c36886d3138a01c442e824306e2411439485890afe15dc1b5836706b2077c2cc859b0b4208740068b330a0e3e54158828500160654026841710fa0e341c8816f006600c422787b50f9e30543b4879d13c62c040718af0805700ac65149c58056090c1b885a320d1269e2d1859880574114649904513fe1abc12187270e4600ac7ca90668057416c015406d8b120dac0368071001e0372036c7290e4a01b23dac7230f6a269c58347b58e461ed44e24b6b805203724b3d02f0fc501b603980750c0500ae82289ff04861c9c3918c8500563e5434782b3191612047b9906280573274036904513fe1ca439387250056325c2d086711f36116462d81ad1f52164443b87f10d020dec1c9902080573274642904513fe1abc12187290e4e194c6648c8f0b36171c7d6802b191613ac5b5402b88a6115401587230902113c1c4868510fa21dc32a89671f512dae32987230b0a15fc2bb8505191611d422f8b6aa0d316642ed8ca295f7312c2db487d95f61ca4393872310f9419e34782b3090232146518f731f523ed4645906589d61132831c4eb1085332664e87270e461a4c37c8cc38d0225d4586c8771f512c2e661845f19912c063948723161a2c2c3078b009ee30dac1b3836106b23dc47f1505b8df2327282bc60b0b2141360da8bbf8eca1e92589c83b0b6d090e822824319251d967ba81d884871d942cd87290e4e171c1c98c850486295463e83f10baa1d9a424c3d50fef1fdc403476798b606b43b342438eca166c39487270b8e090c64283931ee62c4c63e8383177e1ffc022800284871c9c39487650b3617242e38589208a15dc2088243041e3e8c8268f71109231f2826d04d0eca166c53348498e4e1ca42e4836b06ce07547e682131f462122451d04911452c4e1f88c7c961f07ec0ef4afb8f6a1ca43938723161e183c589476590ba16142c483b1208a15dc208876495ef168c2fe485da08a324a038c7290e4a16242bf836b06c201c23b2d05f0ec9211e42e87b5108d1d9639487230eca1ed457b860f15f5414e1cc8bdaa0a340e41c14bdb87062f6c3fa504d86d60d9c1b083591fc5411e1cc901ca08b1ca439185d90c65410e2ec8630a06f18bc38b5035859e1aaa819c00501b2035c13f803aa063148c284502589aa13341c550238a0611522d9c6930b65407e1c985caa01f02d4057827501b940361f883d4a013122c1c34ffd8aae1042617c393071d30b66178c2d06dd3fde81787dc9fe3123c2244feb88b2138c22a4fe789023f6622c84529fa311642284fc98a06115a7e0cfaf1a523ec61b98b329f5f0dcc8084fa5862a09c41b74f818db619727bec6930b6d3dee33686d68cbb1a4c32e4f7983c2075a725c45f1c953dde14b8b489edb136408d4e4190ee1ec267ac39b19e933ce2458384997710cc1c64cb783fa077a656c80907ad32ae168821a98e72be443a4c6b84fa073a631c29d209531860088f8698a3167c10783ab0b95313e2248c4b872612041c74c45901a21e2620c28d1a6130c62539013071e10c41c78457074e2fb2046cf9d17a220245684089811a00140444c1d88aa114c24a8bec98331b5c36983390ad1304e0ee85ce9823143c1be4c0d859e1aa2600c40307460e325fec37917f740b40da4bf987320de2243c397090e0e125fbc3a3074e2fb422b8455093e11cc2c64bf383d20762568c39315a12fbe271848108ad2fb627b84fd0b192fa6063808297b73e5c1bc4bd987260e325e8c72d06f12f2e1f98bc58ffa0e1a5dbc16702952ec63fe8384975709245d1c20103bd2e460a681a702d216323acc4630891019e1bc80670eb21fca5c5c2c70fc92d6e5ad8b7f87e20e1a5bec4e307b12dee7cc83d8957f2afc43c4819903220ba5bccb5b07092dde2e585c705b22dd626886a896e70e641c24b71818a00e25b7c39d07092da61cf8cf296cf07ec0e54b658d26197a5b1cabf0b212d8655b81fb053e077c19a836e96bf0e145aecfc108912d660838b5581f21dec7e34b5180a22d2e0c680ac96930bac1434b4585da2d125a3c43b01b52d16179836e968714d418f817296830924596c1f703bd2cae19b8198963f0fcc7c24b1587360e12568cad107192c162308e4095ff07840da4af989020fbc1c84af590461ea2576c24f03bd1bae37586d695c7118444a4adf83c208ec0ef4add90e21a0a56bc5dd06e220fa56ac45f0891229641b88a495a70a6c560488b86e2222a568c3ef07a92b2e018808495830bd41434abf90461122450c72f1efe0e1244ac4491f760df2445c0111665222637b867e90eb13b42264869901a0f62433c3f3070d218631f885fa09220ba42bc685089a1bdc27186d888530c54214469788561a5a3e7c6190f9d09b60d0826c8f07067c3c1484b8e3a40c22b3c19f0acd2126304885e80f3131403c4719898a1c62212c71d084920e638f9032905b1c9c806480185a23f9a3f3c7271fe11a6e38f869a8d331c7c34c4163833e058a380c71b0e011c0e38d8702817b068c05e46e18e3a1b820dac1ad036906de0d681b68187068c06140bf834602fa321c7210c8504460d08110821b0684086410b8342042a087c1a1021d1b8e38e86e28dcf1c7437346df8e3a1b7a372c71d0dc918fe390863e8f931f9c3e447d9907220023d0c8390f41000e3ec80028eff1f643bf47758fb21dd23acc7d90eb1) (ReplayFast.packedGroup 6 0x5dc5de804d17bd23a60bb815711d13f460d78c669f9f0d941af836906ae06a40d681af1fc6301c62b8fa517363f3c5de80110562002c610810711513f3e0d3805506d206bc1ab836506be3f8c0d68c571f4a2e6c60381ab0b1616040d482b11842041c45688c700ba0fb446b4fa5835606a40078fa49f9b041c7d6c0b911593e960fd803493b7276c1be49f587b60df24edcfbb089525f60d581a5035227d44be809513b53e7e2ff8601063214c437a4f9b9f2a10cc328841104b60a0c2ac80ac9f2b10cc31482770ca13dce3fe884e9ee303ec1c38cc98efe1ffa661c7050d1d32c6198854f028e0652652c5d709e20f62651c631014e18ca64ec2cf17ee1ab264bc68b1819324e26886aa991f133422784b0991717743cf4c85862a0c3c14344a98952114a3f3c2d90fcd31f63e0822698df154c6374c77816602c42aa8101066e01440ca4c6f86721a343894c5d89be0b6c08f4c5b850603725a9c1e90b6e2d4c0ec4c5389be046a61fc5bd0b312b162f685e10b31287e006817293bf277c56280e1143d30c62cf81cc984b16542e44c1d8c8a305419e8630982b191431a4bfb8a4a14ac22a475b8c8a1802051c75b0ef2028c57c80fa97ef176c7f4402b80563e925f6c02b17ed2f860158c3096c300ac5b04b9180562e425ecc02b18392e7e0158bec968b00ac5a244c38056130a160c02b058110a60158428969b00ac801480180562002599c02b20091636015858c86df00ac1b7472d8e5a0dea3d1c7a31565292e0938a4a961b1fc44354b0b8cc2112c578c82310d52a6e57a844a94ff0dec81681b694eb0cac3814a7188be22523f4c7e906f9294e5298aa3024a2cc2533c503029929565018a75025229c250ec0c5006d27fe1e2873a93871d143cc4853835a1cea3f4c1ad0fd1210e0d78852904307a40eb47f786021f923d7c051154d1e8e59f812514c51e7680380888ecf003453f47299f4e06da393c4ed08951c9602583d88837106c30f472387260dea038cb0d00e119fe5fd837a8b1306bc3d78fb28b0b123c421457f8d622a6a2bbc3f30fee406a1b5c45906f50d9e1b88fdc86c319ec3804359801e07ec01d40a9801e1d9a03bc00d1f6101c637c867e805732140158ca30bae1c9c3ce8071081a2f8402485d907de0dc4394872506d60d9c1b083590b32269c2d08c5b192e06b440181c70f560f6c301821f153a301a015c72700ee0e4c015838f0f3a01c42068be1015217641f7837104761c94391857f0aee2bc44ff87a318b600340d686d1166630fc2838733094e3092054c585191d01c6015872700ee1e742c48577082e02a41b8858500162084038800d0f46323a410c585001e323c03b87a3873e2e7a3cecbd900ed1d9e0fd81ce8e4f161482f80768b0b01dc1c987290e4e40fa23ac28d036d01de03b8c8f005608ec39487270e4a16242c2836b06b2166c2e485c703c211d453383b304a6083c2ec8b0b104217fc1f783db043e2ff46298fcd18b911d63b383db08ea29542cd87290e4e17240f087250f3a17442ff821f0f451e763b383db08ea29543ce8c5a8f472ff462d47678e4e1ca42cd85c908ea29540f087250c0617f410f85d118b606b43d1416f8b562d3203bca1d00ee00ac11d836b06b205bc60a82b31386094c23a83731616269c1f78767194a25cc63747678bae1d9c63e416f86d60d9c1b08359056605bc4e14af195e227fa60ac02b04761c9c391836b06b20acc1298c7708ea1a3c5858cb109022c1e1f78976943b01dc015836b06b21764159825293870acc23a8a1c80ef1c94391857f0aee2c1c22180770bb6270a5a9c73f10a101de03b8ca2960f01dc5838ca296171ca43919042960f322c2ed8c851602327464b86930bb60dcc391872506c20d64368850313fe138c4d38fcf005608ec394836b06ce316c61f8fe3035a012c5838c930c6241741f78be10e660ac46124b078b4e00ac393872306d60d643048f9f04ae21043e8804d101220ec00583d90b62405c3078b5296030dcc81349c38da61b4417a85068c7b17642cc447580561ca4391836b06b2094c12885d9081a18c203bc9c30b4e00ac1b58359193a11d464b8b0104ae18f41b88077202e3e1a580c5a70b1216141d88af78b421f3e2ec824288eb32142eb802b0e521c8c2c485770d262bdc37c8c930bb218c41f787cf049e104c5f083710712012458081ad08e92c0664285d710823ea4404884507b2138c35884eb0cb63f4464547cf87de0dac1ac82511ee610342c887cf18f92bde34987270e46330a578c7290e4a168c82049ff8e521c942c4857f07da2bdc03847b58f6a180a4e1c9c3190a325c2eb85a10e4e1c947cd867118b611644e2c1ad0065270e64e869306d60d9c1b083591fa6301a451c8a30c7d21f65ae838690bb1a4c33f484788fe114a3e7c7fd07051ed610f81b48f3b06b480e476987b60de223ac9a718b5090e1b8859880f7117c5b1406d98960dea019c7e906f500ae1218371208a16242c2857f0aee0dac1b3885d138a00ac2ed80330ed21e74109807b077616642d0847500da105c7b8884716162c02036c9c504861c8c392802b0bb61b4c368857f0aee1da4283814700e2013c1b880ad00da2cca3cec7230e4a00ac2ed86d10afe15dc3b48507138a01c4121837113f91da6019802b0bb6270a0b7cfcf1fc500ce39187250056)) (q (ReplayFast.packedGroup 6 0x19a43564cb9808e000a626c1af000531261c78431072119063208435088218da623c5db0db130de2ed86e90dad30ce41d87a4985b10cc3284bd78ab61c4a5cac45f16c92bbe14d8678958f0b241434a6d865a074c801904a94cf012c1f88b7f1f323292511c379077e0e0a4f8c461089527be252839093db1dc43d349e9801a3e1a4f2c5d709d6112c7eb86c08f2b16042bc87950886141c282803f034e06944f0c2f5029527663828630939f0a6c82549c3807a00dc00782149373162c2c38055001a0eec5c6839f012126de0598bde9367122c2468c32936306ac0d280ae93570e4c01b498583ca2ff23cac7950fa732040248bde8f2b1e540d581a5034e0da41ab803f0312021405680af04760fbc4c2840d04a6146c09081a5034e000401f8c89190232443c98a671942106c3e949858312003402a897b8b0e162c1d9816301211e562c381ab034a162c01f84e307b602bc28d818900aa1e542068c8918f63ec400683b317360e6c04847d38566326a3cac1ab007e069405785790b161044056835706d2094c28d81a700021e546598cb914ce052c66082dd10fe0acc65f4795835600fc0d28121015e0fbc0d38001191232443c98a6707a2052c650880505ba3e5c1be887f08b2326c25284528f2706940d385d70baa332c5338c4c8cdf06940d487948a3732040258c3c85cf1a743394189977a061e0228c8082c731ec1cd8b9a8123161c0d581a5034e16040d48005177a00440068091130a25ec4c88c0501c2037c4d889ab08fe19a4336866f0ca626dc4dc82c709960c2c2908189030e05344da812702c62e5461b879721823fec0f5869a831306ac0d28991035225ec0d3898506ca0d7c1b48357020626cc0788c1b172643040f081eb0b9a30b2091c78517a902466028bbd0022315c5de800d173606a40d28a2313b2069c4e78bbd13ca048c04880050312052c536837b0fd61fcc3a78775004603ac13583030366278403f89ed0a3e109c0b189c3017d06260d481a5144627640d389cf177a27940918091000e161c2c0818905ce27bc1bd847f0fd61fcc3a78775004603ac0f081eb036631244f0859d0b3217842e542e78352288c0d38a6d139d06260d481a513b2069c4e789e906460bfc56384590a3611840b18c470f26114c82a87d303120b9c2a386af18de27c2563c37b0fe61dd40758a8585120a1a4f2c1a9034a27640d389cf002200144f2814b13d2049461b88c9158e2a124f2c1a9034e273c46489e5158f039439649e583522792542c8c91f7a3e9c0d581a717a206e41ed821f011129b607289e5850a2792511c005177a00440068a23002e2e6a518c21f0371288e5368365034e0da48608a23042607740d381a5141606ac0568a3101262e3408382b117a529b61b281ab034a069c1b48b97002e29b45058a23042607740568ac7146129b60d28b97020e306c00b836503560da406f8a6d15862a1410981dd015a2bbc563c09317ad29b60d28365034e0da415882850426052c5638a6d024a30da861cf971f4e0dec07181b6a183038406f8a7e830f161c2c08186a17f0e7c1cc8ba0a17b0bac3694943886a250a85dc46d21170e7c349837b211616da85cc011046a074a85bc4ef089942d6174836ea16701440c68a692163052c857c52902e542b61d5838ca15700d401d843f0c81019e1f08066a1530b242d181d0a01b0fec1cc83828e8f1754806447984de10b423c44b7858e132c0878747018112ce25b85730965429e1b983710aa2104c2c184aca14b0dc42188412a1470b2c13981dd043542862ad8198a13f0cdc3e581970a9e115a84ec4ef0895426e14c836ea1331354266838ea12f15c42be8416846308cc116836e845708ac118836ea12b11247ddcfbb06f5424e19c855321231a3438b508f98ee0e42846c31908d1422e3f8884ea1130e4431a86370bba31ba65dd06919761942843c2771f2a41a41c65085891a112281bc46d06f603ac5edc7750fe525be0fd800f0b3e32dc0e880a912a70cd447fc2c9005522d648688b511fd24a61dd838e921f10d406e48fd8382077a45dc39b17b522ce05c88ad116e007445948b58cae243a458c8b5120a23f445848b5925222d404f88ba9253024c47e8928928709d405380d8925f250c4b886b312dd186622f89da8c27184c81b892f0c32254a81bc6110c1e24a2499c54d0d9a1c4a309c95712e2184c499433d867a40da841c55721030ce4389507f87c20de247ec097012a23f283ec835100941ee275844aa0f314cc0b949358e9e1fac1bd48ef926a235406f88ee9227005c00c891306f6016c3f9877501d941de2978172a0eb003c10581ce95e32bc45b25073801e082c0e85071873e0de2837c4cd096941b61c68391099e0eea835c43f077541a621e8650a0cf003c0fd81cf062a0742831c30d03a5417e217841696cf003c5b3505d8aae1c523a9c7530fe540de2ab9036a0b7041c01150458d263dcc2db50418a96154422b503f87320dea816ccc901f140863ef81eca03b08140ef501b90ee213280bc2cf204e1ab2802c52507d9400e1658fd28f970cdc080855503311efe3e587be9fa709e4187836e9fa311b41bd4fcf83fa1732464c365035606940d3835f06d20d5c0d481ad1f9e3f441588c0718ae30847d28b9b020e22b446388c91fa630f4028804f17be02e45de4fd382ae) (q (ReplayFast.packedGroup 6 0x158c262889d16721b9c3318b3e869706940d390df0b42250461b910921fe02ea181c10d02b206ac4d681a913d60694549894121be066c0d3834d058e0afc5588b1721ca02ec2a383030cca19a43d18b390a42131407086e70f06226c02d805d106e2b9c529842d0be62cea181c1a913d60b1c55882c315920d2c4a0858706ca0d7c2c0882d193a2cec37a83030f4504360d489eb1282161c1af85810ca632fc59f86f5021a0b1c64e8ab0821b160432981a913d6161c08680e1166904360d589ad16222b9c1348159035227ac86f819b021a15ac2b184cb02ca2ac43a190e3069d04361af85810ca632fc59f86f50bb606ac4d68b1115ce016c13481a913d625042c3858b0d2e2cbc08685650e96005400b8ac9187e0eea086c1ab135a06a44f58b1115ce1a5c597805b04d2194c0ac81a51526437c2c3819b02ca30e43cb8743002e1e14564810d0fce05e4558871f069d32fe8818cbf1561443e2c3858108fd440e32981ab135a2c44573826906062cec38e8159035227ac86f858706ca066c35690e3105a16fc5648b2f058643741a74cbf8ca6161c2c08655166b11fc59c4b118ca606ac4d6858706ca0d7c0ae87a30f3209ac1378ac9167620b4558865720562c5a3ccc15d0f4606ac4d681a5152615e42c58303167617cc598842700ba1e643a280bf011e024c04a8af3166a18a420b4799835626b40ae87a306062cec2f98b3100ba06a44f5836506be1e645888b17054208d45de43038a421c740d589ad035227ac0d28a931282437c2c383650336069c136842d15621ab487185a71572218c4329049083e440c56487e721ca2cbc05d84c90a8e20ba0aec5e50bee25042cc4159a1be0d1c1a4830702ba0c0c0ac830b15ce2c5c59f85f11676443c0d589ad085a06a44f5858701861d2c20f84c50996218c59c8ab10c86169c65f510f95ce179458b81ab135a06a44f5894106ca0da400a801700322b24597910d837630fc10e510b8dce109c4b3416184de10b40b051098af20d5c31e8714a20f17bc54c485f885a217c55c4811884e01743f1881107cd44160d290df186e2ecc5da8127139a198c54780e122092ed686f8bb3139a30dc32981a5034e23b487d80bb176a198c3328a431472038c882cc1709e2302a5dac1a5034e2824195853d0356260c4e6858706ca06a45258a990a261b7c4488899113e412438087030cf6182435585a71572291c2e085bf176a28825d9cc370ca6437c2c38365035606940d381a9025204bc4bf88eb139643ec05d86bd0a760c945d98a1b06021b844488899113e412438087030cf6182435585a71572285c2e085bf176a28025d9c1a50352069c4e586630cca28445038aaf81c6305a52fc1a5034e297c0928aae936b06940d390df0af20d5c38980bb0b0e0d9435589dd035606a432285c10b7e00f48808bb3002e00744da5101834a069c512812514dd43fe87f9100a207005c16180c302ba2aa2880c58706ca1aac0d589ad035227ac32285c10b7e2b245dac03d002e2ece5da8bb30df22eb287fc58b06d21a7487ec63d0ca143ee2bc83570e2a2cf62ec90269563437c5588b3c8f47437c0d281a70f4543e61928700a1ef3eac3b58fbc956306940d38ab0a1eb06940d481029607176c36b85f58bb617d42cc49c18356069455289c101262c0a879c5d90c8a18ca878c4a508ad43be2ec8fe8a1db09bc31f486184de10b44304b8b89962e2a875c3730b3143a637c868488d30a1c2348454a1cf083c0e74ab58b3a1a742e346b78b3a1a742e4457f8afe1adc3598ab48aff15fc54950df834a069c0a78c3c996b069c0d288eb0352272c26084cb14261a1c50c4a75a0521d2486f4a61834a0e2454485a9196909962a38a7483030604216826f0fca0d3c0ad815f083e4184132817702190606137818084db09bc26582c7061609b40c0c18102fe05ec1a7841f20c22982136c30b0a4210b413784cb058e1f942b7817d02f21d24132815704d9438e4a081a51526069c19586e2a1bb418420f84c921c133362c381a505860afc5378a870cd21f9a645c58706ca0694453889d0e0219ec35486530cc6438a343c5870af20d941ab868719151bf60d28909034e0c94371d0e50175048e161826b002e0d3c091841f21b911e60d281a7024a242487280bb0356265421682ff0b0e0d940cd84670d5630348678ab30daa169c3298ccd0dc6226444d9049106e1bf423c50e58b0e15e41b283570d12322e3558c8b1819438e3718ab2a1c3006421590df822243760ab80c28247005c13581230221436e00a83b8a1b31a3422b50d78cd2296a86ac1a5034e04bc09486b71435434e0d581a5131e09bc54a50d1834a069c54b81271491292e0d281a71495298e0d581a5131e10b42108a950c4a2a324e6c1a5034e06a44e6812713ad2986132815702190b7e0d5819b034e06a45228a6314c2262c4e88a5f05be0b8438e82c704de10b455488650c7d2ac653081251561433e0928521156527760d281a70352277409289d0a19b06940d386bd0d661e8a54cc1a5034e1ac4525ca4b1531432e124836ea1930b2415d50c7a1321632375c5250dd543161c9848121292c1622f8b048e6f1cdc225505585d20a1a801c3bb087a10dc3014929989224a27ebc78f02692de61cc8b789997136408f4c8b8e26322c38b4cc1820215540ca4cbf85aa) (ReplayFast.packedGroup 6 0x572091c125034e02f452290df034a285409583230356262c3d181230aba14740af81810176062c13280c10ebe08a444f836084cb06a40d389d10356262c464801917a108a6091815f034e02f452287a306021c740d28a15064606a44e8858706ca066c3b0841f205e0d3c37082c70ca61aa4558418b83021b540d281a721be048c0af80bd0f46146452d8a150356262c2c385790b1616040478177012a30d452c818b083219bc23b418b817a069c0d28a150356262c04a8a59012628dc86f81810176048c0af8125148a182431482651146297a0c0c1a7034a437c3d181230a3a294c05e8a150356262c47b857906ae060452c818b012628dc3178b030e29062e05e81a7030229643d181230a32296c0d290df0a3a294c2ae8a4506021c740928a15064606a44e881ab131623dc0cd90e515620b1c39e834f0e8a1e84060818b002a00640788a4f14ba0e245164181834e02f43d181230a32296c0d290df0a3a294c52283010e3a049450a8323035227440d5898b11ee066c04a90e515620b1c39e8745018202fc00c8055107a293a0afc7a3034a069c05e8a4511ee437c2bc83570d5e1acc36e80bb0e2a17648138c948247069c05e8a450f460c0438e8125034a285419181a913a223dc86f819b02be1acc05d812314b215145c590e51561048e357857906ae06940d390df0f4602f452286b301761c5430488f70b0e0d94091862b204e0b7c7f486ac82bf069c05e8a4506021c7409281a5142a0c8c0d489d111ee437c2c3836503361b94448889b113a227c55482c7057e2ac451d90e50176151c38088370cf6131486b86a8824b069c05e8a45034a285419181a913a206ac4c588f721be161c0cd856d0aca109c216842114a6297c52c85f30bbe17bc3d1830902461b9444e8aa905860b1c5128ab10b82405a091d0df0af206940d383570d5e1acc086c0bb0c4a1c5205ed0df119206ac0d2810d13ba04944ca815f0302048c1a182e106421bf455884cb04521e8c8678425112e226444e87850e8a09b40888a75021e055c2108733017909b686f810d024a06940d5899513ba057c0c0812306860b8411490cf0f46109444d90dd153e2264824832114fa005400b8a6f2146169c2e18ab914bd08a686f810d13ba04940af818102461bf455884cb034a069c19280bb064229f40d5899505fe15e40cd858b0452297c216826d14aa17ec551805d0a3e0d2c431841f102a20dc05f83e707ea023c552862f082d0d2e0d581a5132a10b41b483570c8643b42d5860914de0c0e0ee825284db10b402d82270f8e1f0420f885b0186190c00a80170b4e428c5374229834a06ac4ca81a70bde17c4551808900ba2ef20c0c1ab034a437c0868125132a069c390871d14be2acc2f785f11546022402e8b8282bf06ac0d290df021a04944ca8579034e0d5c134826304de295453e8a5f0bc217c40af81658c4e1b5c38a415f8356069486f810d024a26541378a5f034e09a452a85f10f461b542bf8ca08247069486f810d024a242417f89dd0336069c1af85810246157c2b184c1098a132c2648aad15562ac454f8687199a02ec5548c8b0d5e433433186f48247069486f810d024a24244ee81a702460b1c15f8ab1150e439405d815d0f46433c36a90cd084a226c448889f02be1504556868b136a11e452f415f8356069486f810d024a26540cd8837085a1c0452f867b136905761af85810cca056662386f4824706ac0d290df021a04944ca82ff13ba161c0cd81a70b161cf455487dd069e1f14824889d1fb6418486e8a9f02b2048c0ae815f0fca433c28f815b14a604442f7801514be0eec2d3816082bf437c0868125034a29bc54f81ab132a0bfc2c583690aba057c31f8a5f0b8619440b287a30dca15fc31286270f122a920b2c1ab034a437c0868125132a0bfc4ee81a70be2295402d8229218205920afc08f034a437c08681250af2162c30483fd082e2a920aec19b021a0bfc3ee81591552227439e90490e8a06ac0d290df024a26542bc81a706ae057c05f855d00b6017452a8a530bf617cc3d18a5f0dca43b4357857f0c121c520acc1ab034a437c0868125132a0bfc0d38427085a294c52f85f314aa016c63e410da1be06ac0d2819b034e162c1b481a912822a4c4f589ad02b20434181834b15621c7c265815d0b4230dc88480bb0656060459d834d0b4e43f20afc73d0fca1d140af80be82bb06a44f5834b1562132c38f830302b206ac4d681a51526250486f819b06be16040ae8b3b04da09bc2168181167e05f40bc83270dea12dc57985db002a005c00c8ac9165e30fc851415d834a2a4c4a090df0af2069c2c5836906ae0574195832701762bcc31386510a432fdc38a415d835227ac1a58ab109961c7c181810d02b206ac4d6819b034e162c1b4834d0b4e19440ae8aa90f322274573805b179202242f787a30a421b9a0aec1a913d60d2c55884cb0e3e04340ac81ab135a069454990df0336069c134826315ce2bcc0ae85f30c4e1e8c59880bb0a421b9c213854712cd0d3638f884b0d362cfc44385f1155209a4573434b860604340ac81ab135a06a44f590df0b0e0d940cd90e306962e1c35685a702c22cec41685bf159200f400b8bae8697437c8718303021a05640d589ad035227ac0d28a931282066c0d385a1186e442405d871b06962cec13781811552))))) (q (q (q (ReplayFast.packedGroup 6 0x4a44c789d712022a5c091812b0fce1ab44168a890b4e042c54a84c90e422ae443188370a761b8a095c123017a437c0348127034a04a454b89010a2a069c2c583690ca6168461b9109220a02ec525853b15320c2c3738891113e04ac1a290d30e06170430486508257194c03490df017a04a409381a5152e4414525830b0a2a1b9c44c90491122227c0d385a1186e240488480bb153214ec09181ab131e161c1b2812b06861c0433d86ab0b4e17040858643152904ae329806921be02f40948127034a2a5c8828a4b06161454373889d034e168461b8901221202ec091871b0b420694480819b06d20d5c554832914ee077431e8252824702f486f8069024e06940948a97120206a44eb81ab131e14540d38a6b002e048c32985a1186e442488280bb14962a6418586e7112e1e1438c8a8f0cd22a0c06f8c168247437c05e8069025206a40d2812713ae06ac4c7801704d62a5c480858706ca069c356810b0246030c02d805d14aa2a2c2f38fe8824706940d5898f0b0e06a44eb80170b021d8c3c28719022311fc547410b885a10ac54a85bf151101a605e90df0b0e0d940d581a702ba2ed409586ad024601a44e6898302160444216842b148e16fc51e41118356069c4c18a21002e09ac08880c0821706ac0d389831442005c13582c3034a28241b285870d5a169c0cd835f011e05dc04a817d1482057c523872115720584431886520c21ef408581f503620a2c1508a3882bf15e40d5858b035216fc322803d08322e4c255838e822306ac0d389831442005c13581a5141214f41b285870d5a169c0cd85810352107c3a488630c86291c2df803d147a2e04264856f0a1e11fc521406986ca161c05e8bb50d5a169c095867b21be06ac0d281a706be06a4097897f11d6272c0af8a01058609ac00b8069142e16fc322803d14162eb45d784c9085605ec3dd81f503e606c40bf80c10ec61e14088828d0542281a0bfc1d5034a069c1b48357011e08fc12c8a0482f7069c0d581a512fe10ac0d489cb099215e42c5841f0fb203041d0808f06fe0fec20c8a0e80d306940d481a721be02f409789cb035625fc00b826b058604c4464819b0e4210b455c885910c6219444f841f0f7a030c0fa8fc71f3a1dc43ab8069196a02ec35e90f880d341841618837022214442878fab036601a2091d0df017a05741b28587176a1ab42d381a5034e048c3f3817f025e23ac0bd417f919206ac0d2819b034e27344c18a09148e28f4096853d0e4210b455c84c910c620dc288850f1f7d05ee1b28587017a2ed435685a721be23240d581a50336069c0d48131025e25fc4e58a1714161c842168ab90992412400187f302be20bc2888c1082bf02f486f81a5034e14ec29b80bb0d0e284a0aec1a5034e43440978a18825702f42c38365176a1aa2091c0bd0b0e0d940d3812314922ed44164123817a437c2c38365034a069c0978a19176620b205ec0bd0246437c0d38a450356262c1378a5f04d228ac2f685e111ee1662092c17702fe41640874123834a069c05e8a15035227440d5898b148a23dc86f836506d2048c0bd808f02ee024c04a8a3714b20604095834705fa0bec5158a3b0bca057455884cb024a043c00a8017003228948868a4e824b069c05e812302f6023c0d28a150356262c0498a37012a29640c08a4502560bec51d815d1562437c17e8a2b0be2297c05d826d02fe049419187810f0e227c82482df0c8616ac880412b834a069c86f80bd024605ec0478a150356262c0498a37012a29640c080bb0e3609b40bf8177148a0c8c0d489d10b0e0d940cd812b04522ac40af87db17aa227c3c28701021e19ec26286a90cc6296a114c4cb058e2baa0c0c36906ae18bc12b412b84da069c05e81a5142a06ac4c590df0246291409583230352274447b88c906ca066c1b48015002e00645128a4f0e720604558871f058e08a216fc36906ae1c0c30481dd04b109b60d380bd034a285486f8123148a04ac47b88c906be1604136417b8246069c05e8a4521be069450a812b11ee23241af858102f609b635786f50b42442405d86bb0e7505ee0d380bd148a437c0d28a15025606a44e881ab131623240bd8017144a1ce43d4826d05fa0bec51581b5147606ec62b426d8352069c05e89d1024606ac4c5817b002e289400c8a4f03022ac4163871f148a437c0d28a15119204ac39c8015064623dc1b2819b06d208a63ed8bd5113e3fec11485db187e09964d3821c845306a40d380bd13a22894527818115620b1c265884f148a069450a832311ee437c464835f0b021bd432985a122121a6c05d85470e06415c2da41818352069c05e89d10b0e1f9c61b86650cc628ec5578a5a82f7048c09281a7017a29140d28a15064606ac4c5858706ca066c060841f02f6060455886a902be119c61b8a3b17120bec1a74181834e06ac05e898b024a030420f8123148a069450a8323035227442c3857903361c7c16384b7069e03bc07882fd14ba28ac25885e50bee43aa0bdc1a7035602f44c5812501821d7c44f841f148a069450a83230352274486f867b03022ac425b80f102f62974380868d0175060609181a7017a29140d28a15064623dc0cd815f03020d3c17e8a2b031717942fb85988303069c05e8a4511ee437c3908b8914be176c2f4859882bf06a40d380bd13a223dc15f8a3b21ca) (ReplayFast.packedGroup 6 0x437c05e8079025206940d481a7025e272c16384cb035625fc38f819b0d7a14ec19280c11436144c18086e51136227441b8aa9084e10b41348a0d142e17cc52a40c180f20c9405e853b0d7a01a486f8129034a06a40d3812f13960b1c0d5897f0e3e161c0cd858b0182144450685ef0bf6285c52a826f05fa058455485a70b52229c50587030e02183c33e83b1141e0e2450940c1a1be02f403c8129025e030c192853b0d7a01a40d281a9034e272c26581310e3e23240cd80c114161f8444f88290e061c0433d867d1426042c22184f30baa1cea085c1a5034e23242c38579095a0e2450786150e75030e0d381ab034a25fc213842d141a17bc50b40c180f20c9405e853b0d7a1bdc03490df025206940d481a7025e272c16384cb035625fc38f85870af2066c1af801908561f842b7889f20521c04087867b0cfa03bc50984b1188e11a203cc0690e3e02f486f81ab034a066c0d389cd09960b1c03c86530b4230dc06081270a2a263c4809109017614ec0618019085605ec0858837069209a444d86e714aa17c452540c3817a06940d390df00f2168461b80c1024e240488480bb0a7606ac4c785150ca601a44e684cb0e3e066c06183db084e0174408883709e2226c5e686df0112292c2f28598818702f486f80c1024e06940d380790b4230dc4809109017614ec28a8069139a0b1c265871f1516030c08585df0b31042e0d281ab131e066c54a90d3085a0572061c1a5151206ac4c784cb0e3e161c2c58015002e29ac0af83ba8183437c05e89cd119206ac0d281a71306282409680c10032030c2888bd0818702f486f81a5034e282446481ab13062734060812d0e72006400b80790b4230dc476910901760cac29e865300d20b1c265871f0336030c0858885110e20dc5548427085a28fc52385f30bde0c22085c84f058e132c38f88c903361a6c2da905710c1030e0d381ab1306437c05e89cd0182006451e8017144209bc1318a47145e170c08640c1834a069c86f80790b4230dc4769109017602f4504853d0356260c3298069139a0b1c265871f033603040618a4702160d241348a270be617c451f910b1495042e0d3819b139a06ac4c181a5141214f40618a4706560444213810b220e28fa061c26f085a0442060d0df00f230dc05e84e5194101e686f80bd018201e409381a70a1e443c52140c18356069c05e90df00f2049c4c180c3148e10b4137853d025a01a44e682c709961c7c464819b02b2218442f856f1442169c3a480c1021a28bc306873a81830494060410d802a428a061c1ab034e02f486f8079024e260c29e8069139a0b1c265871f0af206940cd835703020434510812b0ade20dc3a4889b02fe289c13480c3147e17bc0bc8a4b06121abc35887e501760c9c38a8627145d05fe0c081a706ca0d7c2f88a4b107240ac51c40c38356069c4c185870b1609a402f80c3002a006451e85c3077505e60c081a70be617bc18486e5149504ae05e90df00f2049c0d3810d144206ac4c18069139a0b1c38f81a5084e10842158a3f148228f42f985c3144e04ac13480bb065605fc085410da1be02f409381810356069c4c1853d00d2273416384cb0e3e15e40d2819b06ae05642138421147e29042f78a4b02f21abc358810c82f3049c0d381ab1306066c4e6853d030205642138a3f0bde292c2f98309002e09ac08586e502f2225c3c2810e8303069c2898511149617bc51f4159802e09ac088c1250ade1d24060410b8356069c4c1819b0aca109c51f85f30bde0c245258aa9113a1b9203cc06921be02f44e682c70b0e06ac0d281a70b02263c504810b14d6005c0c08159084e10b45458a950be62954183805b00f204420c0c1a5021629ac0d5898f00d202f486f857906ae0604213842d14c62a2c54a87150bbe17bc36b4181939a06940d5898f002e09ac0d38a090a2a240416384cb0e3e066c1af858114ea2274432856f09d214e42128a8d14961bd40918a9517ee04aa091c5ab1571042e0d289010356263c86f81a70b160da408590d304d2098c52a8a770be62a2c21381590246189c328410b817a06940d38a090a2a06ac4c7806921be273416384cb0e3e066c08580bb0a7605ec544815f02fe0564213842d08422a2c54a8a8d0be617bc7ca8a55149629dc18386e506523fda0acd0df017a06940d380bb02fe14ec504851500d22734265871f03360d7c2c08837113610940ac8a4a82ff0d7c2c086af0dea2a620afc1a50356263c0cd85a70b86057a0bdc0190856057653a856e821702f40d281a71412145448081ab131e01a486f89cd058e132c38f819b021605742d3812302bf217c54a41238af20d5c091415d834a24040d38a090356263c2c3819b0b160da40ae8a950ca204ac3048a630c4e2a343f0856f14ee205c3a4902914ea025c20090e1002a0dfc1dc8a8882bb15e41b2819b06d20d5c21688610ade182453a8715002a176c132410b834a437c05e89cd00d215e41ab856109ce14e429b8a8d1522042c0958a95212206940d38a090356263c16384cb0b0e162c3048a6121da218c43290dd14ea436c544412b8b160da43128650821706942b089010af20d5c2d3810b0c862a54091c6450a41042e0d284e9034e282428a890106be160442d902f084a292c5fb86f480d302f486f858706ca06ac0d2819b034e06a403481270a2a)) (q (ReplayFast.packedGroup 6 0x1b470b8e191c1217541a0406d864e37d428581af0b222d8c3f8806c864f0c9c28583f51bdd12662458b62864f12647008dbd056a0c9a24cc1af093213cc285c5d51bdd13ce1fa8b63091a37f224cce0d1c02123424c44e9835e375c6e98dd10baa0f162c888030fe23edc1be83c5000513261468fa90b22200c42287f10f56197c1bd84c908e9139e1d3849d071d13963d481b686833ea42c88803108a1fc43d5837b0682197c0db84c98b5e166c70a4341851a36a2191cdf71b9a0d04191842106120bfc22c84530902166c6f984c583ce121a1a5c3b9104a21d21a0cdf7064637341a58ded068237e46ef8425884a166c26287f310a221b41be83db1be6079c34981d90b66196c3d6863b0db63e9c3da44c5835a1cfc1dc81d903ca079c6738dc7001a3f02212c59b1c16079c24381d9090210943d944c18d2606b47d4859110ee1fc41f384810d0512de2298523218d106627183d08773012c0014341868237e41dc8df709021062255c59b1be510662cd838f07260dec3f5883b1be6079c7be43b9890237a41c7839306f61fbc422841916ca166c6f24341895612dc6fb83b90b3638540f38da9051a11d41a08b64877306b45b1859b0892206c41a83b91c16369c1468b94896f37a46f18449103620d42cd8de508322e52255ce111c3612660d683b916c5121e0ec8e41137d0c0e5f8846d179d0bfe18182ff1c310c0e22f83028697373419183b1069511f62a484b488f71d343fa838488f3126422944219c5211b46d7434b869610821dec1e707320ff41bd434b8b360d2a193c59b064e122c1de842b07320572215c3b91c150c9e7148e1f08560c9a234c39908cf41441bd442d873640ea1ffc59520790ee60d683b908910ef624581ad1f5216443f48fb50ffa111c2438cf3070e14441ca83bd0a720ffc5f38be5103110ae1468dae884337ac6f4859b1bca0e641bd87ef108a2d9420cc28d1b410c8e1918dcd07621062184c3091bd1106620c859b0b2a164c6f68def0842109c2eb8dfb1986405c26d838e884f06b42c884258fe20f9a210c4a51be1106617f859b1bbe10646f7441f8fe21c8a20ccdf303ce06b41fa834308030df41fec7650fd50fd60d687e913fe3eda1f3cc2f06f50ee640d8f9706860df21d8cda308da37da1d0c3ab071d0d8623e857b08f50c8e6fb859b1bbe3734191834a869f012c450434d836e19642db434b9bde37cc098c1e702610d261a08660868f0a346d143458bae37ea183c5910fe20c1c1bd434387860f1c39b4341908a1e9a194c4eb0bae3eda193c1e7073229fa191c46d1b450c2e2368d9e861311b46d04307873237ca181c46d1b510c06412909c85ff117c2308dac80e3174c0384229834208a2033c04500cd0bee19690b485c3012458f42df809e2e42163c5a514d909be0d68738817f09bc05f428b859642a2136c00d143908662d28aee842f08641b1821684d717744ec42698bb23052132c549191d098e2ec8c1c84b3012c65242278b3e3f3a061c5a3018502ee19980ba83eb0cdc66041f38b4642e20c5c33f17ad060619f90a082ff3e944b7417b89a2325a0bcc44118b5059616d8c5282c30ccc499415f88be0576679848b16b905661cf837a826306bc1cc81d90f663dd43fe87f10fa20e0c1df8376825f0b5c08d412d886a0362095c6450b9104a62d2829f0399049e1fd823f12ed049628b83e6817f10b405f860721d9048e28685710a1504462318fb6821b124c1c2410b84e20942061c011046a073a060cdff1c3a0fc470540bd84e60cd40ee825081771b3403cc54d0e2901a62bc81a5034e0d5c86f80bd00f204a409780c10176042c034855d0ac214e450780c314360c0437288992092043438a85db0dad04360d381ab034a25fc304862521da285a061c1a5034e437c06080bb017a01e40978129035625fc47580c30bb617d42cc8a0d0bee2954044805f1779030e1af85810185042e0d281a7025204bc475835f0b021abc86a80c3a1f61bd2034c1a5034e437c06080bb00d202f403c8129035204bc4e584cb035625fc38f857903360d5c08583410642281409380c314361b9444d8837084e10b45068a170bbe0592061c0690e3e437c05e8079025204bc0d281a9034e272c265810b06820c84502812702221f241a281ab12fe066c1b48357018620bc8248125141a04ac52a85f1142e2184091810c8257017c1134125818606940d385ef024a285a093c1a5034e23ac1af85810a2614442878a1b141a28442f185f50cd61bd2092c1a7035606944bf836906ae048c31f810d94021824181410b834a069c86f80c1017601a405e8079025206a409789cb099606ac4bf88eb0e3e15e41ab810b10ca043452a82fd04d204442b285130a22286c50685ef142e18fc30485f50e29044644e81a50336069c2b786e50186286a086c1a7035606944bf819b021a15bc213842d141a17cc50b410d834a069c088410b80d2437c05e8079025206940d481a7025e272c16381ab12fe1c7c0cd810d14aa042c088c5130a22286c2fd8a0c8217437c0d381a5017a01e4097819b00d21c7c09481ab12fe06a44e582c7021a2954475810b0316286a086c2fd04d22aa2085c06921be02f403c8129034a06a40d3812f13960b1c26581ab12fe1c7c0cd83010dca2aa444d826f04d220dc50b8a55084e17cc50640c180d2) (ReplayFast.packedGroup 6 0x177e1f7846686770cec0ca45b3995a1fb22b2c4ed07722094223453388c212ae1cc83ff86f640e41d8c48d07090bfe08b811b09ba00e2098c4cd08ed030604180870a66401a036c0c1026201b42cd82c905fe16fc14482b10542147408d835106ba0d7c18c82370902129424f83b11b9a0ffc2559003043a0e340ef8f9504ae180c20183eb87d61632255c0050b3612ac0f0803b07260dec3f588710ac912ae0d6823706ba166c2c98a7f134a06dc1c983db1f4e0e3401b860301a6194431290bd068a27ca1ffc59b0b7e0ffc801821d071a077c12b8f950806180c1f585de8857152c818430b8096371217fc2ff1b9a0b2414482a106320c346f881ad0b260c2c40d844b13e6138c36b83448617166c7cb842b1bed0c263f88823060f313c1bd406d826201b4183845908a61204252830b061212ac0f38df9090e37da2b7c4a7071d01b617f806c8adb079c6f9456b961a197a1fac083168e022a098c0c107ea04c22b0c5d516b50fd66f683f5009e166c1588dcd035a36dc6e282b30ad90fd61fa8dec8a1f0e7c2b043f587ea0ac46e6850f05920a821a2c3451bdd143e1a88317061a0acc2b7850f029613fc0cc456183d629fa264c1a70356020a1d4c317062a0ea41ae8317062a036c0414425899a11fa1fac2ff1bda166c15883f5035a109470c8da91c2a1584704839909920f341df8bd0884b10946db43f59ba60fd46da456188d238522aed08507363eea098c3b1026100ce1cc803281830ec4060451f9976180a28cc7ff070914562c184b48753022c21d8082868f0cb41b7432387520e3a188c311200d030606083470b7e0c8c060834705460aac1598dcd0b660a1c15881ad0a32013c01f80050b36147429e8481093e14545fd855d0ac2158c0d682ab0546147c2f1856b071200ec0f08f8e8ad70e341c9872c8abb06b42ae9097071a0e4c1bd87f10ac616422aec58109020aac151859b0a3e19241b782eb0aba15846d185d7051a383a2b0c1ad0ad5147e2c0851e8a2b1a9c143847f08aa142417586cb200e14545f88beb179e2fd4349828d164d145623f84550b1a14541f485608b672f7c21345198b3614642bd85830ae6177a28cc2a30556166c2ca800b0b66109c006851d0a322fec2f685e30a3f180c28f86ed18dd178e1db86491666022228fc5930c66147c30145198a3a166c2ca800b0b66003423f851908aa1454117864f0bc517b62be909720d9178e28e849f0b36177c23f83e908aa180c2bfc6cb0afd177e2ca800b0b6616342dfc4952132114a2d9c9b917d515fe18986f48adf06b42cd8db71b8a15b66f783b91bee37cc6fc887b092626fa2b1c5631bdd15ae7d488770acb37dc6f989bf1bf1158e2ea8df481830d1c06083228ac308bc044860301a20eda2afc5710ae611fa2a2c57d0b0611fa2a0c5930c92092431a447d8dea180a060c59b050e0ac415182b30a1e0584353854108fa114c28e852309aa160c2c384f30a2a15142af80c11bda15846dd8dbd1b720e641f88b188ac3124c70f8e111c4a0e641f8846681832c7459480c1164511f62cd82b10566150415186a70a1e0a1c0b0847d089e15ec2c18587099e13cc28a85450abe2c9c58d8b21018303041cc8e030d2638122afcda3051a37da2aece2b051a36c22a2c5930c9218c22a0cdcf1baa36d46ed8399092640ea29ec2cd02351456196836f05f60bac28a453b8676066223ec2b1056611f4287453998de0bac1b745218806191c844451f8626432a28ec45308ae148c23f43a7892a0e9c1c745198902127c24a847f0b1a11545e98b8d179e1e545ac45158a1215cc2a488468a27095c0ef450f88ae1154266847f0ae212d2286c57d0aea1422279d0410825109e11b822f06dd0d1e19184271be237dc6e68361035a164c2cd834708561fcc3f787f10f563ed44228591036e112422586610cbe078424084e30db61ad40ef83911f2a0acc592833d0b561b44710442b86fa0dec1ed8393071e0e34240842b10361122215cfa7106a06dc0dc866103c2087c36d81df1f2a180a213cdf1064637346f6859b084a0ac46dc842709da13ac6d98ac11b7d10960d6848d210a13cc212842a89d33e9c7cb8835036e0dec2d7865e884f366c6dd89f1084b0e647dd4421856236da20cc4491f2603e21fac48d089220747bf83f507090c8e191830708b20bfc18581ad0842388c70785d51f52164440188770ffa203420c8e0308a612042528e29077243a46e490231c5510662ea845907e22dfc1c1848106ea1064228442188da109c212846d035a11646d58fa9100621dc2298481094a13a4210450b835a0f9a274c1ad1b4e0ee48748d9d158236c2260c3a5071910962368425084f36ac2ea8da6884b11b40d684591b5616443fe8453090236945bf8da687cf012c39d430b86163762183c3070a1637dc036832309d204c418383e7084a109c24084a503ce121c6fc442580da0c8c2748131060e0f9c0d685910fe2166c1bd8393071e12942128e1e87cf06b46f48de10baa166c6f285910fe20f9c25284c11bd50c1e1918df482630c8c03684e90262142c191806d09d237b42cd81ad060d04c66f38e0d1c02166c0988e1c89d3372c6eb8dd1035e17542c888030fe2166c6ea815919c200347d88dc1035e0ee21fac3990b3637521a0c2dd050d0c9e1cd837a80db0c8c6ef81af09d2))) (q (q (ReplayFast.packedGroup 6 0x249e50c8eb8924324844928657124d24462d185fe92170a6c2d281cc9183025430788c0920b2444482860f12152d1e8648286967f209c30f4aaf955e03ea59dcb3b1c96391259dc46d08c23c9259cc4b30962133c1c64b35866e052a3d3c0ad0f4e02c23eec4410ca10a460d683050cae0a443ee4b318a5e401a597c1ad035e408206cc28301b12c96163828680471d340f290c300450a765cd8aa50b3e16640fe8b250b922c8c14e829f196e2ca619a827706dd2c965cd859f03fa0b3c14d81cd196e0cd41184b2383fa167c2f081cc9643167c0078c51041e17840e747d58b361f52019c1ad006527261ce89c8963f148c2278130963b148c26685490b192c6e7f685ca963301141f083d68d7f13ac2eb86be962f0b24167867296230e1477f4b039e1211b47214731835e01043984af58b3e1662579ccf9215a3b82577c39b03ca060a036c05500d92a460088a90931716944c54aa58b3e2a92173c59d05cd29f62ce8a7c86170124185412b8b3604aa575c00d16e12b9e271815295c70dc47c34ad18dd21b42564cbf3111a056255fc1e720992ae61078ab3875617324a9c59f12a52ac62cd90ad07420eac10285510b9a13442584aaf8ef220742264aad84760fbc1344aab841e2aa600781d0954b001c4a94a458db62c2a30ec61d14892a8e3748ff28fab19142e347858f0a1f52522cf7f1eea0e0c52281d6953f1b6c10f860495333bb42ea8eea952f14cc79e4a95833e06840744a938c8a083c2e54a9183a2074c0fc822a951f01146b44a8d833a06840794a8b89161122544ce270baa384a543c28901d92a0e1ba838107a529f634e867094ef083c0614a759e7229c62eb8f2c94df123427583f11f8529b61f8885494d71ba42fe4487891e121a531cef70ba63bca530c6f90d7d297e1ed860494bb13b43924a5b9f66371252cc0451aa529562a98710908b1a74422441988c2041c20c452189da20944078c730e4900c62068a81049e00c41c684cf0a420eea529c1af1cf1293e2ea8e8a94970a6c0f94a498bae3a42523c6450b9529160f0901e948717547a44a41867e1c5a35cc6b90d0928062e98a008c3b18ec30e49a98e0619144d44a3f9fea04da4dcc6e9137230da51ec6e90cf11cc63988fb29477118472740a382ee028a51cc10701f128de0fe81ce945f1dac3d64a2d9e9e174c7a44a2b8096011c7044a279e76175c7a74a2582ee04e2510cf450ba63cfa50ec45f10b11c6e144871b0ced0c1e22f83069437117c7db4a1989da3c7a50bc7f102b1285650a85d70ba63a5250ace9b0baa3a92509c7170da1139627281b694231a744f686730a5a11da505c04702ee28147e3485f808e05dc42f8fc694131a4433b4a0787b62b8a502c77b01f528067d4887721d1275e7d289d693ff01246ef47b78f6e07b24f6c69d0ced1d4e1cf81e902b21d4c82d49eb8d3a1a3a4eecf031912254a4ecc48101f1275e8338b0f03f602a40e88271066a0b241b749cd881a42b24a9ccb703fa07444a981ce908b1a3c422839093731b444dac3330e2d26b60248df0935310341279088932b0a7c0e9498f8cf219c416a8c928ed30e4c3b4498b81522c3c1388b609307166c798471f88ea1eac4c142298e3e08a24c1c46110b125de41d85b492df06bc7df4967873e2f421f5c3e907d52506146846d0c7d24ce2d08d8c8c7f0f8431f49098b3635ea480c46d1f5523de2ea880291db041c075472b835a0e7c08381eb0e5523ae1cf905a914f17547ac48a380963d02450c58d173e11cc22845ef873e17ba44fc40b080a163244ec7f1101a2b441bc489b8b423b1244bc5a11e9522461f0837c910f01b469545b38b660df2442c5d50b21106e2e9841a90cb168479a4863818a0212430c1ad1c711c0e540840d049e2bb4018870318ed00c6540840d049e2bb463b80310719217e3c8813890b72afc4df449b904621e2191c49b0645216641287f3060d212e2308308908f123c5b148458672417241cc39d020e07a4011483788c6112a417c2cf0d5920b62468a70879712342c887fd104617b422683cb0e75204e409882e9053067c0d080e690330e641d848178b46168477248158b3616847a948118b363cf23f3cf8307611f9622f87268fc3203c3a347db87323cf231fc63f1f551f6622f846d1ca11f260ab846d11e51d0e0bb87428f8f26a408647c19dbe16947a547bd88da13a23d3c55903291e8e1c9803a8f0f11b43c347a18b3635ba3ccc5a11ae51e5e38286d88f13117c8424787808606b414690f68f07010c0014781873219f23b1c46108be34f23b0c46321091d7e22f903e8e97010c39c4749866a18ca3a2c59b1e8d1d0e24980fa8e6f1ecc7b7472d83ca1c765df81b68e371a442db471983ce06da381c27f0dc11bf606280828dc70a240db46e183be1b7e165821c869b07ac1a646dd806e00d41c981e117f91aee14684630d7513964f680ea84df09bc27246bd95ea11d235dc0eb13da11d2359c39b1fa11a5e3d58474869712341a54687873619f622f83fe8ccb3414331c39b08c20ffa330c39b0705190e083839b206d04be09780388c7f2f6c1be462f83ba18ae17f80348c4b06b43124627a0a63d1a312cf8d1539185613a836e8c1b1184726460788c217ee0f585f7820e0e7c0ac8753004517d61ce85ef83d6416a2f6c48d070d178e22f84611cad) (ReplayFast.packedGroup 6 0x1354261440b886206b473788c90c26183c1238cf903be07845928edb0712102c25b84568c2710c44649097082e0b042a584568bd306b41588e6f055615a41428ee31dce0a8c1b988c90d861be477485db18321b642cc83190bd2140c27e881706de184c0ca8693048e09d4482895511823732361c2a30f8223240d6897511ce1a4c772895710c23b7408383f719f2373484d860f83fe14e612381de832706b47738ee105462324143832d0a723b6c0c983ef071a0e441c984810d862d241b7880b1dc615a43a08ee50d2626fc4ba886f0c1e20c42d8480b8492077c14090888d8706b429c8edb03260fbc1c88ee71dc23ba4637888f1dc6202c361488f835a14e476d819307de0e4463782b11cde0a1c7738ee1054623243818dcd0f961764121863904920bec4478eaa91f71a4c4864193835a3b840c985930bb61764361c1ad1dd20ac47378287065a3b9c3e08ee30ad21be44ba893d11ce1a4c77286770ce611cc189886105ee041c06f8cf911f601dc0b94193835a14e476d8287065a0ac47738ee10546232412185bf0d862b045a4836f03261c0c1238ee30ad2077c1408613113e101427b8bd90a5a1b420c9c1ad1d5639bc6e68193111f05dc5da890c8d8706b429c8edb04860ac47378287065a0b747738ee1054623247748edd0d863aac17d888f0492077c1408635135f18cc2048712911f06b47748287065a3b9c771856910171be45da89748d8706b42c7825909e2202c3c8888f144a1b0c6e686f90e063b8a29cc1ad056239bc7738ee1092614e44d78bb3176b1a4c40b4539835a0fbc5df859317922ed4143832d054623241278aed0c7218d40b082810a72115a5e4c1ad1b9a0fcc76e4bbf86e616642ec81ad176b3b8c1f88edc976706b44d786931dca19dc22c84688ad31c5c2b4855308ad2c96249839d070a1fd43a6905b10c11f0615182ff0562046a17fc4d309b2114a071c1ad035e3c0c76f80e305260a5c3e081fb001e185446482ab05620dbc17f8a8584ea077a30ac00f03f60a5c14988c9006a18540ef47c1835a3b7c0718297052606bc78188c90f8207dc4eec2ab06dd1f0668381ad1dbe038c72887c11d0e041c1498117052e0a6c0d78f0311920aac159836f164a167c0ef8b2d13ba18546f88011115a02e46b647c1835e13761588f0281c706b476f81af1e0613740fc81fb0562038a26ec1af1e060a8c0d68edf035e3c0c26e82b1001e038e7438e5101c6341c08b810711a113760d68edf01c606bc781904b03a23d2c2cf8f4705663d3435386931275038e07181ad1dbe06bc7818e5109ba07ec6838a850f823a1a592cf471e963d34353869311c52a160d68edf035e3c0c26e81fb1a0e07f47a381e11ca22a147a582b521763d3226eca8501c606bc7818361122e2c9415884dc964b2a147a580e3035a3b7c0d78f0302fe0acc7a38f4d0d26258415186a689bb3a1c72881ad1dbe06bc7818d07020e23640b2811912c2137411389490b5e3d1a542c0e3051206b476f81af1e06232455b85a50562341c7438e51050e0cb415187c1115308c40e647c1835a3b7c0d78f0303c207f42fb8f4682e32324592413f8a6a0c7c37a81f3158205c2071ce5108da394454280e301ca116414481ad1dbe06bc7818f4b0f82086455b82b1062631745d988a90a6a401c0b98011027d1f060d687c0976711640d68289118e059447c86590f831f0433b8f4a975b09fc06e4b95837606fc33c4b938b3e439a5c8c4cd0a5a16325c4c04f0a1120ae18c86f48a6310bc1f685310bfd13d63f1882b09e92cc613c82388c2b0cd430a443b88760fb254ac27b04712a3619682ba888314d40b940d9888203623b7cfb9026900960128c870ede118460149d185362c923b7c76f183e0ac46328a8d193227440128c87180606bc54a87710ed6206c224848b18f20dc4005803f1f8d2a363b782b5183d27460068c0317762a543b887ef06fa0f8463f49cb84f609fc0e5482984f600d23b7c025190e300c54687770ed614a62308a9481ef0c5c0b9402598060094144882901ee01dc5dd876f0eae067c0d18c7f008a0f840324143829e04ce18b907681ef300c012828910521dbc3c783730342067c0ce8c3b028604d4271845708aa07d41b689cb062e2cc2012c373033e067414382dd004a30ec0a181330f1a1dac07b83110a522e220a1c043008e2eec4f48bdc81ef300c012814303ea03da0a1cc030342067c0ce89cb06da03de22984591529009614383731582327c07b81430292051c012800a828706840cf819b0346067422b845518de0db42668979139627443e585550a5a03342c640f798060a1c82a8143183e06840ce814108ae1154240845901ee1ddc3b58a9482870dcc4fe814313aa00945c5c173215e2e26297845496a711cc22a49d5831a04045ae8456804b06840cf81a3033a272c012897e82870dcc0d0819f033a002c09f81430292272c1b6845693a71a4c1cf8b5293a306840cf89d113a61ac44ea434785920d1a596c24716592e1e37485db186e1b4c2a685230a0d2e0e14382cb16652e061b8859f16421662475cbf303d240544754b7183d242ea5b0c28703a2074c15282ad1fa528960238a2496bb051c84f4b5b96b63ac475784eb1d592d6e77d84f109de3bc250cc2ab05620652493c9271e523adc2788f18924f249c27784eb1d69)) (q (ReplayFast.packedGroup 6 0x2ec52980e30272129c77f848101ca3c2c0d68ed30b3e0a145558cfb07362c5472187f50ff63e5c43b837b0d661a0c22c8a091e1104e606a80bb14a606bc0d68ed30b3e038c1428aab0272073608182ff054a047a09cc1af01aa06b476988c90176294c071859f050a2d8472180111ac22aac67d845308b2115c29184e305ba00040ba80fd13aa2d7475983110272055c3c688c71f2e0dec00c839b115e3bfc052839081cb035405d82b514a502ee071837301ca120422b81cd044a02ec3474225839a1a7434f80e301ca120428e41cd835e03540e68f0a81cb03940e6c2850399088e0078b93041220a20e6c67b01de06bc0d680d51da6167c6328c6901c60dcc555832d19f60aec1b182bd059e0b3416581cd1c86041c87788d111c6232c2b48f0704a6239c37f88cf04c2184414888e10be22392072c1af035a0354769859f01c63c2c1428aab19f603942528eff04460e143fd877b02b603e2111c1af035a3b4c2cf8aab073633ea0f7c10711b1039606a81af035a3b4c2cf8285155633ec78582a701de0394347869f1fc223740adc1071c850396071845706e602ee87780ba81ab038c46482a301aa07bc10089dd035a07bc0fe815b1db608041588e6f040a33e415187c105663b9c2498223044a0a1c5998861020e237446388d1099a039446c4225835a0c6414c88611dca041c46e88e509a21334471865511b1088e0d681ef03fa056c76d82b11cde0acc7738493040a33e43e08861020e237425a85490aa6237c4738225035a0a1c5a483131dd21ac4472415b83de08040fe82a311920aac1b78861035a07bc0fe8201056239bc1028cf9020e0e9c15187c105f20acc112828720aa23445998313061e077475588c711ca2334467815702b6097c11187c51132159c32986e68acf06b477286a90cae238a112c1ad05663b9c17c8c5918aa0a8c3e0830d062a0a6446988cd1dca1aa40ee88e3119e1a5412f83210e7a1f1411241ef8b4e0a8c3e088c9035a0aac2b38c5518b219741b782f9056239bc1598ee70bd20e9c0ef86c31b9a093c77185690df6218408388e70df23ba45a4831505321aa40f746fb8b4e0dcc0d68cf915e60eac4f48267928600f20f7c1ad035e232c46688e311ce0b1413386ff0fbe07ba361c1df055619741b9808f21de095a2f4c567035a3b6c30d85e903bd186e1b990ee8bd308ec46482ab054619741b78567035a163c77182b1056639bc77385690926186c7748b49063242f42c98edd0bd20fc431d89a08c37163c37c90e912d621e443987fd11260e1430d83930c76173c2e5859d16e919762b381ad03be0924771827504ee0aac15187c105620acc73785690b3606b477388c90bd2172c2e48edb09b60eac3548cf917da3ba437c88e7123e005c46245e98926172c2e483930d221f1a2b3c59f054623240ef83350566159c1b782971151159e2cf827704e2172c2e4890b0327136c60640d581c603540c942c38a9a115a06ac0d503ee0b0c261c27103bd0b0e06a81f7150a0b0a192c45708aa13342a884b4858703540fb85a3039e2d0400881cd0152242c15184c3165a0acc14482c31eaa3d7c72c8d0f073e40dc08382fd85623a3a161c28904ba0d543e0867b0ad2077c13b856707260ac4142865d0bd2238c492896d123a2514286897503420b0c39082fd064a2cba32ece8d1ae637dc6868fcd1cad17a63498e531a12197474445678ace17a43498d091be622cc6b745e992da253c48e850d0b5a34222b3cd731bee22cc686450d91c6230c00b891c87eb258448b85ab12bd035615188c90bd20a1c196836f061e03540ee82bf8b4607320e1c4b50a3903560ef82bf002200142f4828711920a8c196836f061e03545b384c30626413c7bb82b105f60dcc0e1859907ea115c22a81f5099a15142ec847f01ba02b484b43f59962152c284857d01ba02b42ec8416857f17a414388c905460cb41b7828f861e05862d181d281ab17a414388c905460cb41b7830f16ce130c189904f1eee0be459982b105660bec3e080d508ae11540fa8c6f099a058414780db0aea10fc1c684b482c302cc05a804d0a8a037206ad04f050e32c40b080d5016602d4026850d01b9035614780db01aa15f42ba801117120fd2147c1ad116236dc6f98ce31bf237ec6fb86931242238c4ba893111f2230c49d82bf020e1bec12f805b0ace0a3a32ec107206d17a646482a3052e27720c9c0e30546064c261c2b305831aac649824189ae114a0c9c2b301c6064c1518373058217642cc85a104820d74150424186e60b042ec8599035a3b9c77088170d261f0447181930546090448e82c3119206b40d781df05560ac4015836f1cde249417c826710c2089408387b70f8509060d68ee71dc20dcc16085d90b32205c349860903260a8c46481af05560a140ee836f1002251449882f9124a097c19082250f7e0902160c1ad1dc6064c1448ee71dc20a8c464858f05560a142b485e907de0b04261836f0d861b6c30986f91dd2176c36c85030dd2138c7558edd1dca1c9483e865c8c2725d44a885a90b5e184c4b846c3835a3b8c773840b1dd21be44ba89510b5216bc49786138502247a261c1ad1dc63b9c18c82991dca1a4c4ba86f91dd2102e2ed8c18858306b477081930bd20aac1588ee705462324205836f20d20c6418a860317f60b0422b84530a96) (q (ReplayFast.packedGroup 6 0x112206ac2b305560a8c46480e30536169406a81fd03ee1aac1b784d7028319e4080c313050d035646482ab01c60a8c06a40e385660a8c46486a70d522a940fe859f09b6172c06d8b230b31036e15582a311920a5c06d406b800223240d788611c8601ac149829b052e038c15582b1056605ec1b78e2d02ca396435481f7091e185426d891b1296237400e8cea81c7038c729886100d60a6c72b8297052606bc721800111920aac15882b306de38b472c81f7091e1a4c4b4836d03be185413a850d19d5038e430806b052e0a4c0d78e43119207f42cf85c90556036e594836f11fa31aa035c28701c6036c000844300d6395c1b085e302022582035c0e3035e390c15580db00d6218446485a5209e0c4c1b781f7115104060718e59000206bc72180db10c2110c329845f0d260d844558e5303fa167c6188ac50b91038e0d782b31c85036e72c869100d606bc721886101b607f40fb86ab0d4e135c1438219065a0c4c60340db90c201ac0d78e430002232415882ab1c5a123c3418879104611242f180d58462242a035c1af0546390a033c1ad03fe080467c81591dc1006e1ce85b71ee60e12000c1af035a03547698001051600040d781ad01aa3b4c16782cd054e3c2c00d8f0500ce3c2434988e3054a294c007815b19f5019e0d780d5035a3b4c000829305960a9452982cd059e006c78285a50176413c48590731c86116467d85f1020e17dc03588e2800306bc06a801b1e0a06b476980e30002040422c80671e120a6c0b88471050e0ad4007903519f6413c1cf81590fd61fb47bf8fd501b6115c23784811621036e36d82dd035e163c27186cb0d823c32033c141051206bc06a81ad1da6390c080845900363c1400082b51e162d94435877301d604143f88067052e3f8c1bd81590726036a0a0c653020200040d780d500363c140d68ed301c60ad478582c10d26050422b81450a46003c23f8cfb09aa0e7c4a7414581aa06bc0d68ed3119200042d18b60828306bc06a801b1e0a038c24084a7137e3bfc43c83991761040600081af01aa006c78281ad1da6038c22984a90902129c1608eff07320e143fa8f9706f602ec58140db99f6003c080400181aa019c07182bb0002115c22a845901b500060d780d500ce0aec72181ad1da6038c000868b089e036c2368f0901770a6c2d2867680d716ac470400181c6114c0d780d500ce02ec7218a5300363c140d68ed3119201ac4e8851d09aa000414b8fe301ca33ec080c20700750396083839f11a9000606a8a5300ce0aec05d81af1c8601ac33d828719620002035c1af01aa038c229801b1e0a06b4769800f19f6041c1cf88d5076a1354494400181c60a1c0d780d508a611642718067035a3b4c46480010b1e2744784851d0972135c26a806b20aa05040a48fe31e02272c2d983db07c202146b0406b850e01ac071828708a611642718067035e035400d8f0518ca31a4000858f1fc60bdc35786cd0d963c0430988b50b660cac2a3870107ba0f7c45240db835e035400d8f0501c612042528eff073240ea05dc11b01c501ae0d781ad01aa0a3c769406781c6019c156811a80cf035403382ad14a5019e05d8351035e035400d8f05035a3b4c0718373065a0abc1438f0b05820a6c7218f0900ce036c3498cfb13d2238c0078d611f5e01ac0b680e481770cdc0d781ad01aa3b4c19682af050e02ec14d8f0881cb06bc06a801b1e0a06b476988c901e223d415789d119263c2c784869311f1036e1aa8351035e035400d8f05035a3b4c0718ddf01b60394177828705360cd415783371e123c2c16080bb0d2624c4049809f118604b44aa40e5835e03546b08ddf01c63acc84f816d11d1036e06a81af1bbe06b4769806719f6003c07188c91f623acc84f8177055e274478480bb835e035400d8f0501c63c2c16088fa80cf0d540d780d5003606b47698015020e086c4658067115a02ec6ef80b90186358205dc1af01aa06b476980c306a2035407181af1ac201ac5c588c680d703540d7815502ae3acc17780511669019e0d780d500363c1400a8355035a3b4c071837300d6318406e817900cd01ae1db80db00cf238421f85ad11a9006e0d781ad01aa3b4c07180bb050e0a4c1b980e50036002c080820f1726087c08d8035007602dc03583931ac2019c780411b85fe046a080c0d5035e040477f80e514a606b476980bb050e0a6c7848e430512190c67d413999920e12080c0d501ca294c0d781ad1da6038c05d828705363c2472182890b3e0dcc2cc8b2119f6041c236903711da0e4c3b6838f0ef2276200dca53035e06b4769829b1e12390c14982890b3e003c00881c119f6045c08388cb206e006c1c988ad02f2172a072c0d5035e06b476980e301760a1c14d8f091c8604040078cfb0272120425380e51dfd040608081af035a035476980e301760a1c1498297055a3f8c10482b50536167c0e7827d028a2dd42e4414582060bfc28e4101835e06b406a8ed301c602ec1438293052e0ab47f182091c860a242cf8373119200040ba80fd0202088c22b845319f6138c22c81390016073c0a2822b1d6635847d581570edd04e6071845308b206bc0d680d51da602ec1438293052e0ab47f1820905363c247218289002207146b0851d09ce135c26a8eff0b9e0e6c1419037122622da072cb1520721aca05dc0d5035e) (ReplayFast.packedGroup 6 0x45aa425d80022d62112c0010e5d088e0008fbc83e300047ce41ef80023f1a0d7c001100506b60008fa882f300044f94171800221020b6c0010b21059600087d080070004001416380021cca09fc0011f0904c61fd83868213000442f40f98736038a072cb9b073e3232035c1ab034a01aa071c00117a1037e0d581a9006d01be03485870af206941af858b06ae01ba06dc0010e7103560008fbe80ff42fc5d4839b195101be16f82f680d729e4035899f013e2642035c1ab034a1d72033c21f07b6162c2c083ed046a179c2fc85f300fe01bc035806718ad02fe2bc81ab034a162c05680af049e1042033d00100aa06ac0d2859900ce035405f824f015902fe304858b0b0e0ecc2bc81ab034a104c0b18903117225344a38095017d03562bc858b06d20d5c20889b104ae077c0f0816317f901ae2c0858b07da01fc2f985f9046a0f6c62b821f06ca0d7c1b4835700d6084c7f18b9b130a0e7c1c985cb191901ae10f8067835606a436e403b961a2d92000c1af000201ac03380d5054a0b3415382cf14a600ec78580e3091e106467d40d581ca03e40d781ad00ce3b4c03580010886118406d80df06c222ac098859901aa2c8460684e702110356072806b0002110c06f83610262036c0d7806708c203e478581ad1da6258406a829701c606bc0d680671da633ec08482ad1fc6082448b84e70b92047c14188d9002e22fa098c06b000206bc03384611e163bfc01d848b06da256206ac06b0002110c06f836100ce06bc78480db08c2039407c81ad1da60a1c5558939065a05b432b801112ca358409f831301aa1f2408f8eb30af62b0437a40df81b600040d7806701ca03e40d68ed308860a6c1438aab065a33ec15d80df209e02ec098852d073611dc2738efe81bf06bc03381ad1da60a6c4648001050e0b1c0088d61155601ac230844318ba1a840b284770a5614bc06f83e11e01037e03588d7126e037c4784165835e06b40338ed305362324163801104320354189844081b700040d7806700d6118407281ad1da6232478280db05360a1c163800f19f60e7c09890351576135c4a44131835e06b40338ed3053623240008287058e00440358443209e02ec296831308ee05cc26c84d511dd036e0d780671e0a036c78540f980ce06bc78581ad1da616942cf8f0501b71a9c06d40e5835e06b40338ed300d6000422182b514a603e4230828702ca3bfc07285a50b3e0d8408483230a7a1ab406a896102622cca072c067035e0ad452980f902ca3bfc000828700d6118415781ad1da6110c0b6800f19f6045c08483612132284423b8f050afa0eec072416d835e06b40338ed31192074c7e981d082cb01ac0008461035e06b40338ed30cc612ac67d8f0502b7167c55540f981f2019c0d782af035a3b4c14b8fe304ba0004035829b1e12118c15a8a530cf6110c1b08961021200541038917058a07b43dc813111063bfc1ff84ab072e1a62098c1af035a019c7698207122e003c15a8b8106463c1429e85ab006a0a0c4af410980ce294c03581af19f6045c0f740f9800201ac03381af035a3b4c14d8f0908c60a2415a8a530d22197c43587f110461d841838efe81c706bc03381ad1da6003c07180db1e0a167c55c40e3835e06b40338ed3053605c206dc06b000206bc03384610886038c784403b80d600040d7806708c23c2c0d68ed31dfe122c224881d1efe2c541c28cfb07260e640078f05041e00ea06bc2d7005d035603588d91272037c479406780d6000422182b10566035406b8e8f00ce036c7468e8908c6038e349836112c1019e15982b101ae3a3c03380d50002110c14d80bb209e14b423b813109aa089c1c78e891d060e64245894a81af019c06a82b305620aac151806b0002110c46480e305362adc2d280bb1522413c08b84590a5a035c224881d0ef203e4083829d1a1211dc09884ab09aa0e3c68140d780d600044648481091e123479b8d0f1aea0e446249099020e227c06b8fad1bf1038e15982b1054601ac000844301b6038c240848f091a3d547af8f3708c6042408b8d0f020e0d8446c41098722036c03380d50002110c0fd8b0f06c23e541fa40e381c6019c00081090892207440d87791f2e03e4082872306b1042603584610001038e06d82b300d6000407184191a19038e035800108c6112440e877901f2041c687815b1a11036e03380d505560a8c46481fd0b3e172406d82311861019e15982b100d6000422181ad1dce39bc24780671dc2038c7728463089220743bc80f9020e33e455884b306c22562071c1ad05663b9c00082b11cde123c0358653021220740714109835a019c77082b31dce00041588e6f091e01ac22181af0ef221c407c86830212132c083869b19f2220c55882050f7212cc0f8891a80cf0acc0d68ee700020ac4737848f02b6205c0d682b31dce00041588e6f091e056c772806b00ce11840358001035a112440e877901f2041c67c800d1abe22541f08edc82b701ac000846310b5019e03381ad056239bc1598ee70002123c22c844910363e5c22184ab06f63b6c1c99099028b0e3c1c685510961019e15981ad1dce00041588e6f091e035415582a300d6232433b829906de11844ac844906da206c46c8f97020e0dec03387a319f1035615982b100d600040d6869101aa3b9c737848f0d0621e441180e388c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1be0d281a700be025402e8a0280d701ac02e862480d706ac0d3899b00c2261a00bc017056601bc0d581a5034e01ac05f837301c20c0c0288faf015e05340e483ef09c61e542cc85d106223202070c0bf06e617a403740bf80d60384037861100d6038400b806f017e00242f440e18af206940d3858106061414038c051029901ae03780170b0e15e42c582b100d60dc403884b107220f6420b407180d601c41b880e080e3052400b806b06e201bc7d2836506be0da41ab81bd037e002c03884570902301c3e9825d1735038600b806f06d20d5c0ef83d904ad01ae00b82b10fa601ac0708bd31852309c61583f3136604fa070c06f002e0ac403585870af212d42c584131f4a069c0e283f50aee2e945c68ba7171e0fcc4be8a5701c221f22bbc3f50fa615dc6058bcf07e604fa2bbc3f5020e25f45ef43f5891a124c66241c597422f8c6578c09194e041c247897c8293005c1588c2080d701bc00b85790fa6162c209806a80e30dcc03781bb050e05242cc406b86e60ac47d285870b160da41ab83b307b2095c65b807f00d62f8c5e98bf509262f4c5c6825d179d005e00b806f038a01c2078c9bf010b21dc0d6401780e2005c1fa80850aee319a042c03f07ea0da41ab82530af2162c20881a5035232046488c7b18420fcc04289e314f603c409f4577834a06a408184811922049c63d43f5835606942bc858b08220da41ab8253136d05260a486cf0605071600483d880e3005c2c38579035606940d480710aee071405689b10c5a040c15a86550959071600b8c7b0aee320403881ab034a069c05680af0c5a07140a685e106e6308461e8c051912123423083f4838b15e42c081c50caa141a0e2c1a5034e052c0e2865586e61782321c23b160d18960d281a7146a024c50746158706000c3ff4613901207c22bbc0170af2162c2098357021601c40378c8118f62f7c3098235035606945de857707c21e6a2bbc5d90aed184e30983f3034a069c0498a0f046a2ef42ec805d0aee2a82309c3f3046a06ac4d181a7146a2ef42ec805d15fa15de2f9863480e3005c037857906ca06ac0d3835f0b160da41ab81a90822094c4d88235190232447f18c7b17be2ef42ea8071047e28d44d180b900ba2e6c2bb800f135518461b885e8860715e41af858106ae0c0a2fbc37107b1005e037801706e232441ecc5d9134d03960d581a5081a02ba00bc37100de15e41af858106ae039400b8051134e176c181c2f70a1201a200bc01717bd039600b836906ae182412981ab034a02b45ef401786d20d5c30482530af2162c0478417060617dc4f7801700d2039417a83d8802f15e42c08507002e2b022fbc3030af2162c304808f082e27bc1ab85790c12162c047841706d2094c2c0850501ca320464484eb194117a62ed89a68bc3269c0374303860615e42c58609011e105c1b4835704a606940d4866f002e040c2408287038a03941ec82f50bc23ecc6368c7109d631d22f0c7b110ee326c8748ca087b3320464484ed187907162bc85810a0e0bd4282401780de06ac0d481c5037600d400b430386ae0d9415d408586ca0d7c1b483570109005e2bc858b0c12023c20b836906ae094c1b2835f19022e6c7f183f7047e005a042c23f1fc5005e0d581a913c6268c00b8abc80df019c1b4835f047206ac0d385e900de0214004804f1fca16aa072c1ab034a1e2c4e0407187e20fdc5f1406f800e03940378795190217a4003836906be08e4006800501ca01bc271821f21de01542bc858b0b020c0c4bd859917ee17442f285e10bee0f6420b83910a0a120422784a50ce21a446488c9b00e232821ecc1ab034a02bc05683ef071208ec1ec8845100e324464d8b3f194117de1c685cb07de07841ec88051f4e06d462b43038bd2001c1b4835f04720034072806f0b0e15e41b2858b0b020c0c2cc8bf70bc2141428e84a505660ecc10985ca86070d941b4835f047217a4003800d000a039403784e3043e2e6c87785870af206ac0d2858b0b021aa42fb85ab0a0a04843c9851d090217e42f085c70b920e4c1d9838903c219bc057861106063242308cbff04ba306a181c67f036a0c0c3d483f710d117e600385988bef001c5fb406f86d20d7c11c8bf700dd03961b4835f0472003402a85870b160eec07280908bd3019c1b4835f047201542c383650356069c2c58581035216842cd86ad0bee0214006821d077611fc15080910bd2317c6638ba9181e0a3423689e7003a277a2f4c36506be0a840d381a9073e2e5c5d78b8f0bd20a3459385af13bd17de1b4835f0b42087c1b28357007e315c64a8625180d17a62368b8f03d60e7c5618659159d179e1f983828b5715e42c0850900dd164623680d4800300044e44499800212622b0c0010ac101ee000807a878b00041e2458f80021e0a2c2c0011401159e000874a8653000419443e780020f9a2b2c00112cd151e00088468a47000447b450d8002286a268c0010b0913360008a0a8973000444243cb80020f2a254c001208d11060008f8a8837000465c441980021f9a1fac0010ac90ee600083b8869700041a5434f80020d3a1acc00116f104460008110868700041a1432b80021cea170c00105c10c8e0008fb68623000457042c780022d8a162c001083501c60008070853b000439a4291800221fa046c0010119071e00081c6851f) (ReplayFast.packedGroup 6 0x1a841f1476f8a9e065a26fc331033103f607e855b03290b6e26f82db0d511db6186832f06dd1d9632290428ebb164c5bb474b8c5a33ca39ec43517591cee2cd8a468e73113c33c47379cf63a042458e7c8e6b18b41c143c182ca3dfc7c883c107051cce1cd80228e5f100c1f14725866e065a380cb051df211b471e46ff8fb2178c7a546fb84f217fa373c6450bf91b762fe827d04711b3e169811686cb055c1b2411f8206136408f4543831a040a273d01308de129c2a184e70a9610ac62484f907c51b262a7855508ad1b0e7b78fcb01f51b062e985888a6b07fc101836e863f14d418f90068d6317743cb442b88a610ac22b469b86e62fda34cc3ab00711a5627583108cff0e641bb445189c61142337c30d06dd19ae0f4908a8cbb166c7704017802e274232bc01711fd17b600b8b908b8b005c59445bd802e2c721a3c017068d16ae00b8aa487d7005c1f5458d802e254a2c5c0171315161e00b88a08b03005c44f4427802e109a115c01704550bee00b82fa8463005c1184579802e3f4a015c0170055150e00b8be08a37005c5ec44b7802e2e7a242c017168910a600b842887cb005c40043e3802e16321b7c01706dd0f5e2528457094a0c0a1abc04900050c0e00b83910a96312425b41d7890226fa0d5c0510322403a0d3c37d034b3e5c0bc411f859a047a0cdc5d50621062631685ec830f0fc412c4069801e2e4a033c39901c5005e00b879500d2146a00bc067002e0f6c0eb40678b02162c00b83ed034a069c033804f13c2320403380690f2a138c00b83db030e0f5c2eb8ca0830f019c03487950c25019e2c0858b002e0fb42d58c950b16160400b85db00ce0fb4181902680df0f6c06a4069802e161c2bc81a50b16160416f83ec80bb123409f401786ae01bc0c381890d5e01a42c3819b0b0216f41f083e307ca2e146218c0b002e01742bb800308fe32f4412902308da32cc22489f10a86121427a405d835601722decc050312164400b8577192906ae0d581a5034e16f4506805b132516f60d581a5034e018402f897e80df062400b8577002e0d5c021806f07c232540ebc591180901be2c3858108fe010c0d581a7181632f4037815708da075c4c445778b422a8a0c4c18906af06ac0d385771779062602a835719020f840c485bd09c632041f08ca10bae01540c4829c8b7b115422c80d486af32040c48ca1191213ac1ab44c98ba60caa256c48f0c4901760d581a5034e29cc501805d13190da62cd85cc86af32841ab8bbc86cb05dc7eb81f086bf0fbc188435799020f842eb829c867b0e4c07143038012001c26442bf872629fa0ebc05f1451072e32b89f8838b1204229406980d230820d4c04501b5006600c80e881c31d3411140df808e13bc312409788c24252048c1e5036d01fe28c81d680e30fdc035c5d514b901a6640806900d601342c5857901c2161c0d282df0352040c240803f00e219bc63d82e117bd01c661e8071191101a60348bbc80d70ad4034801700d613245de406b812e01ac0d281a701c2053403485870af243d42568455000e0c0c2c3858b0b020ecc23f85db01221e7c03f4097834a069c070814d0a3601a400b81a90cde040c24080df0356069c04b8089180a32241ed80e588c2035206fc1ab034e2f046598089140e302a04bcbb9178601c6276862480d701a4038837100d501c60d481a502060ad403485870af212b41b9806b801600345de406981c2161c2bc81ab034a16041b48357035201ac081807106060ac415a8069136202b419e82530bba039436884ad06e61154335847e80d30384034806b00e20ac40e281a503520a1415a83030206025c2c3857906ca06ac2c08369000a002406f8035042a0eac61f85c50b7a12b436489bb08a901c60d281a700e1071602a8189012e0d941af836906ae3f8c5cd8c5702c307940de406b80aa025c2c5858107da0ac40358bdf19020f841b483650426315c1b281ab06be0da41ab8fe31736079405c899680d72f7c0d481a502060ad41b48357056209442c0858b00aa0fb400b857900d6429c2098417071243bc0e240978562005c0708069012e003c1428160812f06940d380e10396053404b41cb802e0384034836506d2001414281d30396167c10d4097802e0d941b4865d012e086c15f409786ae0c0c00b8579035606942c5858106d2167c0e98005000e00447ee83ed04a602b420b80968cbb038414280688c871fec43b89be8a33036c3d943f5945201744ce409797be2ef4035c1ab034a069c035879b012e2b9402d8a32812f024c04b8aa081c306940d480e1020612041fa44f39f6a06b21fac79509c6189464440e1990219bc00b82b10f2a138c0d2858b06d20d5c0d48c7b01c213cc1288bdf0c8614641fa46438356069c1ed806b01122ef2070c35706ca0d7c15883691fc619bc63d8795034a06a408184810c8600140708b9b073602fa32ac0db0e6d190e0d581a5015a190c057462d9efe0592312c149089904de09b878f03e117862cf8a368aef005c04445198902040a1fac3f310ce3e641e941c983ca09ba0e2c36503560da40d489c2837f17541f88848837b1d94112414980062092070c1ab035200d401b81e10726060a05fc0030a3102561f0859080df32f42c88c0a80d706ac0d2806b00de0254030898d013e266204ac1ab034a069c4c0809f12fd)) (q (ReplayFast.packedGroup 6 0x21c47da88568a430ee429048d983de1dc447648d78092036a26dc4eb09b5235622c80810dfd01e64f5833900f119e633987390cf123363498afb137d225614f820d04120dba323c6470bf9216e42d828690d31a742ce86b70b9a1f7621e83b28acb01141f085648cff0e6433f8fe707091f0e5c380808f63167450847938baa23323c1c2cb112906ae2ba81aa8e6f174c530421b86a6086a386c2b30f611b9e2cd86e68e0f0bbc59a432f865e08c2375c00f13ad1aae2ce89ec8d430b2c3c94671881a0e32337c52510d115fe293857e8b7b156c52045298a52321a14fc29f0de60b9a2bdd08703bd154e246835889e71e8c50944af895e16f226dc4f3089912162a885530c61101e1f48086868f10cc2e541bb815e103c0dd433f88c21262198c2830fb9098e39b82631e2e12347934263891e124c78841bb880e0f8a0cbc54f0662051c0cb40fd8aa626d2040c4bf0f86235c2d086e90ce20b541b9808101fa06ec2ed86d70da61534283857b0afa149435585fd0e0a09f432841bb850a1f0a07ec6e90f86168433882d511ae0c5407e827d06de0bc407e86e90c8a29f420540fd8dd21f0c2d0867105aa235c2ed85fd01fa2e5411880c30b9610dc1f685250dd60ccc23d40fd8dd2176c2d085fd0ce21a8453e808111ae1f0c16a80fd0376098c2e583ad067e109c1f685710a4a26e219fc5a10dd219c42ed85fd0f86235c350831506aa08e41f5870d068e1b4a131c8d70dd2176c2d085fd0ce21a843e18fed11aa0faa0ddc5db0bfa06ec2e583e51fda0fac196870d0da506ee1b8900a81fb1ba42ed85a10bfa0dc418a81bb152a3fb407e84da8377109c11783eb04c6152c33740fd8bb616840038009062a08e47f6835504e2172c01a863304d21c2485280fd015902063e188d7062a1684374867105aa176c24285fd0e0e1e0c19f831507ca06ec040433f8b421ba433887c305aa235c18a85db090a17f43838783067e020421383ed05ea1baa19fc0090462030c83c8333067e052a040c00906aa0ccc19f82390102052a3c1c5db0dd21b4c23d82f30a4a109c1f647078dd2176c2d086710f860b5446b8315090a1c1c17a86d28e0f176c2fe843707d2160c16a870707ca172c34486aa8e0f0b543838b1b0d5512162ed86e904fa12141b786d70da61c2c386870709f61e0c2c1864b0d551e0e3c1865091af168437486710bb617fc3e182850dae1b4c2a683390d121c5c32488c88cdf11ec61b870d0cdd23562ed86e911aa153414286d291ab0a1461b48d387f6174c316838691a312941c548cf976205b2466c3f116f62dfa465c549096a15ec28448c9852a0a641b748c7801a2b8a336c50320462b0417a866d1ef61b5419c85dd21b215a2051c047014523163f88823060d230e2778a3f2139067e0cf8a9f15362a72460c2d31ed9071e02283e1038d22fe2498107073a40b408644db8e7604ac21b84db076506163748184867702bc19d80b091730dcc31e48b7800a00da45ac2ed0da522ce316810c916307940f38d08915b17541fb8310895f15d42c184ae90db2fe481c8b72853b011414e4697851a2d940f3869710d922a6022832a8fa70e647e840978732025a3e1c5a114791dde0f3871c8e73135c81a42df86e6330c59e82df0c7914ee34e8593156a1734140821288f7176c56842df8b3616542c9817b0482405a0e6c36316ea164c3ae82810b99068e25381cc83431f0c5b2419f88c60a34585419d808604da08cc6cb0e7103d6218843f015d02961cc87df16e500960528529190e114c07a8393004a2e640d081a308b222b2055c559015614ea07ac47b18f20e3c052c8b108f631e42948c87094e307c24088a908f631e42948c87094e307c00a849f092a12040d0819f0346067407a87770e9a00841c987d311662f742c0840518fe01140258bbb187613e40b4811905be02944bc48b3809231fa3e9c47b071a31e223dc529190e00945cc847b0342068c1cd80210e9e1fac3e948a983420674454447b890211ea458c025173122be26784528d2b175c34a472f862e03dc4fe90068813102439748ad926a008223dc1a103460e6c23d80209157078438e45299806118429487710fde0df4294876b10361dd423081af08960f0c63f48a9844a1de407a48a58e9a1dda39ac3990e6922860268be8913f08240e7489986e63f7244ac2bb03ee0dba10dc3550556086a447c36f052e0a1a1b2c04106c922162c18ff8849701340c6824b06de12145db424b809a092c06380ac9107174c0b6487f894a1472439c5830af60fb21a3c30d068d21a62a5842f07c5218626d86a890bf167c2d5859890b70cb40e981d1059615e2424c4d71985211e0a48448908b13b4225804b029121061a8835d04a120a621a83e2902f1a4c5898164900f0a1460c4803815a1cf405a45df88b2177c318480190020e6467a480196d23b2a26fc14d09be05423f3c39f03d606dc61985b68fbf12043e9cfd906f51f462eb8f608f933f9c4df47c7894e0c0a3e2c65f0f8720d40bc47c18bae0d62181c30308ad00ae1438ac700551efe14087b985960dba3dbc7050bba18ca3d8c55b03162b0450c47a385e20ce436c479b86a20d7412b47978a96105a3cac04b0de3010c6b546e78bb21bc43734793865a15e23c7c009154d1e3602280d48f1716542e585c704e60b6616c836e8f07) (ReplayFast.packedGroup 6 0x1e840a181e7005204946ba845f118a1a4c43588790cbe0a3469882b1137e123c696414380521e84092879902861c7c69f4143918a213c43c88cc805300a43d081251266363c1668d8f028612141c78481084a1e9443889be890b363c34983930b6e21443d584248287363c349814310de26fc240838f072634e42368145851a15ac7e8414383c2079c6b181df05623e5c0a2838f0726050a0a2c8311b1e1a4c2c9848101e212ec2588145072616c431d84851b0217546c544bb8ae6134c26782671671109623a8d38869b20c47d3839f03d60d3484542cd99ae07ac85d8d3882873f4469c40298f42049432c80291aea115424f8495090212ec0f081eb0286125424085a1059a12dc2bf42cd892a12043e385a1084a00bc66d8cd10dca26fa017c3a5071a10d401e82cd005d10962be8d471aaa335426683a51a4e16041c641438b421e840a184f907c61c840a185a10f42049421284c119b61d6c66f44258f4204942c084030cfa109225dc1250f4219640148d7508aa12042d084bb09ee13e42bf475b8bae03c22bfc57f0e4336146c388f701e115fe2bf8d991aba075c372c3b910f515fe2eb857901e20ee46ad44bb824a196424f849507c61e840148d7508aa120425d866f0b02100c219842503ae21bc7d388350afe19f633e80f08aff16842c985090eb60a1c2bf87b48cfb050c321c8f71b0e17546ca4425824a1f1c2d08d4f1a56133421281431ab512ee0928659093e12541f187a11aea12043e385a1071a0e4c1d2843f087a19f425d86431a9d19f634981d70cb7406c2db464399b619f401f825d1a7912ee2d081432102410c09684259b3216146c9412d8d2612ec2db40299aea049432c87a10052120424f87c704ca04b422c89bf10de13a42628c40825b1a4c22c81b103ae21bc078883509d2196c14686db084a04b228fc6a10c0504b63e38d2d1a4613346978143025910962c989a909e604b647b8d4080531e8409286430cb21f1c24f84950b42169c0968d6505461b943f68f971012147c1c683a507c614bc014803f044500a613284810b42165400580290cfa109417d860f09bd19f66a78d5b0676241228fc51f17f60fb621783ec8a3f0e242d08d850f8e19f428f81e1050e077c46082668dcb0a8c22c87c706fa0dec1ed8393071a19f40f081df12861a06017803c8cfb0e342d08d8505561f1c132849f0cfa147c2a28805101a17b47d381b5043e180c7ca809d11ea366447b816c8cfb164c1438289036e1eac2bc8d990db21b5c84984030bd915e62eb81ae8a3f0e3415182ab0f8e099424f85a10a8a17b428f8c850af23db41b7809d04ea00f228fc3ef0c063e5404e88f505d2366412c8d5a825b116424f87c70b42169c0ea81e703b21ddc55f87b30512087c3f8828706fa0dec19683db07260aec1c68363059a0b2c01e8545025a17b4338851e8c87116409287c70f42190c6a88cdd0bf634fa321c1250f8e11642d087a10c861e8409281d710f221bc3f8883516ca0a340ac8cce8cb30c0c09246439a9e336c2fd8d3c8c170cb415d835b05ed154e1438b4705920d44150451788be123c42341438a06050a255c6ef21790496092851709561b94484881508be166c3b6848d105a0b1c1a18d828957182c28b81250b42154c6c682b11a9e1d8c25545538c16154c28b81250c860acc6c74643873219f415882b31aa1182e2a98125056635fa2a9c517024a154c6bc85a1056235f46a285df8d26117c2478ff115ba20722a9c517024a16841cc855302be0ac42da8d488aa70e646c682b10916353c436855308320f1c6c245178b4235cc28b8d750b360494321876d056235141cc85df0ffa1fc43ef83848bbf0e6415886930b26213c43c816d0b6218ec4df868109021bdc30584530bbe3532321c59b1ade35a42dac4930a7f190c5b943058fc640bc182401b83d6006a28bc2b302490d3e1cc834e824b04946b044bb909e21343f888770f920dea092c7a1024a29342d08d7d03ce1eb47d384751a6904963d08a4d0f5a20c47d387b30fe21cfc0f385a1073206dc1bd85b50b6e1c8432c8bc7024a06ba24dc6750ffd107656a849b137d04963f987ff07320e0c1c28bf914460dec29f841d024a145c25d8812920b1334695490380920fcc30a48ff8b2a164c4d38d5e91f7127c23983e291f3232447448f78bae35aa212c44f084a14bc0a846d58dae1b542ee909291eb0d441ae82eb11ca1b542ee856891e7122c0b68823216d23be63788ee91e3164c1b7880b0492077c3df89ae91df420c1c841438b260bd44778051028504ce22a828702660542477c2f50a061b5c5a1815091bf122c231884690ab0fcc42a414388aa115c14387cb02851db61588d4a8dcb166c6c443058cbe196c18286e4888b11141e946758e7e0762160c4530cea0b3c34582c08eb70a247c0880683af075c18142d185a21db2361c05101690376014843f01b9195622c89f4870f0d5446f409f8bb2166c3ad409d8a6a077a04dc09b0d8603ec7b8877b013a07ba04dc8ef0ffe0e1c04f809b0ca923be39f8c4d013302647b740858d26021434048e996920a8c1b748e787e2271a472c6d7050e0c64164836e91c70e6430a48e184220dba08bc2a3022d1dce3d4877311d9237e13f87a68a47370c0258de086af0d5c29148378f361b8235ec6bd106d237606d84b890af))) (q (q (ReplayFast.packedGroup 6 0x3b1a3f0c04906551c0e024885283af102440540cf893e12541f187c9048e033c63b41438ed2199c0eb8373097e0ac47608ebb1d8a39ac1cc8493207611640a1845283af1da43338ebd0fc2187476087031d7a0c2c1b984bf1d8a1e640eb48d181920cea3f0c373097e0c0c24087e091033b340788ece8fc33b040788ec48ed33afc3b4890d0cce3b1c3f08ebc904f0e6c45947e1922e3aec0b687fd06e60ac48778e6b11ce3b0a3b4cebf0ed23b1a3d0c20515651e6606d8878828330041d3830311f605023b4c90d06e20c0c87784811d86161476446bf95ba0592350c4810b091a761f183a310750c26184816c8ccf014c759454d88a6199c661450d807e0caa284c54d0f3112862e8832a87670fc40c440538942014c1d98ebd123e24c2250c3b300a61a8475e850909423af427585d70a19142649985d702da05c44118fd50652419422c848114fa27ac36d86f70d7d128641e8ed087830f041bc4431989a1f8218fc1e70861014e1d98eab00a60c7a215c9e91b8d0c7e48f8ebc80a71a841d98eab0856166c75e891700a60c7c32285d902f23e9c7cb84a1050e0abc42182f703c20c3c3b444a1851228c47cf431f9d7e3af448b83730b32059414e8f751efe2472029c6a107663aac215859b1d7a1a7402988b921de1f540958009000e0e4c0f083fd06f60de422c83db07c229f4355809f1aae0c7c565888080a70ecc3508ebf0b360dcc2cc80790942125c28482a7055e11cc02983e3075a192c55a407980f2115a215cebd122e3afc2528453085611643d088d0893700fc7c843b389360eca30ec5d51d85126e75e849b078914ee2cd869d0dd21f0c33982f10cd1126e22c845f01023b1221fc3e112dd0ece75f86a1121a3aac1d9843f05be120476081e71d76126c5b9443f9d7a3b040f38ebb1d8610c61cc83f109360e0a1d9c3d70d41084e413861c80a70dcc29d875b10d20ecc1098575086210dc21f8273056a06543a380b30026014c00549398bae222249bc48b0c49136e2eb84da926738dc489c46107891a863508933122522761f08045113924ce75e89331d9124d624090648a1b1434762493389d6175c0d68fb513e238d2498c4431d7a2d6c49844db8916136a498ceb10bae06b47da89f11c6512a61cc83c109511da639d8769013d24be22a88cb08a5244e3508ebd12263acc755891f922e247a490c3e117f1244e75e86a11d663afc7558ec90af21cfc48b8373053a43bc0ec8d53122607944f48cf0923b3b0c75d89131aa60fc47c4866119e1245e2eb8ec88d4324843508ebd123a245a490cec70d422474490429d87c20a747f587e892433aac75989211d7e3b047628ebb03ce24a61cc812c92433b04762892103ce2496428887b119924862588ec086830a241a0491f82ca3dd45268ec0923b1ba425f85a10cf20dcc14287c292370f8402280668d43243475e86a1122f3b1441ec45f07891a862cd85db0d36020437487c3065a2c5c175836f0c9a06142fe86a1084e20f42e5491394b63b0a41dc83b071d0f161e2834301aa0f3c4ed46698bb6020414a88c90cd219340c28c25084e3fb2486c69b1d7d24261f080d4920b0dc45fb472d85121cb2216c48b0859155e2ab841291ff116404048f9891e1c7a47ac2a311c308c4485471f8e3e43a2418c2ab11f11c6e0d78179138a1eac41884590e3606da460c20507561cea457c1df04760b1457c8584914b122c58a41938e76064c095489f91920a1a44ac48b073a41145b7488d851a1c7214fc29f112a0dbc32686b682bf0e6c0af488983ca210a365c5a505360a1c33c832d0d9621b637982f6865f07f4151829b12160a1c1978cb6909f0694359484d892604346648a388437263c22a808104351b1e58a8a650121142653e84550a4e1b1c28448219eee0dba28cc5191f6505660ac888d104120ee3e4838c906b157c818421b8a4e1422080c29b0b4a19e410d82b102021e0a417c59d0485205e3ea87650d222222409c4f716a513061f1840909811a7e57c862489b3136426a803684030dbc10082ba8b8f1a7c1d785c6825f04bc01b47ed87e2071a057c191015d1f8e85881528f9312542c047b58aae1c423d2cdb71d060fcc74247a1872627121c0c38106f51c9639281028f3b0e941f14799905e1a3a3b6c3350c6d1d8e6f7823f1e011d6e26a88ae8eb3344c0838e5c8e8f0d7413c879c8e4328e4452905a8e3f21e43be8a388cb72174349865a8d9b100c2ee86cd0c6210f41c646e58b36192c5bb467da022014441980af04ea2daa32fc48f051a118c57887588cb30f8c25b84a308ad18be3a38f9916fd14ae51c8f930eb111362268f93147111de29584768b6f223483845b1834a0de22bfc87110761a4c42e85b10dee18ec318456b88da069a0fcc89f06dd07de0fb81f906dd14fe151862e899f05ec1678861071d12ee40b8c4b01e10b6614d80bb050e1aac3518a8c828316745d582a305560dbc464814080c309e416c405f801e073a02dc05b1312017c528405b80b601844de44858916219a212c1e710850b3616588e08287120429f412591fe00a63cc81250f4200a40a1848503ce0f5c2128485059a1e92258c73f1499121615983d71ac50b367ba8a4c82870acc46287b3149a3582014c5a10f4200a40a181e7059a365c6b282b11a9e123c3b18ff1212a20742d78adc859b) (ReplayFast.packedGroup 6 0xff41934537800606f43f981e51a0a27a40d98d6a86cf166c727806b89da012c221806b1fba0d9c7268c4d126e209472c87e50a76395a035c04b0006203c72a806b120a3932288c0491e7512f60208d6a8897123417043cf879e0f347e244498f9a1f5a205c7f110460df41bd84490816112a222c17515cd108e1f080d508b2408c46a440b8a6e144425e842309e90dd61f98049078a000c48182e1101e0dd4222436b8c5e3952085c8d50789026e230889080e3026c085807102862b0414485190eee3d1c038814315820a243bb89131ca509ae40381278dd2049a085c09b00e2050c56082890eee3cf205ecc3701fa11ea04dc07102860bd456081d5017a026c0858071028614641358df10216158c6fa83f1031205946db8f7f056a2dfc2458df884d7026c1b5810b80e2050c17a8ac103aa042c05ed0ef0c8a179c05e82af0d621edc1358501108242943c5410b80e2050c085837f0a32075412a825b0816166c2ed83f31e9208fc49585988817166c2ed83f30092050c02e840b056a1664745823f1255102e56082f5098e0b2449a840a898f176c2f3879e821701c40a18ac105ea0754482859b0b123f7432285e7017a0abc358826b0f6e042c263809e817b241405e85508bcf176c33486e906721b4a2c4c9051e6617542c4409b80e2050c04d85199f92140c3368ac105ea1b5416481278dde0a8204dc09b1bdd02f605e81928137146479d80710286169c408809b1582049c14488ab0bcd026e246809a8bcf3f7474282b5055a179a093cf3f024e123424586599d0a191e15a8f428a3337bc2cd85191e7e0d9c79645e78cd2064a28cc07102861464398803f1e5a35ac1b2872d1a09066e1f8819a80d70fc4035401b8d26006a232c6550ffa11922a6c39b000602fc3f984811fb20c9a24ec563065511961de8fe716e510ae2ee88130b4210ac374845908e2035432c83db0c8d0f4e23784a709fa114c392811f19960d4c3b742ff80962512038c2ff00e20f4c232411388de129c27e81130a390bfe0388dee84430d9c252854d04410b7e0f281d88443129443f884908a504d625290f110fe114c2c187972049040e26b868e80e30484038909f093a011c35783d304420fcc2f38801128a0b842ea84811ea2114c22b82df08b204d47aa893b1ade253c1ed8e8902060a9415682ff084e15dc28e45e79ca60e6432a87fd0bcd08861e98220893b0f4c24e8071008e25143e38e890fab13343c8c48106051e262df8303093e130224ec3d3008e251a1e9c69b00e30f4c6f883d31456253403883d31e7628ac24e4551a1de43cc1348709110a429460687d4893b089448183931eea127439d81e103b1127649e8f4887a701c41e985511bde0d2c24e45519bde012c27689371bf111062ea8f9087a701c4023894508361ffc1e98440890b176c4aa44419e7a0b84242848d12a23d52109c3fb047e084a1e9c41b101e011c1e9841b104a04842208f410aa21e243c2c2b51d090f4e1f9890309da29741e9837506851a667a087871c9d15467a080471e86237c7274441810211645458f430a7612fa038c071088237c2069c00d215a0e8434c855101a6105a220c07108823cec7a386dd91ae19563d98a4c88832414797407180e20dac220846582420c2c4a28df2888301c46f7436b920a37b21b2c371207901c6038822111aa2112172c7e51ea5088602381b5928a3cf2038c905008e000c40781ef1f6a088c7cb80db0f523cb403885db1e6608843f2864503c23cd40da821f0309088679987e50e763cd41c9836a83930d9c6b841378102195409b417d8baa214a09bc5db186e1684374857705d61b7209ac1ef0f22088c3b584e306ca055c09b813505ba05f41438289039211041378fab01ce08840f18465021e1e14172472d8e5a2b024afc2f51656054a4acc48b16be118471c495788b202043804955919219240c244d9818a13624a9c393043e2bfc5754951856a3a220d9c157008607bc3b881f10eae06f423081e106f63eac07483930366018e0828063016e00f24a7c493099925364a28f4685b70b6c2e7449d856a36da089c49d02261c924a5c1490895252637482a0928f3cc44a2c1e70379250e0408f34927b011c28c493b808e03521d9c5d5076524d618c82a091cf239c1e683c720a524be2ea892e92670a243bb436b86d60202498c3e1008a10c2497c3f110011e4e229879308a9247e2eb87e0923b012425647938902138c3c94917892624365e5816c91f7124c12e48e780061ffc1118f970732288c195489b851209ba440c24717451a7e024869f0621202e34a816d07de208c49a839089a313ac268408d87c202320a1c1431d7a244c71a4667918a05b2233c467070611643fc845510122df20a1c6670285200609f876997de0c42071c39910a618541df80e28ccf0acc33341439d7e050c76344e988da0a3427482228857168422984a30435050e333876902863aac158880b125e116433382b11d7a245c21580331d7510ae1b98e6d1d96124c81d816d10020a743fe8d5910ce10aa405c66705560c0c2408ebd0ed2050c75589171d8203c444d8ebd122e0c0c24080f106e618f44058ebd122e0c0c24a849f0436116423983e3060612040d786bf034e27143d583db072616bc1c681b5036e10cc10f82890c0621b4143480b9da2161444041438286)) (q (ReplayFast.packedGroup 6 0x11047a88f3d0096394c3c3842b1ea505660658e87026e056418f84a500e2032c7a4852d1ada01ac26c452d8caa1fc449044fd9112341a18fc31f094b032c0118f4682b3032c79d413782b213f409b802300e214642968537094914ee3388a81081a0cee3ad906b093e0cea252ce8b1d1219c4540840d07261d6c24084a5093e3a3c29d8d43009a231c835833a8a7717741f083790fd615fc57b8e8c8a6f1f1c296435f89c60d7a296c0230a32050c17f8f30826f01c427e815901963d247978e870ce210341b8852d028601440c6806b01ea04da296c04b0196008c4a644fd89fa050c28c84fd0286032c797837100e201440658ac105ea3a1c0c68a690e5a052c27d872f1a0d13f627e82ff02b113f60ac85d50196008c27e435f8a3a1d6c1af838a89fb012c7a38e891e62129c23784e589c6114c22c822306223e5c1f787230715108e79d8f2d036b1f1c74241598a76032c011807102b2050c28c8f3a82b3196479d8f2d1d0a0dcc253846f08a613dc27e84591c9e1a5c0da8f41007e010c23885871ad6160406489e90162341411d8158875f02047a04327808a35ba172c5d51e622a047a8426d9ade27a468440cb81960b940d9826c85cb032c172826d0caa1ff440c42e5819609b403889450a6e010c7968d6b118e393c3038d0484db09b429d802300e20d2c0a18ac105ea2b1c144848d01de1b1c38e8d0903c20b941178d6e85cb110c1d7426d8a76008c038826d02862b041448f31084635bc4638e53116234242308773036d09b61dc882504d900a66bd80290f9e3642136cf310e820b92117c00d018a18aa065c26d064e139406581b385fe14da065c0231d1201c429680230366050c39680cb1a1106ce025822f03661892065c37f00a22b0417a8ac7031a0a241568a6913c21c7427d8501062e078450f836f1ade4044065806b15d61e3c07a841089cb0c9c022894509c914de0a189331581139619380230a6e394a193c26d0a7628ec1de426d864e09b401180710f0a14dc2a88371056a035c2728e888aa30ad4741426d84da0c9a29dc0231e7914b627184ed02860bd4534426d88c209b41e2852c8a6f1184011807100aa0f841be89db0fe613b43d58143158201bc14487191d1114b61b880231e863cf434b8405897e3d02136c461004601c47968f371e621a5c0f384e51e6a250c4328d030e721ba43398289080a29fc6b4839304d90c9e72783270046394c272c72d09b30bfc0a1440587c23cc420281e713490c9e727807109b20c9c67544d980e2015426c814300de38b226cc3e1088613b446a89da898f0fc4276844780960c42179c2f304a510fe24f869c881701141b340fd808a10fa048c9cd215a0eac07e40238046146404843cd808a350a1e3c3cd078e22ea09bc18d0cf90246048813700461cb46834091826e008c08581210d5e14a46828c831c9e1184560840b05121ea4048440588b2117c4a1426d84da2bac08281e109c9092e2ea87ec826f04dc01180710846092c5608289080a35b2125c023026e108c038802315820a2438e81e10496244c6994423808a108a1d7c04507c2235406a43439ada231c79743279c9a231c699413780e2008c1a18ac1051204dc19383af0e3a36040f0824b849627f2202c9fd1156092e062800d15820b2417a805104950ebe56082c90512118438e81e11ad600340628aeb0c560e4c077838182ba1962193cac105920a2417a80511a6e27f400680c50e3a0784125caeb0c560ebc1d6818d14d21e3c5a689e0826f2b0417a807100aa01bc79d82c91d0a176c2cd84c71e820a8441683150dde297a037c2f5158201440c690b3062e2782035cac105920ab412540238286008c025806b06e60e04497854d00de43bc685406f80d6008c1c0814306e601c44f4804b125e43bc0378d711eb2250472a402380d60e040a18071026e0dcc0218d6b13d234141cd81e507fa393c193802308b21fd42298481162904de0b08d0500d6050c1b9807113d201bc34c8d6a80df166c00187f3026e020403784fd08e2113c325858680d7050c0358f3b0096036c3d9844709b2191420244d98096036c521816c888f166c3e186e900de0bc4175864d162e0dba202cf6f03b208ec0f087b7032501be2ed80810dd2116403785fc870324141c040fd880a20ec252851b09ee14b42ed86d101fa1b5a1c0c06b0d363cba1b3c003101e0f8458c8feb01a90d0e4828f2c846f35ac2c781ae8367012c62687f3101e1ffc2768f911506288a0cfc00310b104be4a9876681af33b44f48d4280d7035c0a1806b0bc62112035c59d046e01aa06bc19f1c9e050c0388e8508c22414796848d07fe06cc29d8393008634146b5800d018a27a4575826d025e035c26c895a857f0a2415f419f82860d9c0cf8536846f13b4025814913e1067e0a184ed009611844ed83db07c208bc2cd8905033d08be4ed8c4d06860c4441287f30702111a0cfc4431ad2176c0cf8f350aee1f0c11b822f05e20a941b7453782860d9c03880ef0286118429b83711e5a06cc0218d6b0a7634142a88f3f0cb216260ae8a8b09160e4c40e887d10e20fbc40b453b83ca14ea2a8c2b51e5a3d0c0ae84991516122c1c9881d10fa2bac7ba86171ef106ce2308161189a06f468287f303c20dec0d9839315d635aa29bc4610a6e010c6b589e91a0a07944828f2d0a77) (q (ReplayFast.packedGroup 6 0x3541eb82ab054600bc07b81018b16040447a40f781aa15c4017826504ae0c0c24a87c707ae14f415182ab093e168429380f7043611cc1f183a5071a417c21a84330c0600f4379853481ef0c0c3e582a3093e12543e381b300ee09d41f1838d086a129407b4257805e0f5c132830309021f1c3a082570a250bfe74885851d15095e017874105fe16841eb82650606120429782430ba20c0c24083d70092095c1b3cd0f04ba396212bc04903fe09743128e3883ff342c2c28d10805f00bc3088256805f095c13280d50606127c24a87c707ae176c1b3838903fe00bc25b83e309be13ca1c4c2a30556164c1b78319100d0d9e1eb8265060612043e3836709863a3c527838889870d9c181825707ae0dc432681430096099424087d50ac6130c674825d1b59130e0788df886cf095c18183710c9a050c24087c70ae2139a12bc26501aa0aac18184810f8e0f5c2b8837104ae269c2d185d10dd60d9c16fc0c303e60a5c0fb425784ae099418184810f8e0f5c17f814309860b7c3ea84d885bf0b7c6fc44c38baa175c261425784ca035418184810f8e0f5c2b8837104ae269c2d186170ba21bac1b3c40308560d9c26cc4e91d1d0d9e201836709b2396412e809519b91366733825d1a3d0d9e078831f0b0a0d9c6cc431f9a3a097473242578606127c12b8275071a105c82f909708660c7a12bc3030556127c24a825709b20e3212bc41720be425c219825689d303c475185851d5110261ae8836880701140248d2485bf03c471185851c55099657b826483af20c440981d684cb035415182ab060612542b8837105be17747ee84c108060d741758c850dde16ec27b878904c9100e15182ab060612541b782a10a8219241248287080610240ef84df17f6147a260cb4110410b7e06a857106e20f643e781350616050c16f87c70bae0d143ea8e9085bf0bfc18184810f8e0f5c16f87d5071239d475384e91c610e260788e8c85bf0b7c6d78e291bb62504036812485bf03c43104265a006188a09ac7c707ae0c0c24a82ab05461f3c4788c850f964154174853d06320c5c09a9003029e13e4311422186de092404e41358606127c24a87c700ee130413a857d05be40cc45b40d586e20e2425f838901aa088409a41098a063f2417a90930db1035606a85fd1bbd03561b88389097e0e2406a87c706e2115428d86cd0bd2154a06ac38906e20c0c3e385dd08b209943d18b4705ba193429186311cf2377c08480d507860caa326c5e90a3118c61ec81428c530a2442d462583d60e7c38d4623871e0e3424a84088c43376414e88868c2f00447d846078bae3d5a228c45908a117f61ab8f068b4f175c78645718ae2169c2f3c59f06e207f41d381df07ae0cbc1518599181a172459182970b89169e482837113fe036c8778f0d11063c1a291c0490a4515c62d3869b05fd04060fe810085bf15c416f4095808a0252100c2cb0401170e13f874687470e8c37245bb8f4623922dcc28d0f790e1e139838689bf15c426f4593855623a22c3c04b14b115fe1b98b3c8aa30dcc00544af86e620fa0c2c5db0309113e22784ae85a309cc16840238362008a29fc3e10f1914de0d98303087f125421f447d809205f217fc2ff1e0a0ac4181848109ce11f40a144e79be61334744447d88fa0aac15183030f960f5c1b98df300922cf431e8f5311e20ba482a83171ca6052c04a804f1add11f618183d709023d5c7a885851ea90bfe17f83899bbe247c78642ff87ae23bc0a082ff07ae23bc0a0830309023ba477185851dcd05061d383d706060504606838885ff0bfc0a184e71bf60c0c24083d708f9139e1818481099a0f5c273851285ff0c0c24083d705fe14be6fd847d9bf216146fa42ff85560a8c181849f074e0f5c273804908fa0e3417f8417086620bc60685cf03c2080444d905488fb0aac1518303093e0e9c1eb83a307c606cc5fd84df181a11f217fc38d082e10cc17f875c8a273a4474585851d1d0b7e27c82df08a911f623e85c30c9a144a23ec59b0c06172464284271661095e297879b04ae09c423e452f83be1b7c1ae827908f914b62938bfb09be180a293cc85084e08e4138809c89bf149c2f6845489b30eec2be84df03be1b7c13c835d09b1137e1dd857d0f36095c13884d98dea400a1c4c4d90712137c3148c1289bf0e240ef84df0b76188412144df8eba18ca26cc38d09b216e42e182430c46077a26cd0890c6207742c985c889873a942668e2685ff0aac15182fe81ef0a1c07b811b116e052a252c2ab05460ba429a8680863f0aac18f82871056180c32b83e503bd10ae21584410b0a3a8468d825d1cc5110674f8e6104ba3462215ce9d1a2e097472f427585560a8c18187cb093e125415883a507c613e422a852f029e137c17482fb000a027413a853e863f0a8c17482fb0dea180c13c84c285ff16742e582010532415216fc52f09bd06ce27c8b52826f008c76e40cb8baa3b8a038c0231dbd007e083801e804704dc065851902860dcc0388023128a06cc0218d6b13d2393c4758d048197008c06581b31e75008e2528519028601c40118f3d0096394c06d87b305fe0dcc16f826c85ff012c3c383e11ea623fc4b7415987c2019a09bc159004614640a181371d120bfc7424137826e05642328519028601c40118f3d00960dcc18f854d04d90c7e79e804b056a) (ReplayFast.packedGroup 6 0x39ba19dc33b05ff00fc0de414182820e8c34d830309020dc48778f0d0b0a3c1a0a0c33d07461a6c0148303087e120415588ef09b205040b5814305fe07fc26f836c82d7014427c82e902d6054226fc04b04ba036c72d88831ca9136615182010a720dba262c60b0aa512ee2728456819f00a415582a3060606cc067849585f6227a160c02905560c0c026849507aa15f426f82c08963352c0788d4e892b00a40268495093e1f2446883e286770cec01444a199b603c466c43d5848e0e1c0ef43a380520e8c7698ee1060600c42408ee31dba175407885851dca12c477443a3867a00a41d18e791d123a146768303006207ac2408a4f0976144c2588e8c87470cf41d184c500520f5426a84a1060600c424084d909cd128678284a11c85139e7a88e55094312842f744d982da1df451c85851cb513562d3803104c913163c8802919f600c40ff43a3867a14641d181428963204c0678830874700a41d184b10062130e67d8f051ac2159478044b18962342c6b88f510aca3cfa258c4b10baa0f52258c16d07ce159c6b543a38052013429d83d500960e8c6858f510e5639521d1c3d50baa0e8a1eacf3d1a0a393c181839f03d6120439043a382da1d442858f3d1a0a17bc727433d8052231c0d489cd074242b4240809107de0cf41628d5f1dba3b8c77483e1008a0f5462290e8867b0e840148091090227344638371067a0db4219829c86db0e8c7a2433d9aee16146b841a986da00a446381a91abe3b7402283e10052102c2ea8ee3067a19c20d4c023005200541b884b1083e00a4463802309820dc452687b30f5a06a42eb8a211c9e16e459e83d2835306a47a244c191ee35da258c1af0e7e12c414e8a4d1e7912c6526826c86db00a446384b1215a0fbc2cd80a71ac23c041b885990ba2071a053c3ab215a0e840148205203a0db405344b1817a3c0405e84b11c8613042d3840a89833b4c28c85db028625047848af70347168437481a2896300a405e88c71ac102f601483031352183c65d80bd093e0a8c155857d0a590b06464847305810236022808c894f16dc5f944a18e9e0592162c2c514c5108e7848d61012a390a1c8ca550f6a0e4220fc6071e79095e12b8edc87a71f447a043a5840e017a161ccd30c2e33e20dac59b0f4104d67a18f5f1aea025472c40f38a6e00a205ec303093e1254014879d1075029e053803c8133107c0b64029898600a40da82c3026a02f45c0859f0052090c2e88d05035e05b4727877f0e7e036c083809901e50b0e05e81350bce0e9205ec13506e20f6405e4109801e005a05ec029017a128405e80291e7e3ecc7ba81651e7e1744084893d1d7902f6273813506e20f6405e41138546130205ec029017a3c04014867b026a0c0c24082ab1442108c080c2a3020102f605e811300520dc43268ebd0faa3a12089c4a71f92044c1e940bd8cf60b0c7e4850301790b0e0148ebd008e04d42d282c289433cfc3608f44884713141d1c5851e7d0b0e250824283af29541618710826b00a476e80291bde00a426c83a306e243bc09a802907463cf401483711e02079c59e84b1124a3d0209ac0290746075c1818c6f02821204221837f0846133409a8142898b3d9c0788f6883af135428c814306e21f5487787c705663a640eb8e970606120474989bf10de16e471741d78b7e075a1d1c7c7005213141d18ef31ba213cc76b85190d823bda279c0290a323bdc77982b306061a8477a43a38746139e01484d987ae3d0a1d1c4d90052131428c84e71c1a378470985d30b0a0e8c444848107423392273c0291e7e00a47a286c11e01136626c82b300523d0a26cc4c500523cfc18184810052161428c8f44898b13140a144d580463c02262c0291bde0c0c2408029099a3a12261c0291bdd127622c846f9a0a2b2479e441790c217221d2c0291e010d1e0238dee84372d1c637876c832f168c37540538f96053a017c457106a114a014c029005e0e9400b829b001e065c143402f80a600bc10d803f009637142818fc9093e257a10dc053068e1272017c029068e105c01780530436100c06181e11085105e1a3805304360caa029c0530c2200a20d1c8070cf1065e23781970345014e1a38052874b129c229851d09aa15ba1a3c37107b200a2036c1a506f500a6014802f00da008c6e6406d805200bc3e380231cde14643ea814280530f5c0148dcd068e00a4036821b005e0e8e2b68842868f00a403683471bb6375c6ee87910b090d1e03683a3005200bc10d859d1112210c0f08ce3074242b41d5849f068e105a1d1c0291b9a00bc014806d043622241d18ce280db0dc459e8029074a01b46ed8dd91bba37542eb879101e101b6014802f074a1f3c1a2806d084a3882036c579053a01b42588d28894b2224671405384ca1f82014c02900a61f8407bc5d50bae3daa029c02f094a00a413280531dc603dc77442658baa175c7ae405382ca210c7ba81e71f663d42014c2650052014c25bc5d71ec5014e01784a5005210947aa4029894a00bc25b80290bae3d5c3c884c4805318240ea837106fe06bc421841b03ce014c458829d13fa00a225bc7cf0dba2052252c3710fc210ce2e88fe887470e84856849f0746105a1d2c37121dd0e360018578858b17542eb8efc84eb285c0b642658fc2095e2eb8ee88437175c54440f787ee035611f82c4805f))))) (q (q (q (ReplayFast.packedGroup 6 0x49c60c431f8af60a0465d431180263b6a181c0211db50b961cd83e1008a06fa166c4ff08210b16024876905c10006022800084b301c476c402180423b8a109c3990269008614780211dba17541f883730e6a2fdc7704021858a3ba40108e6f04b237341668ee707f61cd47708165056619741098ed2859b124c4694259851e0b1476e83f106e609644f481c71abd0966162828f19f203561cd813480433ba415a8ee7004237341fd82b101aa3b4a010cee9051e0ad477383731dba0ac4769802113d224c46af410587c210c2010c3f1051e0dfc67c839b0cc21fd43fc874d1012224c12c861f028608ec0c68051106602b405b84350042104408284a30a850b0e2388478858311548378456852b0814575428f9dbe3b744898e3884cf0fec09f425d889e12d42aa814c81433f7c050414982921d8211bc8a91abd086e0228d5e83eb0fec80441e983d222520e6c5a108e20a54352867683930e64230815c836b256477341ab808607ba0cfc19f1dc106a60b687fd0fe219fa0cfce39073205ae230806c82830e6408f4135919e3f9c036411f844602fc7cb87de8203011469940ff8bae344207bc4eb123903d6540867108c24312079c4eb0d3d029e0c688028123029c048403188be00c2078c3e101c9034e2758b18807713ac01d40bd88c20ca2053c3a10d1606d204cc45f033d024600983a1075642b44608ab1040a407407f80d304cd00ee1f089da806300ec1be40138f8e004a014c18d023d004e1eb8013012200a4018830306e2318421f83a70b3e090c197821b026902460188f4300623b9c0188099014e02447b189391a1d029e34d8012813300c478580290062004c1818481012210fc15584d902d6050c7a18e8f00960d9a048c02900260c0c21f83a700622e041d580a7012202f404c8f42817b3034262855302d60bbc166836881330dc40098029060610cc5c0843f215a0fbc0798b530286138c223401380520dc404c8c61002600c409a40998352004c0188f551cb2343c7478f5f1dce11b42fd4013813200c401483710026318400b829b000a0a1c19680cf03ea0aec0d982cf01e202ec22c84710b0206ac07a848101ee02f47a140f788822b2468740f19e563c7468085651acd033e14d8287065a0402009c0311d1e00c404c80131e163d5472c88eb1a1d004e04c8031019e004c2a8803f1d1e0c0c2408366819f033c16040998212026205ec0451ae9026601488c7006202f47858ee71e86008c018809906e22cf407b4099881635d2018c03103aa00a41b8814118c203c41d3859f0606166421f85d1043630340e4805109f205ac22a813308b20bbc04c81cd0f7217320e4c0290b3e0dc42cc85d118c210f411b8ebc81e312c4018814103920cec14780f108e606bc0b2873f10e2097417289bf1e7903c60e4814100520dc4630833b063e03c42058d4281e30504014837118c2072419d84b1063e0a3c01881b1058603c4240835f08ad0b0e02283a3058623ac6b740f180520dc40a08c6101e10a3e25881410062075414d8287065a0aec16780bb08b211bc0a08029039201440d9837118c212c401881d505360a1c19682bb059e02ec2388581035603d4240833b0bee0d8c12986c302ea06c4289849f008a0b0c6b788eb1a650726018802906e2050463081c9051e3af423986f11f210a3e014837118c2161c21541c98962050401881f500520dc463081c91d7a0a3c6778e931c5e2dc474b428f8de2036c3d9825d051e0b96240849d08a50a3e06d8879051e26fc3ac425d9eca2fcc68a41c9828207d4014837118c2161c0e4825d07b2293a12ec36d090212ea0e4c02906e205046308587096200c40fa837f03921204540845708a6147427184590eb60e2c1f783110baa0b941d187531a1507262c380f10baa07241d1809504ba34321d1cceb1cae274c72941c9824a0722078c40b0942097407841f583ea0e8a258c141001e18442a8803f08560cac239c5f7144110ae18f832a86db102c258431f8bee0992078cd3b01e234f2018c02906e205046308031074e167c5c083030b3212041978f01067a0c7c73c433d808a358218fce4304ba33ea10dc47305b100c6014814100620cf4780802906e2050463080311f5e003c19e84e48063137c10d836d1e0200a41b8814118c20c0c018848114423af4378831e86db0504014837118c2086c26f84d50b0e0db424084e5063f050401480310556040421580f109d20c7c2c28e6904ba348210dc4df00520dc40a08c610436130a272ccfb1e0a15946b041f58052086c36581f508ad137e0a081970c223c04014837118c213542058d60893f28140f7443d8b3217442c3832a8777151422a43a3853616941438679065a21b207ac45308ae00a414d8471050e16041f18cb101ea0e2a1b6c4570d9600ba0fac0290676005c14d8ad710260014143832d03ea1f2415d80b506c6094a197c59f054607f465b8b2d065e1aa42e4824d06de0a5c591433d85462cb417d82ab111d0cee1b8864c84373ddc15182ab165a0dba0a0c33b0436050419e837121de0c0c240836d1dd238e467c8e6f0e3e3b8a19dc69b043700a426f8a81093e0cf4338875b077610f4206814103aa0e8c458802304360cec17787132085137e19e814109be0e8c1b6c79106da099444481fe89bf0cf40a08023074738e467c8ee111d6) (ReplayFast.packedGroup 6 0xeca0bec2fb02fa0f5c1b882b11d163a142ea816d0a4222740a189fd1a8505f61d9837102fa023c195844d007e01041b28d6a82fb0efc024817d0a2e12fc7ac43bf891e3cf420e840485f70bec1588e850092293c42942fb881203bc33d808f077e0bec226c049101605f47ae440988122414796847d1e6510262ed848f0cf6102415184cd02860bd45608949183111261588e86888f0acc7a643f9856637e209fc48d108e12b405f813f08ba116c1ca83f909e9111679b8ebb1d06011c247860d108d110622087411bed110620e89051be510fe1588e8a887b118451c877f10b110d61128871095a123c35c832a87470e8c76143ab97560eaa218ca491d09105e25b8f4287ab3d0442a8f6084cf0b841338f3e83eb24340b687fd03e903fe07f8d048333153c0cc43bf9e723cdc79680f71d050ece0e38f2c875f0e6423340a58fe61ffc05241f59e7e3d0c0fa8f3a86cf35ac2ea8d70840b17141d340ab840a04ac167873b175640740c990ef05721a240048765015642942a58366872312342458e98870b011c0248041028601dc6b5434b9e820d2c7a14357967a3d02162c3f305890d2e3558f3c86870efc30a433f892e21a219dc7e11e590cbe27585d70d3d064e102819285c7176c171431f808e02620e3c3571e6506965bf83850736342a046c18d029501ee046807b1352176c0d282b304860e2412381df04fe423c1f78f3b14860c7c0e38124863f023403d89a90bb60acc1c482b1009a0cbc1ea41a5811a176c03d874113520acc1218389048e183c0ef81e106760c7c19f81a508be0df44d287ef05123ed456087e50285069640a8f591a1a17540d29070867f3b9422f837d0fe212e4771431f811a01ec4d485db056624141218389048e0cec0ef8279063e0f6c1f08603024a1bb419785c2867701ec04689a90bb60acc1218389048e077c0f0860f0e823d0c6828f41052a422c40842fb8676393a0d1c28f1de501ee046807b0346093c57682b307220ac415583a103c20bec37b8f2f1e9a3d1c7438f4b0732124c32d41a380f63cbc7a482b31e9a3cec1f884b90ffa0ac44e38e8680f701ec04682b303462bb4158839105f63cdc7418f310bbe3cd20d1c07b067e02340d18f350bb60d0c79882b31e6e0ac4741865f1c9901ee19f808d05560acc03d824f15da0ac417d839107420d2c7af8f550f023a3a1a5c6f715da0784245868510de3e9c37186f7049e2bb42c9870d04fe02cc1f7834a8743177431984ab0f7d0e4615885dd15da0acc15588810c8a166c10085930dde0c542ff434b89161a145e2887880f70acc03d8f5b05623a3c1d98f4280f7023415881a30bb60d0c1c8814300f60d2c79e8e850f023d021a5c34b149d01ee245816d104621d403d439185660cba0d1c5db06860acc0d14343856622041c4433f9db60234010824f15da0acc1588ee71cde122c17d8ee50d0e107467c901d1dc10bee2ee88310b421ba432486fa8203040472742e38dde22d214ac45908be0eba03dc48b093201ec47f8f40848b0a3c77e41c99e6e0a4479941239a0a209c7a141179a0641c4798408f84ca2882046c1c91ca2023c4d482b307220724516837f1dbe3d3c7a48f4d1e761be41228143024613c41588117011a0d0a08bce871a0e045c08389fa848b0acc7a68f3b06fe0ac47438245008a0d0c68388af110606bc0f087510f5617bc23a8f47087a3d2a122c8dd1e75072604782b313520ac40e48e591c9e396c716826509a1072604782b1056626a40e480bd04ca3d8c19d8e9083930ac41598a211d0a0cec7a14175851e3b8a047c08f02ea3cba0cfc0bd1c9905d60478f2d0243393405e8f38811f0acc0478121144e050c1f38f3a8243023c0a18121033e093c80e81c902ea0d2c17e41c99e86393c0e48f3c833f067c7a18f45144223ca090c08f0286048427681751a1e396420b82fc833f09940ba84c71eb505d6276804b126d04867a18f451d7a341424590b7103a3dfc452408f856605d40cf82b10966023c79d8a271e9a3a1c249885306b222cc0228f4707260a546b6408f8242023c0ea833f0c12093c57682a3203a183c17d82ab0a6a227c17c86ff06c20e84218848d166e2c24190824508920b8a218ce8f149212621d0c435152e393a19fc431074228847a1833f1c9d0e862208a6f09b63d6a0bac2b3087e2bb40f082b102ea3d347288d071d0e124c1cd872082eb0aac12782a315da0144222844d088e13ac0ba83a0888f12341558e5b1ec6344429588bf1ec2111c7ab444d891a0aac7a18e4f1a0a14ac45f8f411e7a111e4408494888b0ac4222443f856610fa222ce85122638b221fc2b1087e3d347a48e511e9e341c74384930e3d10fe218843f088229bc4898e548883244c72d443f8862123479f8f431e8a393c38f8d0488633a147478e9114da3a2a0bac1750d8602b439e80c7086110f644083aa886b3a4c71781c91d3110ce292850488630a8c17d836f02ce05440a584e302ea0e8201ac0c5001a00d20cfcedf00423ba476e8257033e13ac71c824f203a33e420b842b856239ba20bc48d08990f5e1588e8287570aac1518494827304e451c43a7882e172a1d1c5d31d910e862468aae86db168c118860086cf054c599814c851f0a3c009860906050d7e247849f088a12b2180c41b06010cee2308546865f176c17a8ac10546)) (q (ReplayFast.packedGroup 6 0x9247a042ff8186078400882ff0aa106961be837908b207141cd81a51a090d3e6818e830ea63cc21a5c1e103790d1e19e8013119600ba19ec4550abe03ea19dc45309ae1732081cb1f020611fa0e1c01303850cbe1b7822b07490c9648487db06f50c6e1d180430c8504166b68f3b020a3d22188ce5312263d1a0c6c051015a0634315409b9e5e393404d8f2c85db0144176831b01190c1e1e68e84860b1b642de814e85fb176c2fc42fb86ae023a170c87308ed034e72d80d31c9d06fe1f081be8553396c2eb8e4e82bb0f8458c845106ed00a6329839b0aba09d45af815d090200a400187f306ee0f847428f3d1e8627ac19c82a9053d00a609180451d0a00a41a542678732099a160ce511a0e213c7a54299841e089214ac5730a92142211fcf2f1e963a1c11f8f4684cf0e6c6844265846a07cc2ec86451f3d09667a0840b1ae5092674285b51e8508fe2da8f4c844b1cec430812a80830fec020422187c204920fcc03f200107d611581ce838f25dc3f5419b9ade34948068d70832708c40fc417d80963b720bbc6330c7210e420941639ae208fc6924141951a0a1a09fce831e6a3cc479784871e6d04c63ca85871d79048e20184bd1bdd03ee00982c081ef013443140f38bb629aa06fc33d1e0102e600983248157012c1a340a186e6193203dc9a90035012603d801a808f163c05240319b9a00c476f80471db605d457b8edd00621c041e240478062006c023804904b101de3f9875e80930dd476e404780623b7c76e83f300921a5477440418082198405c80a08063004c76d802106e63b7402490ef02823b8200dc01b1b9a00c400d8edf008e006c1884047803610ac00d82b3008e01dc773894f1d5501de28c82571dce245c76e404780363b7c018c2b30036373400d8ee7003600c4215844b1db900c600d8031008e01dc76e832f1dd101de77580f71ddd011e12b82b11ce239cc0798e76806300c400d8047056239bc17a85dd1dba012417d404780360ac4737848f099a050a018c17500370acc018801b008e14641a280131bda37bc06a829d19c601dc69240478036108401881430036011c1b980ab1bf237bc249834f21de37ca055cdef1bea0c2c4974047802637b200dc2b300620ac405580470a32006c21882c51d09006e06f803101560dcc00d80fb09263d0c02483f3075e43bc7aa40fb803602ac486801b006202ac091816d070a036a00dc0df008e00c428c80ab06e6105c249857f21de0f4c20f801b0d2603fc1c287990d05011e01880df056202ac00983730286011c74787a51d0a03ec240845308b243bc2348e8881f7219c3fd887705620dcc2bf90ef1d1a26fc7444047808e0dcc26684931e8643bc0718f5481bf0ac406f8e8b01be02ac01880fb0a322854098848108ae138c7428049033503ee01880ab01be03ec0a141318c5a04c207dc43f008e0ac44978e8481bf0acc055803101be03ec28c8f43011e0b1207dc0df015600c47ad8ec707f6011c0b1854d11c608ec687901d1ea9037e05580310926037c43387fb0ef603ec2498265121903ee28c87430285037e05584930062037c28c8143008e124c13340ab806202ac07d801314ea004c19d40fb8026146444c8143008e088c4c188650b723932055c0ab0062004c0e340ab806202460098f2c80bb26b406d4031806237c402e8031088d0176048805d09260b840188f3a812300c4224405d8062111c02e80310a22289c429405d80621124018805d0121028e0278ac102ce0c644f081812179017679d8f2f0bba090c1b88049112e1d14349805d02862b0414487e71a0e27f472880951ad902460188f3b14861c0a02ec41b044a214443d80a315be2332018c0fb0156024402e803107f101761e583cf095a0f2402e40ab815603ee018842081570acc0188df900620244055834509a237ea055c0311bf2123c2208dec812337bc018c2b301560244225803105f9037e7a288d31e7d02ae048803102fa01241598f3706e207bc1118fb51f2e0c1c59e8f5e812300c41598f42806300c424582e1012200c424580ab1e8a037c0a1835f0cf603ec0208d6b027e194c34387811a0a064c79e413f89160dfc1ea813f06b20eac79e413f8ba2168415582a3092a109c12486490c0218d431983e90aad03ee21a8f448157320c294809100621abc15582b11d0a03ec023814315820a8c09f8f410d0e1e0468280ab1e7904fe14c8e4f0442199207dc48b044a04fc3bc817701f50246018848b0cf63cfc0fa83fb011e0a5443e4031812200c418283d7012200c41b2804915ee02643e8880b1ec10d960488031060a0d7e1588e84860b0c1479680f71e710c161b8830500920cbc28b8b3d1ec10c16247836506e2145c1ab403185620d7c741835f01220ecc0a1852905623a140248ac10512214c1b88305167a24141e18e8d00623a221d9c2b10a523a14276830598460dc43578b3d120a3a34744845f118a186420e869310d60f7c1ee848909060c121afc09107660efc17a8f2d0092145c1af8f35001212fa1dfc091056219ec22283b3891e13340a182f515820a241d9804906c90ece2ee84ad04de138c0f085bb0492077a1b2c03f097a0d94682843d1c9d0bee247822510ae07ba0bec09102fa0acc79b417d86e20acc7a18049065e07bc1118f631f6a3e5c18384bf1ebd024617d817d0122) (q (ReplayFast.packedGroup 6 0x47c003828b0325034e00e81190b461f3c00c86ff03aa0374069815d013204c40a3415d8246051e4848042826719140c9811f8e161d2208cc5a30c7a1c140038f77055e0a2c0c98231039e428c1d040fd9e763d347a58f471486068204cc2f51eee42cc028809880033cec7a48f2f1e8e35b468383f10001039e2d180631eee0abc02940dd9e9a3d1c7a5866b1a0d034e6698d691ae635bc0f48d74817700440fa40999eee2b0417a87e305260cdc15d40678b3e08240e7827d074d01667a38ac91a0d01060208cea8087393c7a08f4311be3cb2020ce571c9a39640f48e5280533cd4686842d1ebd007600c81d500ce3cec7a28e4f08c2010414d8017050e001c008800f065a0b746b58d051592230c79e8ebd00523cb459e8f3f003a005c0078d050536393c79d8e8505b242643d888f91e8500a66828d6b0ca6393c23082fb0051010600c80671e76393c2308f450082004405d80431e5a0dc457189fd1bde0c0475e40438082019c7a08e4f00323cec02185d1011e168c06181f3046a09940f08f9f1e7a18ec3e98399038d010e2308499058e123432c404180ce3d0400c8f3b0176003c0208f2d03f20262020c0bb001e019c6b580191e76168c7a08e4f00b2174404780d30262048c06e8f3d041e19140348041008618ac11282310e1e328a06ec461073214cc1c040d388c2088c7cb8fd1064a0e4c549405988c20cac0d7856b0eea0164543885a817700640338f3b0b463d047278d050176023c06987cf1e59034e230855d02be196205dcd051e82006479d8e4f109e199c796406780ce02ec00b801101ba34cc08082a90c26034a06ec0670176005c008846101ba14fc6bb40dd88c20a6c143832d05ba005c00780110b4a00642eb84eb13ca41ec36d881d103e08648278b171eea20241708b1919a62fcc11886031ade170448540bb80ce292c00c8067053635b41f080fd08b2086405d8017001e0a1c68382cf065a0c4c253836f1e8e0824116890a80cf019c00c86ff0789019e00c8a271e96019c6b68e511e9608d400880dd0ad605b41ed88d70ece37c206ec2c11e5e2b8c4d6832a814f236447689ad0ee22b8c3f786b31e5d019e00c80671ca102562778ebc80c70a4c83940438082167c01790b305de064a020c59f052608340e8401985fe0064017804105ea408c2818fc9026641dc02140418026010453a8f2d05fe102c6b440538b46018a021c05100a501060218019005e0bfc06e8119002e04242d2829b036600140b9870701ce023c02082670cf212bc2f2890b03c21e0c85181d90306029c3d9873f09021ff43f8880d014a066c0ae8f3c8083006401782ff036605cc00b80050e0e010400ec2a5003a2382020c019005e0bfc0d98173002e001438385a50212075415d8201012a2c5c351890b024617c42e78393023e051c6f78d6b1a0a1d8c020414787e206fc0b18972823f342c7ad8e5511f63a2a08cc01306e63d841e98f5f1e8235cc02283e103523d4c8778f5903ae1e4c1f8862f0df215142af8481082214744398b5681bb0bfc02182a7055e037408480e7053e08c448581e103b21ecc39f87fd04ce02941c18f3d07e23d42073c2ff008615fc06ec3d304b1025614d828705de005c00285a5005e004c3c182bb05b2242c1b18b170d4607342f8825304ba173c22b80dd028e02b2021c04305fe036c047809481b70dcc1ec4095826a0e647298d6f1e7a019e1f0856a80870bfc1b990ef011e019c007804302da1ff43f880d5034a0f84682406780320dcc877808f0b3e00bc17f885b0526064c19b82ef09361f8a021cd33109e334a017c29720a900760e0820920aa0dba00cc019003a0bfc75e81091d8a38d404a8d52803b0bfc00c8109001e004c00e8d691c9a3cd406d846d0c7e3cb200ec2ff003204240178e571ae602fc021801d07323d4a017c02f05fe006400780671ad604640d587711202036e2d1862880cf00bc17f80191ad6010c00e8e4e805f0bfc00c81090b0e00bc72b8d7307c200740338f52805f0bfc2c38019005e036c07383e10b2204660238e5281cf35bc1cc811e81b70dcc09480db003a24bc72a40db925e35c2017c2ff0b0e0064084802f0902036c07383e10b22396c3e08e5281cf35dc3e08d6e81b70bfc2c3861b01b60f8400e836a81b735dc5338d70803b056c107806905120072031c36f04620e9200ec21f02ae06ac05f81f10ee20e4c3ab806301cd006617f801306e6036c00c8d531d7633c41cd81311d7a0f840df84a71d8604a4760401981b60bfc009830f1ad23934681804302ae007462681f103de3cd43f987570ee2169414d819d050e0464796845507c21164032801906ed02fe02181ab063602fa187c2ff061e099c08f431b8ee212040ce430f81b60bfc1b98129061e0e6c08fc131023d0c3e6698d0b008624bc682419d82ae114c22b845909c603b41a0819c8253167c7ee40db80260dcc06d8ebb19e20e6c09a83d90745036e17f8013063635a4681804301b61ecc00e8f35053604a200ec01305fe35a40218e4d03de1dc406d87b3189a1fcc0ab846d1fa203a400e81d882530a1c0ec832d05ee0784187812886370bfc1af860906ca161c18d835886cb0d7c264854d1a210d7e17f837306be010c1ec8d7086bf15341b98d0b023e43bc13343599d7a03540218cd286af0ab419742499e7a) (ReplayFast.packedGroup 6 0x3c144828efe828f27fc78041298562000409b80191e0604a4780414585a60b5c0e841378b4e3c02097c833121e2d2a07cc39b068603e2095c3bb08aa115c2af85ec80b7016c1fa8ae8820b008454c40a586c212cc59d826312b5000e05280010006008c095859b025e17547718899020a3b7a097c0a5000204dc001412b814a000c00080231dba04ac05280030002008c76d8013020a01c2095c0a5000603b4011800111ce3b72001c0a50002000c0098257012f29d404b80ff88ca107a04bc61b011d000e51380a501fe025c53a82a9011e0dc459e83d3000203d450e8345063e000c0a189fd0245025e0008257027e3d1404b84171c9e118409583bd083d04ae230808f0b3619142e3812b03c204bc1e987b1057e2ad2095c08f0c8a166c09585cb0d6e1a441c9814507a5025e154848b011e118404b8589083d04fe48982a8825f0a3435e84750d6a0d22071c3991ea10296071812f014a065c09f85d70baa012400d83730566051c7ae8f391ec615fc57690ef0fa20784494841e828f01241b9801b13d204fc2ea85190d36050c0a38f331ea2011c1b3414780920dcc00d89e90a3204c409f889915da183c09281e10b260a240a3804704de19720a3ce4d1db6250443240a58baa03fc6858113009201ec28c869b1a0633c468483b90149044e1558112825f038c1598d05025e3cb409fc0130267065c024412f9e8604bc0cb804900360dcc2bf8aed21de3d040f089291e7904be155812f0b460a8c11880a8825f023c024801b06e61a6c05089e91e7a3af40238d6a80d308c403440e39e02038c78185a70253047c1e240e39e02169c090837300263bfc8778f05025227fc00c80e3006104a61b98cfb13d23c0406f80131dfe04841b990ef1e0a05646b041219e0e1754780411f88b2117c0408f0882330124769410592ae0f12080c2a9111a0f4a07ec0011c7101c6000807081db00040118ee081cb000476d80231e71026613c822e80ff01fc04c8f2d01c328ec0b68823210a1e1204cc07f1e5a01fc0708f3b06e611948778f3c80ff038404c807f0c8a008c09080e50d6e2ad40f0839307fa0f02072c5e3078903761fe837880ff026407080e5000203b42cd86451172171c79780dd00fe1adc55a804b135a07841c983ad02860ff41bc806107b61b9c1f140dd9e960cac4d687d901b903b62cd88b909f9039604c859b117222a46b6409981c2026422184250621026607080e501da03f404c8f2e81fb0dcc4f480fd1e621b746f640fd88ca0b146f940ed9162210a072c0e101da03947a3891b1ad9039607281e7081635ba076cd6908163cba072c1bd08ca0c9a070c0011dba03840008edb00020ad41e58e6e81c303840008edc81c300040708edf0002035476d40e18002038476f800100620dcc4f48cf881c3000411b40dd835e1eac3f489c507b604ba03cc33f00f1034e00081d5042e0ed448a40cd83ca0e6c1fe837b08b2114c2408aee80ff000c3ff8645156a1adc1c981e107062ab403f40c180d601ba04ac4eb012902be1f180cd0375029e00880590b4a08ac4ca832e813711ec1998c3680bf003c02c85a500bd02662548f4680c3013c062840f015d017e118899500a501661058c628087013437e401d81c220e200cc5db06e6269a000c019003a0004017c29b0dd2413c0408a4b15a6168c3e182f105d60b842bb806105fa273a014c36f0c920db2000c01d0bb6168c00c800100c600a40f980c3052e081c107805305e200bc07382890b76138c40386db008500be00e85a3000200a4061820f03c2010400c86ff0f9e039c09f8249078a08fa014c01d000200a400c86ff0b46018c2ed81d51eee039c02982f10f460a1c2718289100e1b6c0218905005e04c44a581051e5d010e37f80fd16160c8c4538f408083168c03182ad1eee014a014c0290262168c0008063003a176c00c8f7700a60bc438587a30da60cd437685070a9618dc2f8834b00bd00be2d18063053201a411882ad045a083c061815b001e176c04c88070be218ac855846b05b500a600e800101ce168c031802f00a60ce4156833503aa0264091834b001e017c320862a800300742ed85a300320104000801103e6030c14482970526010c37f8059120a08240c982f1055e00a42dd84e3148a201a02cc001003a08d42d180c303aa07cc65582811fde0f6c00c86ff0186078420040438002006437f8f3b1e9600646838e5103e60a4c14b82890022168c0538e8700b20ab40c940018082007400c8001120a026c37f80c101a604c402188450c3a0caa069c01d0002026c00c8041120a030437f85db03aa2b0417a8099100e048c5a1830509c6252a060cf3b1e9235b468382e51e5d026e2ed85a315ea001c1458f77055e064a000c04100321bfc000813100061fcc195836712120dec682839f1e790006000804100321bfc00e85db15820bd404d880716860c14271832306ce14fc237409b803a000402080190dfe184415a809b060e04041a7826707fd026e37f832b00060d9c3f983250135000600c8041003a18440004041803a176c2d180d3002207cc14b82930266034c06181e103e60a4c14b8289046a004400e85a30f9e006437f85db03aa32ac1aa864904fe09cc1b687b707b6037402080ed018200fc07240ed9ffe05540ec8a2f01d9034e00e85db0b46034c09486451eee)))) (q (q (ReplayFast.packedGroup 6 0x3d144798f42815f000c0704043862e010a04cc009013100e6015814300f600e204cc335066e02b201cc37301b63c02015c00300720dcc06d802b028e0caa043c3731e0500ae0018039006200ac1b8808707de02640578f2d07f6109479f82691e7902be1f7837107ee0fcc799800306e210941348f308133000c1f783711bde37b41f884251bea09a46f94087807200bc1b980871bde37c46fd80bd1b45021e001837306e2018479d8f2d031205947bf90090cb1018600187e0807300ac004800d018a2d2c056803906c6018409d80991141018601c83630056002406280ad031e3e8c2ac83ef16960dcc06d8371001a0a1c15d818d07ca084404383db085e10441b9837100c201fc73c8e431dfe14cc782407f800601fa030c6271e5d00e60158009018a02b40c7800d00720a1c563836f02ce0c5402140398056002406280ad031e3e8c2ac859706e2003417a82e902760dbc07b8043085e10442f98633054e062a015c37301b6003419a802b06c609441298061007203dc1f58115059600d201cc33506e6036c1b1825104a60184563800902d204ec0578115006a0b445c1402b866a0dcc06d800d007209441b782e902ce00ac02140398012003413980d104e200e4043839307b6033206dc5950dd60122069c0030611019e2cf8067074e09dc47e401f8b46007a067c1fd040a32da066c0030b61032e00181648137000c24c405f8136017a060c00302f102fe4068084812f000c286408f854e0abc14f4085800605b2038c071012e37da038c071010a0acc6ef800100620dcc2cd85991b460a3404740859bde01c4042801306e637b48778df5125e048c4fe830a815705fc00d4085815602146ef40ab80e2004c00d82a3012e07f42cf83a70142089c3ad87dc81432dd412086a8810b000c00084a5006101c66f980030142377c04b82b302ca3dfc03881791f2e37dc1cc87d3010a04346d740858142377c1588d9a80e3000c0508ddf012e37dc00d807100260dcc7038dff0566381404286f907b23802050c013014237b204bc0131bda000c04b8ddf000200c44298373024602ac525801b0062050c6ef80cd13fa338a050c001006211946f940978036025615980ce811f000c0098ded02da176404787fd1bea37bc22c81c516fd023e0018001006205e47d381b703c21c640b687f106f61f141c9869106d237ca03dc00307cd01c60388019003501c6001832b005e27fc6f040578006084a017c001004600c200fc1fb15510076195800380ae007c2ea8003002a00740178373002629d4799869b0afe0f647988f3500363b6c1cf824f03d61b8409686490f6e3cda017c071003a007c2eb802f1e9d01c600f85d7078a118472d801f078a110c46a401d80ae00740908eff00262bdc7818f09107a007a02bc0d3003d00be00f80490226290a00fc02f00e201ec04780970142025440e881b0e9e1dac00f846101b6289a00fc003020e023c00e813701d203ac14481f30982048c02b8aed03c2007a04ac095000e0dc41b9801714ea289c3b083d281430254003837106e6005c53a8a2702920f4a04ac3d9011d01ee01782a880e300bc154802f003a000c09b808f012e0124159807b0c36105c53a88bf083d00be0388003012a00bc02482b300261a6c7278e851dba3cf47968f430bea0e743a687f5021900be72780030ba202542d1824302263cb442f8f3d073a028475e802f1e7602fc15582df06cd00be0508ebd0ba202542d182431e5a217c221802f00063cf404b839d07fe106423188a28143174404a85a30486217c038800301420acc7968f3d012e3cec1c8839d0271025e0388e84812b3c0400ec01d012a008c154409581fa00760008095051e00740658ef2803b025404b80010006095c35780c10026186c28c80e501da050c0be801c8183000404a8edd12263b7a04bc00100e239ba04ac0950046289c04b89131e89025e011809714ea0dc404a8a270006079403885d70862041c35d82fa812f008c04a8a27000601c43318430812b008c009809680e711640408b3a80e301c403982b11e0101ce03980711d7a393c00180c100023b740118f4501f229c40098f3b012a118407a80ab129503e60008edd03ca1ccc3d681d880e3175c038801305620374069c0d3078e000a06ec0e51dfd034e07c800280e301c409f810b00e3289c15880711e05030606082b1024103060ea80010182037403980010bae050c069824481bb00040d18023011d034e025816100050306090809f804605d203ec29703a501de15682a5046101ce001801502520ac403b809f0062095c02880d3200201f45a58073018101f6028900105da09c411c807300fa1ebc046840d05e5034e094809f006201dc12b8003002a041417a82ad00d600ac060409f813e000c0f28077043e4132060c051025e09ec5a5409f82520ac47698129056201dc10f81371e022b0417a8519055a2b1c1448f03084e06e46b087a90fe2047c44840778252174403b808f15820ad4152826a80ef04a403b80310182095a03bc0770046055203bc003056204dc0f2807706e22cf4080407780060ac409b81e514ea03fc5138077013e0f6c1cd80dc80ef000c53a841f073a079400a80d3167a0f4c33a807681ff0ac409b861b01fd055609482b11582146415682b505123c0c24280031e163c2408f850f02be) (ReplayFast.packedGroup 6 0xcc0ca80b3009e1042019c6c9208202ca00cc2ab15da093c1d0889900320dcc87780090dee1c2438280330562006c07d802715da093c27b86c5009a1b842a0827905020fb43014033807a004c78480331e2e0354680403380260304041803319fa0d347894033819621c406a8cff00663f9c42e4083802633dc06a8ed4807b008c01e808182fa007203bc7150205002e04b800a80eb03546874073848e09341b7406f81aa33b2033c1b3058620cc5a880671051017e271805e80d704c400e4067894613fc22b405b81aa041407b8cfb00e201f46b0405386b60c3418982e70281009e576824f0aa20aac1c387a7004e1b82022c045125d013e2ba85830385010e0fe80668083167c067402f805e3f8201ec001028500d603e80aa805f0474269838e805b1ca40604029892643a2006ca8f0039002656082c905ea176c08980290b2a16842d182a10092049c1a88317062a42f400484e3005a013c006860307b600d4046802f028e3c0403980e4806b0f6c56082c905420d741a8811300920aec051870504a6404403a8fa107de027c0248f01017e02f2006c04f0b362b0416482f50bd6022c044800d06620edc382808d057500b656082c90052168c09385db0b420a8485e8315062e0d741a8811300920d842cd82f5024a00b42f5803d00a2023415d87050d1a0cc48348c2d07160c0c0118034807b00bc06c803580e6016a016c5db022600a42d18049001213ec2cd8ac105921684150835d042a049c85e831506a20d843019005087621cc33784370d5a00b415d880700de2104086402d80920ad4382868d0a7a0e2c01e8303004601cc02180348053176c0898ac105920bd401480490012049c3698339005a010418a842904fa0a8407982e10101010630285ff08724012016c5db05ea2b041648029024e1b4c19c8113009200b415d880700562b041648427009e176c03584850bf20ea4150402d95820b2421380290bb6090c0168705090a0b8c150402d85ea0ad456082c9084e176c089802900920c0c0118073005a0dbc051807d021d00b618180230592176c1ae82a10dd215dc0c286d307d209dc1418ffd204e39e47d080868053176c01480410f460b7c00440299eee00042ed811315820b2417a8029055e0ad4159861106de08c4780800900e6037c2718501215e014c324802c80a70db41ed80e4805b0a0413b82830c9e073c2088005016200b2014c5db1eee2b041648029055608c40fb8052805300a45698001014900a62ed811315a63ddc0008ac105920ac4156807700de00247808f0901be0dbc6ef84e3010600a44568e4901c23c8a041c27300a717e40e7402986de176c01486490a620432020cf77000214042ed8ac10592013c00880c3046a014c07382b111160ab4020836f03261efc851827f06da24440418b4b0b321b1409e8ddf02ee417c04940e781862b4c7bb80010f060aac052c0a50bd1014e00085db02260ad407382b30c2201cc08740098bb6044c56082c905ea30dc36c86d70f4616ec1b086ed0dde0a842d18053046200240b9804f0022030c0a981930f7e09cc13f855b06da101c1f58115056a1a2434686110d9e0ed427041158ab62b0416485bd05761f3c086806b0825002617a8151029e0024028855b03023f7415a871682270bd4336850302561b5a088c48d01a1043e77f8cfb1cf21574781410d8bba18d204cc09907723c02078ceff010a1fc43e98e4280ab390c02a80df01e23c02085c4ff03224062001c0031151041600182c48203000c13a40ff800622ca07ec0030269035600180d480db000c03640f980061afa07bc003053903d6001888881df000c0d040ed80062c62075c0030e9503a600181a68067000c01940e5800616ca070c0030221036e001832281a3000c16340cd800606b2062c00302e102f600183d08177004c77f40a7800605aa015c02b13f9026600181ae80fb00ac4f44059801a00ac005404380862b6c56c85a91599010e0218b6d0b5a2d3a021c5af02dd00d667f8f211e26391c3318e7e805b05440cc814a8057003400a859506e20dcc06d802b036200040168353057a082c0a2907500b241cc01a836116760b5432b8ddf125a236c48c896304c2132c0f687bb20c201f4087402d805a031404c8042805b00ac000837301b6377c1b8802d1cf201f67818eff08963c02021c59500560034115807d065d00b62ca802b00020dcc06d8009001a005407780bd019a029c05d822b065e0384021820f03a60be442083170d4e0d8459d8083125a24fc4918963005a0c8412f822911b50336015800106e6036c06881470039024e1b885970c72033449588bd0126241a068c0c50131010e0158595001a08ac197804303a502f6068802b06e61654004800d056e029c05d822b065e038410781d3062e02f414a8433011503860158595001a08ac831832e817b0344015800106e6036c2ca8009001a0adc053822b065e074c18b80bc81a300ac2ca8f7706ad02f60a889270179021e1b88ddf04b6095406680871256034422584151e2903463b18f1a819b033478783f71e2903361fd83f31e3502961b98371014902f61b98b3b06c22572057c0211da9012e00188428073000c0ed402b807200ac0a18373015e3b7c01183731e763d3c025838c815f00ac0a1807b005600e40a18edd06e23cb401180af0006)) (q (ReplayFast.packedGroup 6 0xc67c839b001206d4002800300160c0c03f8118801b001400580210012000c006811900620c0c03e8edd003201fc773400d8036000400e803f00b2037a005c3710016001e0078003051e3b8c006800721dd003e006859f0022003c0fe8cb705460acc04a83a70b8a0a5c1198c30801f000400480551ac100360048003001a00047708e3908c2029c069839900410036002800900060464008800d1ca635bc23080e907c23cf2006c0050006046400780110012021400680a704ce212c010400d810a1fc46758d33073e41fc7274009800a000c76f80011e06025400280131d0e000c76f800900023c0c010800d05660a8c7a586ff06c200547a38b8103fa0104683802f052e133c0838c3113ce27dc18e81ca802b00140018edf00023c0c1598f4d1e961bfc07781010512007c6834013800a000c76f800109b9002600280031dbe00047818449000a00247a3839900063b7c0008f03056603fc7a64009800a000c76f80011e060acc7a680150562341c7438e5107362132001c013000a00246b680031e7500260028013010a3cec0048d0700fa0172004c0050362012407a80088027008c2308013004a3a140888021014e312c068402588c2034c23080130042026c32340139226004a011c0131c9d00260d88f01001201ec0a140099e02008c0048e4308c20ca47864023800a3c0a010c0051e5a00840248f2f033e0372010c0051e5a3cbc0108f3508be03347da87271d7600241948f3880430014797860d000a3cbc79680211e62040419480db1a06017c79c4021800a3cbc0008eff1e5a07f42d584bf01863ce401d8d68803700140994015800a005200cc0010032086c00e40198046136c00c401582fe0122009c015000200340098e39004603d472d80c519d613ac40480ed005634ca00cc0031aed0056002800d0026390c02480150bc6006472d803b1a66004411a85a30bc202a4729810119d5006600280151cae012415182ab05662b047bb836f1cb20a2402180ef1ca5005600280950091004e727807b1c690036728800586e600142ec861b001a0f640138599024a009400c400d8036001430d8f05002603c42bf8f08800b00dc00d8013002a001478280f11e12042401e80ae800b00840068015000a0ac407e80cd00ae038c43b8f5700523a22010c01500420acc0128f548043003400a801b00ae3c1200ac0370036003400a802d1e163c0401e8021011e29dc211402d803600540168037001a0acc01a8d75008a3d0a016c02d1e0d0056019800d0072124c02382b1002a3a2a023c00d006600e4249859b006e006c73c803d0042018c1568068807b006c006805b1e01005600680330072124c01b801506e60ac405580d704963a12019c037003600340028f0d1eba00d40198d768073003401b801b0b0a3c1c01a817f1ae2008407b8f3e806f003401b861b04ce03f201bc01b007200dc67d4039856200e401e806f001900f60068005092600dc0ff4039856601d4006403781aa0032019c0451e8900b61598f5a8037006c012c0570019006e01280011dc200341b980f5005a006c012c00d0c36032c7ba80370066003401c80010c36008402581e303c209840628fd5101203d4012800500fa342c5ce8d1101fa0e5c1ca823d1a0a15840c3848119e2114c22b845909c613e427f80e907be00f4687849105221fdc39b403d8c36001400982af00f201da019c0390096078411d803d009a0e4c035861b0b3607540098051008e160c2b98411106602d419b833b092e00cc5a3404d81fa0032023c1d50b36172c32580470a3a05ec2e6404780a2019c0d983e30d9213fc085814d00a605ca01ec00d01963dd430d803780e204147d98f3e805b09b403881051e79006e00080199dc203dc79e400d801a00040098edb003235a407b8f2c8033004c00680011db603d4681807d00e20184796400d8176003400c82ab05bd006605d800d004e0acc00d802d006e0ac400c82e9006600f41518072807b013400980ad016a032416680b880330ac4155804d004e0acc0098287158e042c44f8427018e22041238fa108223e6c00c4037805a02ec006801b009a0ac41558037113e031c12387a6806f02ec006802d05560acc00285a1004e0b7414282f7062619cc34880370902115c271801303923ce201bc01301f23cda016c0bb056600b41588036805b02ec151802d01760acc006801b0562013c19e84f909fe0f8c3ad82ab0142109c0ef824700e6415418c83690176003403e80270026194404286030fe20f6c08b402d8176006c1588013056600340138303009a07840ee804f067a13fc0098411016a32c414382890059009e159800506e6176430d83d90afe0ac400d807d009a2bb412782a3004e0cf410e84ff05024204319400d802600340484037800a0d1a019c6c9196203ea00cc005002600642178453211a180a00cc5750a2900162ed8373134e00140048081028500160028023001202640a140058566002400d81430d36004c15580330ad21c242bf82b111322bb41278019004e03ec0f0820300fa02740928005007e138c08d81c316921d6c1448037016e00f476e822101da20143aa8f9700ca055c71d8bf91c7d00f600981b70f5220340768f2d008e2042019c01b0bb600cc123824f071100ce2ed8b0105620aac004801b0026077c1d0838904fe) (q (ReplayFast.packedGroup 1 0x1c004800f000a099c1cd858d19f5003e0058021001a34341cd800300023c24004808501d61ff47af83b105723a32002c45f00d9000e0058021001a) (ReplayFast.packedGroup 0 0xc003801700060004006800b0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34129 : (runProg 6 (evenMask 217) (s34129,get4 s34129 0) p34129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h73 h74 h85 h89 h91 h98 h101 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u27 := (R u91 Z1360 91)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34129 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3658,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1022,Z5057,Z1022,Z1022⟩,⟨Z2002,(R Z6184 u74 74),Z2002,Z2002⟩,⟨(R u118 Z2783 118),Z7141,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,⟨(R u96 Z1245 96),Z5234,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2189,(R (R (R Z6462 u21 21) u85 85) u101 101),Z2189,Z2189⟩,⟨(R (R (R Z3021 u27 27) u51 51) u57 57),Z7330,(R (R (R Z3021 u27 27) u51 51) u57 57),(R (R (R Z3021 u27 27) u51 51) u57 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4212,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u32 Z1523 32),Z5559,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2337,Z6816,Z2337,Z2337⟩,⟨Z3234,(R (R (R Z7570 u21 21) u85 85) u101 101),Z3234,Z3234⟩⟩,⟨⟨Z740,Z4754,Z740,Z740⟩,⟨Z1770,Z5875,Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R Z7009 u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3432⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3703,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1112,Z5077,Z1112,Z1112⟩,⟨(R u48 Z2039 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2816,Z7162,Z2816,Z2816⟩⟩,⟨⟨(R Z323 u3 3),Z3881,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1359 u74 74),Z5277,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2227,(R (R Z6490 u21 21) u85 85),Z2227,Z2227⟩,⟨Z3092,Z7387,Z3092,Z3092⟩⟩,⟨⟨Z618,Z4317,Z618,Z618⟩,⟨(R u32 Z1574 32),Z5625,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),Z6882,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7612,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4817,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1843,Z5994,Z1843,Z1843⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7040 u74 74),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3769,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1170 u21 21),Z5140,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u112 Z2076 112),Z6316,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2865,(R Z7212 u74 74),Z2865,Z2865⟩⟩,⟨⟨Z378,Z4033,Z378,Z378⟩,⟨(R u32 Z1426 32),Z5337,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),(R Z6626 u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3130 u57 57),(R (R Z7428 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z654,Z4536,Z654,Z654⟩,⟨(R u32 Z1627 32),Z5746,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),(R Z6916 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,(R (R (R Z7664 u21 21) u85 85) u101 101),Z3331,Z3331⟩⟩,⟨⟨Z923,Z4878,Z923,Z923⟩,⟨Z1875,(R Z6070 u101 101),Z1875,Z1875⟩,⟨Z2672,Z7068,Z2672,Z2672⟩,Z3528⟩⟩,⟨⟨⟨Z267,Z3830,Z267,Z267⟩,⟨(R u32 Z1206 32),Z5184,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u34 Z2145 34),Z6380,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7281 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z472,Z4105,Z472,Z472⟩,⟨Z1482,Z5416,Z1482,Z1482⟩,⟨Z2292,Z6734,Z2292,Z2292⟩,⟨(R Z3180 u54 54),(R (R Z7506 u21 21) u85 85),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z694,Z4661,Z694,Z694⟩,⟨(R u96 Z1651 96),Z5816,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3393,(R (R Z7686 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z989,Z4956,Z989,Z989⟩,⟨(R u34 Z1931 34),(R (R Z6124 u21 21) u85 85),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u118 Z2764 118),(R Z7099 u101 101),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3665,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1028,Z5062,Z1028,Z1028⟩,⟨Z2020,(R Z6198 u74 74),Z2020,Z2020⟩,⟨Z2787,(R Z7145 u101 101),Z2787,Z2787⟩⟩,⟨⟨Z297,Z3866,Z297,Z297⟩,⟨Z1307,Z5258,Z1307,Z1307⟩,⟨Z2201,(R (R Z6466 u21 21) u85 85),Z2201,Z2201⟩,⟨(R u91 Z3032 91),(R (R Z7337 u21 21) u85 85),(R u91 Z3032 91),(R u91 Z3032 91)⟩⟩,⟨⟨Z568,Z4236,Z568,Z568⟩,⟨(R u32 Z1534 32),Z5566,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2345 u101 101),(R (R Z6823 u21 21) u85 85),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3251,(R (R Z7575 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z748,Z4761,Z748,Z748⟩,⟨Z1796,Z5951,Z1796,Z1796⟩,⟨(R u112 Z2484 112),Z7016,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3437⟩⟩,⟨⟨⟨Z180,Z3733,Z180,Z180⟩,⟨(R Z1121 u54 54),Z5095,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2047 48),(R Z6262 u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2823,Z7170,Z2823,Z2823⟩⟩,⟨⟨Z342,Z3898,Z342,Z342⟩,⟨(R u91 Z1396 91),Z5291,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2231,Z6578,Z2231,Z2231⟩,⟨Z3101,Z7396,Z3101,Z3101⟩⟩,⟨⟨Z628,Z4389,Z628,Z628⟩,⟨(R u32 Z1581 32),Z5640,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z6895,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7617,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4825,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1853,Z6006,Z1853,Z1853⟩,⟨Z2645,(R Z7046 u74 74),Z2645,Z2645⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3793,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1181,Z5145,Z1181,Z1181⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6326,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2870 118),(R Z7223 u74 74),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z383,Z4053,Z383,Z383⟩,⟨(R u96 (R u91 Z1440 91) 96),Z5368,(R u96 (R u91 Z1440 91) 96),(R u96 (R u91 Z1440 91) 96)⟩,⟨(R u48 Z2260 48),Z6664,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3140,(R (R Z7433 u21 21) u85 85),Z3140,Z3140⟩⟩,⟨⟨Z664,Z4561,Z664,Z664⟩,⟨(R u32 Z1633 32),Z5765,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2428 112),Z6925,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3339,(R (R Z7669 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z928,Z4903,Z928,Z928⟩,⟨Z1885,Z6090,Z1885,Z1885⟩,⟨(R Z2676 u115 115),Z7079,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3534⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3847,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1215 32),Z5192,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u34 Z2154 34),(R (R Z6403 u21 21) u85 85),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2988,(R Z7291 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4121,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1498 89),Z5474,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2311,Z6745,Z2311,Z2311⟩,⟨(R u118 Z3189 118),(R (R Z7511 u21 21) u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z706,Z4681,Z706,Z706⟩,⟨(R u96 Z1655 96),Z5837,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3399,(R Z7816 u101 101),Z3399,Z3399⟩⟩,⟨⟨Z999,Z5002,Z999,Z999⟩,⟨(R u118 Z1966 118),(R Z6140 u101 101),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2771 118),Z7104,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1034,Z5066,Z1034,Z1034⟩,⟨(R Z2024 u101 101),(R Z6212 u74 74),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2796,(R Z7150 u101 101),Z2796,Z2796⟩⟩,⟨⟨Z302,Z3873,Z302,Z302⟩,⟨(R Z1329 u25 25),Z5262,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2206,(R (R Z6478 u21 21) u85 85),Z2206,Z2206⟩,⟨Z3052,(R (R Z7342 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z591,Z4249,Z591,Z591⟩,⟨(R u96 Z1548 96),Z5583,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),(R (R Z6828 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3258,Z7598,Z3258,Z3258⟩⟩,⟨⟨Z765,Z4774,Z765,Z765⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5964 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7023,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3446⟩⟩,⟨⟨⟨Z186,Z3759,Z186,Z186⟩,⟨Z1138,Z5105,Z1138,Z1138⟩,⟨(R u112 Z2061 112),Z6284,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2834 u115 115),(R Z7186 u74 74),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z3981,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u91 (R u89 Z1400 89) 91),Z5304,(R u91 (R u89 Z1400 89) 91),(R u91 (R u89 Z1400 89) 91)⟩,⟨Z2238,Z6600,Z2238,Z2238⟩,⟨Z3108,Z7410,Z3108,Z3108⟩⟩,⟨⟨Z638,Z4409,Z638,Z638⟩,⟨(R u96 Z1601 96),Z5720,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),(R Z6904 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3320,(R (R Z7654 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z883,Z4861,Z883,Z883⟩,⟨(R Z1865 u98 98),Z6020,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7052 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3800,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1195 u85 85),Z5158,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2130 u121 121),Z6348,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2891,(R (R (R Z7231 u21 21) u74 74) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z391,Z4069,Z391,Z391⟩,⟨(R u96 Z1450 96),Z5381,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),Z6716,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3152 u121 121),Z7487,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z4585,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1643 96),Z5785,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z6930,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3357,(R (R Z7674 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R Z933 u81 81),Z4916,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1892 u33 33),(R Z6104 u74 74),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2681,(R Z7087 u101 101),Z2681,Z2681⟩,Z3566⟩⟩,⟨⟨⟨Z284,Z3852,Z284,Z284⟩,⟨(R u96 Z1229 96),Z5211,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2165,Z6422,Z2165,Z2165⟩,⟨(R Z2993 u121 121),Z7311,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z519,Z4153,Z519,Z519⟩,⟨(R u89 Z1505 89),Z5513,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2315,(R (R Z6781 u21 21) u85 85),Z2315,Z2315⟩,⟨(R u118 Z3201 118),(R Z7539 u101 101),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z721,Z4717,Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5852,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2472 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3417⟩,⟨⟨Z1013,Z5020,Z1013,Z1013⟩,⟨Z1989,Z6158,Z1989,Z1989⟩,⟨(R u118 Z2775 118),(R (R Z7111 u21 21) u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨Z159,Z3684,Z159,Z159⟩,⟨Z1039,Z5070,Z1039,Z1039⟩,⟨Z2028,Z6236,Z2028,Z2028⟩,⟨Z2807,Z7155,Z2807,Z2807⟩⟩,⟨⟨Z314,Z3877,Z314,Z314⟩,⟨(R u89 Z1340 89),Z5266,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2219,(R (R Z6485 u21 21) u85 85),Z2219,Z2219⟩,⟨Z3077,(R Z7375 u101 101),Z3077,Z3077⟩⟩,⟨⟨(R Z613 u74 74),Z4288,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1558 96),Z5609,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z6872,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3264,(R Z7605 u101 101),Z3264,Z3264⟩⟩,⟨⟨Z775,Z4799,Z775,Z775⟩,⟨(R u34 Z1821 34),(R (R Z5981 u21 21) u85 85),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z7035,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,Z3455⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3763,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1142 u85 85),Z5116,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2070 112),Z6300,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2839 u115 115),(R (R (R Z7203 u21 21) u74 74) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z354,Z4012,Z354,Z354⟩,⟨(R u91 Z1406 91),Z5312,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2242,(R Z6614 u101 101),Z2242,Z2242⟩,⟨Z3119,Z7422,Z3119,Z3119⟩⟩,⟨⟨(R Z644 u9 9),Z4441,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 (R u91 Z1605 91) 96),Z5733,(R u96 (R u91 Z1605 91) 96),(R u96 (R u91 Z1605 91) 96)⟩,⟨(R u48 Z2403 48),(R Z6910 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3325,(R (R Z7659 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4866,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1869,Z6042,Z1869,Z1869⟩,⟨Z2666,(R Z7060 u101 101),Z2666,Z2666⟩,Z3512⟩⟩,⟨⟨⟨Z256,Z3826,Z256,Z256⟩,⟨Z1199,Z5167,Z1199,Z1199⟩,⟨Z2136,(R (R Z6355 u21 21) u85 85),Z2136,Z2136⟩,⟨Z2962,(R (R (R Z7236 u21 21) u74 74) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z403,Z4093,Z403,Z403⟩,⟨(R u96 Z1457 96),Z5399,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z6725,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3157 u121 121),Z7494,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z677,Z4649,Z677,Z677⟩,⟨(R u96 Z1647 96),Z5801,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),Z6940,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3380,(R (R Z7682 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z960 u3 3) u27 27) u51 51),Z4927,(R (R (R Z960 u3 3) u27 27) u51 51),(R (R (R Z960 u3 3) u27 27) u51 51)⟩,⟨(R Z1897 u33 33),Z6116,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7092,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3613⟩⟩,⟨⟨⟨Z288,Z3856,Z288,Z288⟩,⟨(R u96 Z1238 96),Z5225,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2185 u74 74),(R (R Z6457 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2997 u121 121),(R (R Z7320 u21 21) u85 85),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u27 27),Z4177,(R (R (R Z536 u3 3) u9 9) u27 27),(R (R (R Z536 u3 3) u9 9) u27 27)⟩,⟨Z1519,Z5548,Z1519,Z1519⟩,⟨Z2328,(R (R Z6794 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3222,Z7549,Z3222,Z3222⟩⟩,⟨⟨Z736,Z4733,Z736,Z736⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5868,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2476 112),Z7002,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3424⟩,⟨⟨Z1017,Z5040,Z1017,Z1017⟩,⟨Z1995,Z6168,Z1995,Z1995⟩,⟨(R u118 Z2779 118),(R (R Z7116 u21 21) u85 85),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3660,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1023,Z5058,Z1023,Z1023⟩,⟨Z2009,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2009,Z2009⟩,⟨(R u118 Z2784 118),Z7142,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z294,Z3862,Z294,Z294⟩,⟨(R u96 Z1247 96),Z5236,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2192,(R (R (R Z6463 u21 21) u85 85) u101 101),Z2192,Z2192⟩,⟨(R (R (R Z3023 u27 27) u51 51) u57 57),(R (R Z7334 u21 21) u85 85),(R (R (R Z3023 u27 27) u51 51) u57 57),(R (R (R Z3023 u27 27) u51 51) u57 57)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4216,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z5561,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,(R (R Z6820 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3235,(R (R Z7571 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z742,Z4757,Z742,Z742⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5879,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z7010 u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3704,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1116 u21 21),Z5078,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2041 48),(R (R Z6247 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2817,Z7167,Z2817,Z2817⟩⟩,⟨⟨(R Z326 u3 3),Z3884,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u91 (R u89 Z1388 89) 91),Z5280,(R u91 (R u89 Z1388 89) 91),(R u91 (R u89 Z1388 89) 91)⟩,⟨Z2228,(R (R Z6492 u21 21) u85 85),Z2228,Z2228⟩,⟨Z3093,Z7392,Z3093,Z3093⟩⟩,⟨⟨Z620,Z4344,Z620,Z620⟩,⟨(R u32 Z1575 32),Z5626,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),(R Z6884 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7614,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4818,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1850,Z5996,Z1850,Z1850⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3771,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1173,Z5141,Z1173,Z1173⟩,⟨Z2083,(R Z6318 u101 101),Z2083,Z2083⟩,⟨(R Z2866 u54 54),(R (R (R Z7215 u21 21) u74 74) u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z379,Z4037,Z379,Z379⟩,⟨(R u32 Z1430 32),Z5342,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),Z6632,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3131 u57 57),(R (R Z7430 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z658,Z4537,Z658,Z658⟩,⟨(R u32 Z1628 32),Z5749,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),(R (R Z6920 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3333,(R (R (R Z7665 u21 21) u85 85) u101 101),Z3333,Z3333⟩⟩,⟨⟨Z925,Z4879,Z925,Z925⟩,⟨Z1879,Z6074,Z1879,Z1879⟩,⟨Z2673,Z7069,Z2673,Z2673⟩,Z3530⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3831,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1209 32),Z5185,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2146,Z6392,Z2146,Z2146⟩,⟨Z2984,(R Z7282 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z475,Z4109,Z475,Z475⟩,⟨(R (R Z1487 u21 21) u25 25),Z5417,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2295,(R (R Z6736 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3181,(R (R Z7508 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z695,Z4664,Z695,Z695⟩,⟨(R u96 Z1652 96),Z5832,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z6964,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,(R (R Z7687 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z991,Z4971,Z991,Z991⟩,⟨(R u34 Z1937 34),Z6134,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 Z2768 118),Z7100,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3666,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1029,Z5063,Z1029,Z1029⟩,⟨Z2021,(R (R Z6202 u74 74) u101 101),Z2021,Z2021⟩,⟨Z2789,(R Z7146 u101 101),Z2789,Z2789⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨Z1324,Z5259,Z1324,Z1324⟩,⟨Z2203,(R (R Z6468 u21 21) u85 85),Z2203,Z2203⟩,⟨(R u91 Z3035 91),(R (R Z7339 u21 21) u85 85),(R u91 Z3035 91),(R u91 Z3035 91)⟩⟩,⟨⟨Z586,Z4237,Z586,Z586⟩,⟨(R u32 Z1535 32),Z5568,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2346 u101 101),(R (R Z6825 u21 21) u85 85),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3252,(R (R Z7576 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z749,Z4763,Z749,Z749⟩,⟨(R Z1812 u115 115),Z5956,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2485 112),Z7018,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3439⟩⟩,⟨⟨⟨Z183,Z3735,Z183,Z183⟩,⟨Z1133,Z5097,Z1133,Z1133⟩,⟨(R u48 Z2048 48),Z6266,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2827,Z7171,Z2827,Z2827⟩⟩,⟨⟨Z346,Z3946,Z346,Z346⟩,⟨(R u91 (R u89 Z1397 89) 91),Z5293,(R u91 (R u89 Z1397 89) 91),(R u91 (R u89 Z1397 89) 91)⟩,⟨Z2235,Z6580,Z2235,Z2235⟩,⟨Z3103,(R (R Z7399 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z632,Z4392,Z632,Z632⟩,⟨(R u32 Z1582 32),Z5649,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z6898,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3317,Z7621,Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4828,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1854,Z6008,Z1854,Z1854⟩,⟨Z2646,(R Z7049 u74 74),Z2646,Z2646⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3794,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1184,Z5146,Z1184,Z1184⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6328,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2878 118),(R Z7224 u74 74),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z385,Z4057,Z385,Z385⟩,⟨(R u96 (R u91 Z1444 91) 96),Z5374,(R u96 (R u91 Z1444 91) 96),(R u96 (R u91 Z1444 91) 96)⟩,⟨(R u48 Z2261 48),Z6698,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,Z7455,Z3141,Z3141⟩⟩,⟨⟨(R Z665 u73 73),Z4565,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1636 32),Z5767,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),Z6926,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3341,(R (R Z7670 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨(R Z930 u81 81),Z4904,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1886,Z6092,Z1886,Z1886⟩,⟨(R Z2677 u115 115),Z7082,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3536⟩⟩,⟨⟨⟨Z276,Z3848,Z276,Z276⟩,⟨(R u32 Z1218 32),Z5197,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2155,(R (R Z6404 u21 21) u85 85),Z2155,Z2155⟩,⟨Z2989,(R (R Z7295 u21 21) u85 85),Z2989,Z2989⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4124,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1499 89),Z5505,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2312,(R (R (R Z6752 u21 21) u74 74) u85 85),Z2312,Z2312⟩,⟨Z3190,(R Z7531 u101 101),Z3190,Z3190⟩⟩,⟨⟨Z707,Z4689,Z707,Z707⟩,⟨(R u96 Z1656 96),Z5846,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6974 u21 21) u85 85) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3412,Z7851,Z3412,Z3412⟩⟩,⟨⟨Z1005,Z5007,Z1005,Z1005⟩,⟨(R u118 Z1970 118),Z6146,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2772 118),Z7105,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3675,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1036,Z5067,Z1036,Z1036⟩,⟨(R Z2025 u101 101),(R Z6224 u74 74),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2797,(R Z7151 u101 101),Z2797,Z2797⟩⟩,⟨⟨Z308,Z3874,Z308,Z308⟩,⟨(R u89 Z1335 89),Z5263,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2209,(R (R Z6480 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3054,(R Z7371 u101 101),Z3054,Z3054⟩⟩,⟨⟨Z600,Z4253,Z600,Z600⟩,⟨(R u96 Z1549 96),Z5585,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R Z6857 u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3260,Z7599,Z3260,Z3260⟩⟩,⟨⟨Z771,Z4775,Z771,Z771⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨(R u113 Z2507 113),Z7031,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩⟩,⟨⟨⟨Z187,Z3760,Z187,Z187⟩,⟨(R u118 Z1139 118),Z5106,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2064 112),Z6286,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2835 u115 115),(R Z7188 u74 74),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z351 u67 67),Z3985,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u91 (R u89 Z1401 89) 91),Z5305,(R u91 (R u89 Z1401 89) 91),(R u91 (R u89 Z1401 89) 91)⟩,⟨Z2239,(R Z6602 u101 101),Z2239,Z2239⟩,⟨Z3109,(R (R Z7411 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R Z639 u9 9),Z4417,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1602 96),Z5724,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3321,(R (R Z7656 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z894,Z4862,Z894,Z894⟩,⟨(R Z1866 u98 98),Z6022,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7053,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3820,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R Z1196 u85 85),Z5160,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6352,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2946,(R (R (R Z7232 u21 21) u74 74) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z392,Z4077,Z392,Z392⟩,⟨(R u96 Z1451 96),Z5389,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3153 u121 121),(R (R Z7489 u21 21) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z4633,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1644 96),Z5787,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3359,(R (R Z7675 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨(R Z934 u81 81),Z4919,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1893 u33 33),Z6106,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u49 Z2692 49),Z7088,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3589⟩⟩,⟨⟨⟨Z285,Z3853,Z285,Z285⟩,⟨(R u96 Z1232 96),Z5213,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2168,Z6440,Z2168,Z2168⟩,⟨(R Z2994 u121 121),(R Z7312 u101 101),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u27 27),Z4161,(R (R (R Z533 u3 3) u9 9) u27 27),(R (R (R Z533 u3 3) u9 9) u27 27)⟩,⟨Z1508,Z5537,Z1508,Z1508⟩,⟨Z2316,Z6784,Z2316,Z2316⟩,⟨(R u118 Z3202 118),(R Z7542 u101 101),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z723 u74 74),Z4720,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5859,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2473 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3418⟩,⟨⟨Z1014,Z5028,Z1014,Z1014⟩,⟨Z1990,Z6160,Z1990,Z1990⟩,⟨(R u118 Z2776 118),(R (R Z7112 u21 21) u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨Z160,Z3697,Z160,Z160⟩,⟨Z1040,Z5071,Z1040,Z1040⟩,⟨(R Z2029 u101 101),Z6238,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2809 u51 51),Z7156,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z315,Z3878,Z315,Z315⟩,⟨(R u89 Z1342 89),Z5267,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2223,(R (R Z6486 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3078,(R Z7376 u101 101),Z3078,Z3078⟩⟩,⟨⟨(R Z614 u74 74),Z4289,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1559 96),Z5610,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z6873,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7608 u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z777,Z4805,Z777,Z777⟩,⟨(R u34 Z1822 34),(R (R Z5982 u21 21) u85 85),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7037 u74 74),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3456⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3764,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R (R Z6301 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2840,(R Z7206 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z357,Z4017,Z357,Z357⟩,⟨(R u91 Z1411 91),Z5330,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u48 Z2243 48),(R Z6616 u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3120,(R (R Z7425 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨Z647,Z4457,Z647,Z647⟩,⟨(R u96 Z1606 96),Z5743,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),(R Z6911 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3326,(R (R (R Z7660 u21 21) u85 85) u101 101),Z3326,Z3326⟩⟩,⟨⟨Z920,Z4868,Z920,Z920⟩,⟨(R Z1870 u98 98),(R (R Z6053 u21 21) u85 85),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2667,Z7062,Z2667,Z2667⟩,Z3514⟩⟩,⟨⟨⟨Z261,Z3827,Z261,Z261⟩,⟨(R Z1200 u85 85),Z5173,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u34 Z2138 34),(R (R Z6356 u21 21) u85 85),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7237 u21 21) u74 74) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z404,Z4096,Z404,Z404⟩,⟨(R u96 Z1458 96),Z5400,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),Z6728,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,(R (R Z7503 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z678,Z4652,Z678,Z678⟩,⟨(R u96 Z1648 96),Z5810,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),Z6943,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3384,(R (R Z7683 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z962 u3 3) u27 27) u51 51),Z4931,(R (R (R Z962 u3 3) u27 27) u51 51),(R (R (R Z962 u3 3) u27 27) u51 51)⟩,⟨Z1924,Z6120,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7093,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3614⟩⟩,⟨⟨⟨Z289,Z3857,Z289,Z289⟩,⟨(R u96 Z1241 96),Z5227,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z6458 u21 21) u85 85),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z2999,Z7323,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u27 27),Z4185,(R (R (R Z538 u3 3) u9 9) u27 27),(R (R (R Z538 u3 3) u9 9) u27 27)⟩,⟨(R u32 Z1520 32),Z5550,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2331,(R (R Z6806 u21 21) u85 85),Z2331,Z2331⟩,⟨Z3224,Z7551,Z3224,Z3224⟩⟩,⟨⟨Z737,Z4741,Z737,Z737⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5870,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2477 112),Z7003,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3427⟩,⟨⟨Z1018,Z5050,Z1018,Z1018⟩,⟨Z1996,(R Z6172 u74 74),Z1996,Z1996⟩,⟨(R u118 Z2780 118),(R (R Z7117 u21 21) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5059,Z1025,Z1025⟩,⟨Z2010,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2010,Z2010⟩,⟨(R u118 Z2785 118),Z7143,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z295,Z3863,Z295,Z295⟩,⟨(R u91 (R u89 Z1281 89) 91),Z5237,(R u91 (R u89 Z1281 89) 91),(R u91 (R u89 Z1281 89) 91)⟩,⟨Z2193,(R (R (R Z6464 u21 21) u85 85) u101 101),Z2193,Z2193⟩,⟨(R (R (R Z3025 u27 27) u51 51) u57 57),(R (R (R Z7335 u21 21) u85 85) u101 101),(R (R (R Z3025 u27 27) u51 51) u57 57),(R (R (R Z3025 u27 27) u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4221,Z565,Z565⟩,⟨(R u32 Z1532 32),Z5563,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2342 u101 101),(R (R (R Z6821 u21 21) u85 85) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3248,(R (R Z7572 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z746,Z4758,Z746,Z746⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5923 u101 101),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z7013 u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3434⟩⟩,⟨⟨⟨Z178,Z3706,Z178,Z178⟩,⟨(R (R Z1117 u21 21) u54 54),Z5083,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u48 Z2044 48),(R (R Z6248 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2821,Z7168,Z2821,Z2821⟩⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,⟨(R u91 (R u89 Z1389 89) 91),Z5287,(R u91 (R u89 Z1389 89) 91),(R u91 (R u89 Z1389 89) 91)⟩,⟨Z2229,(R Z6572 u101 101),Z2229,Z2229⟩,⟨Z3094,Z7394,Z3094,Z3094⟩⟩,⟨⟨Z621,Z4357,Z621,Z621⟩,⟨(R u32 Z1576 32),Z5634,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7615,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4821,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1851,(R Z5998 u101 101),Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z7044 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3773,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1174 u21 21),Z5143,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2084,(R Z6320 u101 101),Z2084,Z2084⟩,⟨(R u118 Z2867 118),(R Z7220 u74 74),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z380,Z4045,Z380,Z380⟩,⟨(R u32 Z1431 32),Z5345,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),Z6646,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3134,(R (R Z7431 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z659,Z4541,Z659,Z659⟩,⟨(R u32 Z1629 32),Z5752,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z6923,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3335,(R (R (R Z7666 u21 21) u85 85) u101 101),Z3335,Z3335⟩⟩,⟨⟨Z926,Z4882,Z926,Z926⟩,⟨Z1880,Z6080,Z1880,Z1880⟩,⟨Z2674,(R (R Z7070 u21 21) u85 85),Z2674,Z2674⟩,Z3531⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3832,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1210 32),Z5186,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u34 Z2151 34),(R (R Z6401 u21 21) u85 85),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2985,(R Z7287 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z478,Z4113,Z478,Z478⟩,⟨(R (R Z1488 u21 21) u25 25),Z5422,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2305,(R Z6740 u101 101),Z2305,Z2305⟩,⟨(R Z3182 u54 54),(R (R Z7509 u21 21) u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z697,Z4665,Z697,Z697⟩,⟨(R u96 Z1653 96),Z5834,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z6968,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3395,(R Z7805 u101 101),Z3395,Z3395⟩⟩,⟨⟨Z992,Z4981,Z992,Z992⟩,⟨(R u34 Z1942 34),(R Z6137 u101 101),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 Z2769 118),Z7101,(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3668,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,Z5064,Z1030,Z1030⟩,⟨Z2022,(R Z6208 u74 74),Z2022,Z2022⟩,⟨Z2791,(R Z7148 u101 101),Z2791,Z2791⟩⟩,⟨⟨Z299,Z3869,Z299,Z299⟩,⟨Z1327,Z5260,Z1327,Z1327⟩,⟨Z2204,(R (R Z6470 u21 21) u85 85),Z2204,Z2204⟩,⟨(R u91 Z3044 91),(R (R Z7340 u21 21) u85 85),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z588,Z4241,Z588,Z588⟩,⟨(R u96 Z1546 96),Z5571,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2347 u101 101),(R (R Z6826 u21 21) u85 85),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3253,(R (R Z7577 u21 21) u85 85),Z3253,Z3253⟩⟩,⟨⟨Z761,Z4769,Z761,Z761⟩,⟨(R (R Z1814 u67 67) u115 115),Z5958,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),Z7019,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3441⟩⟩,⟨⟨⟨Z184,Z3756,Z184,Z184⟩,⟨(R u118 Z1134 118),Z5100,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2050 48),Z6270,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2829,(R (R (R Z7176 u21 21) u74 74) u85 85),Z2829,Z2829⟩⟩,⟨⟨(R Z347 u67 67),Z3973,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u91 (R u89 Z1398 89) 91),Z5298,(R u91 (R u89 Z1398 89) 91),(R u91 (R u89 Z1398 89) 91)⟩,⟨Z2236,Z6588,Z2236,Z2236⟩,⟨Z3104,(R Z7403 u101 101),Z3104,Z3104⟩⟩,⟨⟨Z633,Z4396,Z633,Z633⟩,⟨(R u96 (R u91 Z1599 91) 96),Z5652,(R u96 (R u91 Z1599 91) 96),(R u96 (R u91 Z1599 91) 96)⟩,⟨(R u112 Z2386 112),(R Z6901 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3318,(R (R (R Z7652 u21 21) u85 85) u101 101),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4854,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,Z6014,Z1863,Z1863⟩,⟨Z2647,(R Z7050 u74 74),Z2647,Z2647⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3797,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1191,Z5147,Z1191,Z1191⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6334,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2879 118),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z386,Z4061,Z386,Z386⟩,⟨(R u96 (R u91 Z1445 91) 96),Z5375,(R u96 (R u91 Z1445 91) 96),(R u96 (R u91 Z1445 91) 96)⟩,⟨(R u112 Z2269 112),Z6710,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3147,Z7475,Z3147,Z3147⟩⟩,⟨⟨(R Z666 u73 73),Z4576,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1638 32),Z5770,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2430 112),Z6928,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3351,(R (R Z7671 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R Z931 u81 81),Z4910,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1887,Z6098,Z1887,Z1887⟩,⟨(R Z2678 u115 115),(R (R Z7083 u21 21) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3540⟩⟩,⟨⟨⟨Z277,Z3849,Z277,Z277⟩,⟨(R u32 Z1219 32),Z5198,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u34 Z2156 34),(R Z6418 u101 101),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2991,Z7301,Z2991,Z2991⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4148,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1502,Z5508,Z1502,Z1502⟩,⟨Z2313,(R (R Z6767 u21 21) u85 85),Z2313,Z2313⟩,⟨(R u118 Z3192 118),Z7535,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z718 u74 74),Z4709,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1657 96),Z5847,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2468 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3413⟩,⟨⟨Z1010,Z5012,Z1010,Z1010⟩,⟨(R (R Z1972 u98 98) u101 101),Z6148,(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨(R u118 Z2773 118),(R (R Z7109 u21 21) u85 85),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨Z141,Z3677,Z141,Z141⟩,⟨Z1037,Z5068,Z1037,Z1037⟩,⟨(R Z2026 u101 101),(R Z6228 u74 74),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2801,Z7152,Z2801,Z2801⟩⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,⟨(R u89 Z1337 89),Z5264,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2217,(R (R Z6482 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3056,(R Z7373 u101 101),Z3056,Z3056⟩⟩,⟨⟨Z611,Z4276,Z611,Z611⟩,⟨(R u96 Z1556 96),Z5586,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R Z6860 u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3261,Z7601,Z3261,Z3261⟩⟩,⟨⟨Z773,Z4779,Z773,Z773⟩,⟨(R u34 Z1819 34),Z5970,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2509 113),Z7033,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3452⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3761,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u118 Z1140 118),Z5107,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2065 112),Z6290,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2836 u115 115),(R (R (R Z7190 u21 21) u74 74) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z3993,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u91 (R u89 Z1402 89) 91),Z5306,(R u91 (R u89 Z1402 89) 91),(R u91 (R u89 Z1402 89) 91)⟩,⟨Z2240,(R Z6606 u101 101),Z2240,Z2240⟩,⟨Z3113,(R Z7415 u101 101),Z3113,Z3113⟩⟩,⟨⟨(R Z640 u9 9),Z4429,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 (R u91 Z1603 91) 96),Z5727,(R u96 (R u91 Z1603 91) 96),(R u96 (R u91 Z1603 91) 96)⟩,⟨(R u112 Z2390 112),(R Z6908 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3322,(R (R Z7657 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4863,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1867 u98 98),Z6026,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7054,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3506⟩⟩,⟨⟨⟨Z247,Z3821,Z247,Z247⟩,⟨(R Z1197 u85 85),Z5164,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z6353 u21 21) u85 85),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2958,(R (R (R Z7234 u21 21) u74 74) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z400,Z4081,Z400,Z400⟩,⟨(R u96 Z1452 96),Z5393,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z6723 u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3154 u121 121),Z7492,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z671,Z4637,Z671,Z671⟩,⟨(R u96 Z1645 96),Z5788,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R Z6938 u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3372,(R (R Z7676 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z936,Z4920,Z936,Z936⟩,⟨(R Z1894 u33 33),Z6112,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2693 49),Z7089,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3593⟩⟩,⟨⟨⟨Z286,Z3854,Z286,Z286⟩,⟨(R u96 Z1235 96),Z5217,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2183 u98 98),Z6446,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2995 u121 121),Z7318,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4165,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1511 89),Z5543,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2319,Z6787,Z2319,Z2319⟩,⟨Z3207,(R Z7544 u101 101),Z3207,Z3207⟩⟩,⟨⟨Z724,Z4725,Z724,Z724⟩,⟨(R u34 Z1723 34),Z5862,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2474 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3420⟩,⟨⟨Z1015,Z5030,Z1015,Z1015⟩,⟨Z1992,Z6162,Z1992,Z1992⟩,⟨(R u118 Z2777 118),(R (R Z7114 u21 21) u85 85),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨Z161,Z3699,Z161,Z161⟩,⟨Z1041,Z5072,Z1041,Z1041⟩,⟨(R u48 Z2032 48),Z6240,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2810 u51 51),Z7159,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z316,Z3879,Z316,Z316⟩,⟨Z1348,Z5269,Z1348,Z1348⟩,⟨Z2224,(R (R Z6488 u21 21) u85 85),Z2224,Z2224⟩,⟨Z3080,Z7384,Z3080,Z3080⟩⟩,⟨⟨Z616,Z4301,Z616,Z616⟩,⟨(R u96 Z1560 96),Z5611,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z6878,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7610 u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4806,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1828,(R (R Z5983 u21 21) u85 85),Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R Z7038 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3765,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1166,Z5138,Z1166,Z1166⟩,⟨(R u112 Z2073 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2861 u54 54),(R Z7208 u74 74),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z374,Z4020,Z374,Z374⟩,⟨Z1413,Z5332,Z1413,Z1413⟩,⟨(R u48 Z2247 48),(R Z6618 u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3121,(R (R (R Z7426 u21 21) u85 85) u101 101),Z3121,Z3121⟩⟩,⟨⟨Z648,Z4465,Z648,Z648⟩,⟨(R u96 Z1607 96),Z5744,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),(R Z6914 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3327,(R (R (R Z7661 u21 21) u85 85) u101 101),Z3327,Z3327⟩⟩,⟨⟨Z921,Z4869,Z921,Z921⟩,⟨Z1873,(R (R Z6054 u21 21) u85 85),Z1873,Z1873⟩,⟨Z2670,Z7064,Z2670,Z2670⟩,Z3515⟩⟩,⟨⟨⟨Z262,Z3828,Z262,Z262⟩,⟨Z1201,Z5178,Z1201,Z1201⟩,⟨(R u34 Z2141 34),Z6368,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7266 u74 74) u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,⟨Z1466,Z5412,Z1466,Z1466⟩,⟨(R u112 Z2286 112),Z6729,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3164,(R (R (R Z7504 u21 21) u85 85) u101 101),Z3164,Z3164⟩⟩,⟨⟨Z679,Z4656,Z679,Z679⟩,⟨(R u96 Z1649 96),Z5813,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),Z6945,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3385,(R (R Z7684 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z967 91),Z4932,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u34 Z1925 34),(R (R Z6121 u21 21) u85 85),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2718 113),Z7094,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3615⟩⟩,⟨⟨⟨Z290,Z3859,Z290,Z290⟩,⟨(R u96 Z1242 96),Z5230,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z6460 u21 21) u85 85),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3005,Z7325,Z3005,Z3005⟩⟩,⟨⟨(R u91 Z544 91),Z4197,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u32 Z1521 32),Z5551,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2333,Z6809,Z2333,Z2333⟩,⟨Z3228,Z7563,Z3228,Z3228⟩⟩,⟨⟨Z738,Z4745,Z738,Z738⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5871,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2478 112),Z7006,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3428⟩,⟨⟨Z1019,Z5053,Z1019,Z1019⟩,⟨Z1997,(R Z6176 u74 74),Z1997,Z1997⟩,⟨(R u118 Z2781 118),(R Z7137 u101 101),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,Z5060,Z1027,Z1027⟩,⟨Z2013,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2013,Z2013⟩,⟨(R u118 Z2786 118),Z7144,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z296,Z3864,Z296,Z296⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5242,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2197,(R (R Z6465 u21 21) u85 85),Z2197,Z2197⟩,⟨Z3031,(R (R Z7336 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z567,Z4224,Z567,Z567⟩,⟨(R u32 Z1533 32),Z5565,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u101 101),(R (R Z6822 u21 21) u85 85),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3250,(R (R Z7574 u21 21) u85 85),Z3250,Z3250⟩⟩,⟨⟨Z747,Z4760,Z747,Z747⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5943,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z7015 u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3436⟩⟩,⟨⟨⟨Z179,Z3710,Z179,Z179⟩,⟨(R (R Z1119 u21 21) u54 54),Z5091,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u48 Z2045 48),Z6258,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2822,Z7169,Z2822,Z2822⟩⟩,⟨⟨Z336,Z3886,Z336,Z336⟩,⟨(R u91 (R u89 Z1390 89) 91),Z5288,(R u91 (R u89 Z1390 89) 91),(R u91 (R u89 Z1390 89) 91)⟩,⟨Z2230,Z6574,Z2230,Z2230⟩,⟨Z3100,Z7395,Z3100,Z3100⟩⟩,⟨⟨Z622,Z4361,Z622,Z622⟩,⟨(R u32 Z1580 32),Z5635,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),(R Z6893 u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7616,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4822,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1852,Z6002,Z1852,Z1852⟩,⟨Z2628,(R (R Z7045 u74 74) u101 101),Z2628,Z2628⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3774,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1180,Z5144,Z1180,Z1180⟩,⟨(R (R Z2105 u9 9) u33 33),Z6322,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u118 Z2869 118),(R Z7221 u74 74),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z382,Z4049,Z382,Z382⟩,⟨(R u32 Z1432 32),Z5363,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),Z6662,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3139,(R (R Z7432 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨Z660,Z4560,Z660,Z660⟩,⟨(R u32 Z1632 32),Z5764,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2411 48),(R Z6924 u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3337,(R (R Z7667 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z927,Z4900,Z927,Z927⟩,⟨Z1881,Z6089,Z1881,Z1881⟩,⟨(R Z2675 u115 115),Z7076,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3533⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3842,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1212 32),Z5189,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u34 Z2153 34),(R (R Z6402 u21 21) u85 85),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2986,(R Z7290 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4117,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1489 u25 25),Z5459,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2310,Z6742,Z2310,Z2310⟩,⟨(R Z3184 u54 54),(R (R Z7510 u21 21) u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z705,Z4669,Z705,Z705⟩,⟨(R u96 Z1654 96),Z5836,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2463 48),Z6969,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3397,(R Z7807 u101 101),Z3397,Z3397⟩⟩,⟨⟨Z993,Z4984,Z993,Z993⟩,⟨(R Z1948 u54 54),(R Z6139 u101 101),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2770 118),Z7103,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,Z5065,Z1031,Z1031⟩,⟨Z2023,(R Z6210 u74 74),Z2023,Z2023⟩,⟨Z2795,(R Z7149 u101 101),Z2795,Z2795⟩⟩,⟨⟨Z300,Z3870,Z300,Z300⟩,⟨(R Z1328 u25 25),Z5261,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2205,(R (R Z6472 u21 21) u85 85),Z2205,Z2205⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7341 u21 21) u85 85),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z590,Z4245,Z590,Z590⟩,⟨(R u96 Z1547 96),Z5581,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3255,(R Z7597 u101 101),Z3255,Z3255⟩⟩,⟨⟨Z764,Z4773,Z764,Z764⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5962 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u49 Z2501 49),Z7020,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3445⟩⟩,⟨⟨⟨Z185,Z3758,Z185,Z185⟩,⟨(R u118 Z1137 118),Z5104,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2058 112),Z6272,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2833,(R (R Z7180 u74 74) u101 101),Z2833,Z2833⟩⟩,⟨⟨(R Z348 u67 67),Z3977,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u91 (R u89 Z1399 89) 91),Z5303,(R u91 (R u89 Z1399 89) 91),(R u91 (R u89 Z1399 89) 91)⟩,⟨Z2237,Z6594,Z2237,Z2237⟩,⟨Z3105,Z7404,Z3105,Z3105⟩⟩,⟨⟨Z634,Z4405,Z634,Z634⟩,⟨(R u96 Z1600 96),Z5712,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),(R Z6902 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3319,(R (R Z7653 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4860,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1864,Z6018,Z1864,Z1864⟩,⟨Z2648,(R Z7051 u74 74),Z2648,Z2648⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3799,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1193,Z5152,Z1193,Z1193⟩,⟨Z2110,Z6340,Z2110,Z2110⟩,⟨(R u118 Z2882 118),(R (R (R (R Z7230 u21 21) u74 74) u85 85) u101 101),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z389,Z4065,Z389,Z389⟩,⟨(R u96 (R u91 Z1446 91) 96),Z5379,(R u96 (R u91 Z1446 91) 96),(R u96 (R u91 Z1446 91) 96)⟩,⟨(R u112 Z2273 112),(R Z6714 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3151,Z7483,Z3151,Z3151⟩⟩,⟨⟨(R Z667 u73 73),Z4577,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1642 32),Z5771,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),Z6929,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3352,(R (R Z7672 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R Z932 u81 81),Z4911,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1891,(R Z6102 u74 74),Z1891,Z1891⟩,⟨(R Z2679 u115 115),Z7086,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3564⟩⟩,⟨⟨⟨Z283,Z3850,Z283,Z283⟩,⟨(R u32 Z1221 32),Z5203,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2159,(R Z6420 u101 101),Z2159,Z2159⟩,⟨Z2992,(R (R Z7308 u21 21) u85 85),Z2992,Z2992⟩⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,⟨(R u89 Z1504 89),Z5511,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2314,(R Z6771 u101 101),Z2314,Z2314⟩,⟨(R u118 Z3193 118),Z7538,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z720 u74 74),Z4713,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1658 96),Z5849,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3415⟩,⟨⟨Z1011,Z5014,Z1011,Z1011⟩,⟨Z1977,Z6156,Z1977,Z1977⟩,⟨(R u118 Z2774 118),(R (R (R Z7110 u21 21) u85 85) u101 101),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨Z158,Z3680,Z158,Z158⟩,⟨Z1038,Z5069,Z1038,Z1038⟩,⟨(R Z2027 u101 101),(R Z6230 u74 74),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2803,Z7154,Z2803,Z2803⟩⟩,⟨⟨Z310,Z3876,Z310,Z310⟩,⟨(R u89 Z1338 89),Z5265,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2218,(R (R Z6484 u21 21) u85 85),Z2218,Z2218⟩,⟨Z3075,(R Z7374 u101 101),Z3075,Z3075⟩⟩,⟨⟨(R Z612 u74 74),Z4285,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1557 96),Z5603,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z6870,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3262,Z7603,Z3262,Z3262⟩⟩,⟨⟨Z774,Z4790,Z774,Z774⟩,⟨(R u34 Z1820 34),Z5974,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2516 113),Z7034,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3454⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3762,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u118 Z1141 118),Z5110,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2067 112),Z6294,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2838 u115 115),(R Z7201 u74 74),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z353,Z4009,Z353,Z353⟩,⟨(R u91 Z1405 91),Z5309,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2241,(R Z6608 u101 101),Z2241,Z2241⟩,⟨Z3115,Z7416,Z3115,Z3115⟩⟩,⟨⟨(R Z643 u9 9),Z4433,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 (R u91 Z1604 91) 96),Z5732,(R u96 (R u91 Z1604 91) 96),(R u96 (R u91 Z1604 91) 96)⟩,⟨(R u48 Z2402 48),(R (R Z6909 u74 74) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3323,(R (R Z7658 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4865,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1868 u98 98),(R Z6036 u74 74),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7056 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3510⟩⟩,⟨⟨⟨Z249,Z3823,Z249,Z249⟩,⟨(R Z1198 u85 85),Z5166,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z6354 u21 21) u85 85),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2959,(R (R (R Z7235 u21 21) u74 74) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z401,Z4085,Z401,Z401⟩,⟨(R u96 Z1456 96),Z5394,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),Z6724,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3156 u121 121),(R Z7493 u101 101),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z676,Z4645,Z676,Z676⟩,⟨(R u96 Z1646 96),Z5795,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),Z6939,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3375,(R (R Z7677 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4926,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1896 u33 33),Z6114,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2698 49),Z7091,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3594⟩⟩,⟨⟨⟨Z287,Z3855,Z287,Z287⟩,⟨(R u96 Z1236 96),Z5224,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6448,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R Z2996 u121 121),Z7319,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R (R Z535 u9 9) u27 27),Z4172,(R (R Z535 u9 9) u27 27),(R (R Z535 u9 9) u27 27)⟩,⟨(R Z1516 u85 85),Z5547,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2327,Z6793,Z2327,Z2327⟩,⟨Z3211,(R Z7545 u101 101),Z3211,Z3211⟩⟩,⟨⟨Z735,Z4732,Z735,Z735⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5865,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2475 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3422⟩,⟨⟨Z1016,Z5039,Z1016,Z1016⟩,⟨Z1993,Z6164,Z1993,Z1993⟩,⟨(R u118 Z2778 118),(R (R Z7115 u21 21) u85 85),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3701,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1095,Z5075,Z1095,Z1095⟩,⟨(R u48 Z2038 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2813 u51 51),Z7161,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z320,Z3880,Z320,Z320⟩,⟨Z1351,Z5272,Z1351,Z1351⟩,⟨Z2226,(R (R Z6489 u21 21) u85 85),Z2226,Z2226⟩,⟨Z3086,Z7386,Z3086,Z3086⟩⟩,⟨⟨(R Z617 u74 74),Z4309,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1561 96),Z5624,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z6881,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7611 u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4816,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u34 Z1834 34),(R (R Z5984 u21 21) u85 85),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2552 113),(R Z7039 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3462⟩⟩,⟨⟨⟨Z194,Z3767,Z194,Z194⟩,⟨Z1167,Z5139,Z1167,Z1167⟩,⟨(R u112 Z2074 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2864 u54 54),(R Z7209 u74 74),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z377,Z4021,Z377,Z377⟩,⟨(R u32 Z1425 32),Z5336,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),(R Z6622 u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3126 u57 57),(R (R Z7427 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z652,Z4528,Z652,Z652⟩,⟨(R u96 Z1608 96),Z5745,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),(R Z6915 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3328,(R (R (R Z7663 u21 21) u85 85) u101 101),Z3328,Z3328⟩⟩,⟨⟨Z922,Z4875,Z922,Z922⟩,⟨Z1874,(R (R Z6056 u21 21) u85 85),Z1874,Z1874⟩,⟨Z2671,Z7067,Z2671,Z2671⟩,Z3527⟩⟩,⟨⟨⟨Z263,Z3829,Z263,Z263⟩,⟨(R u32 Z1203 32),Z5183,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u34 Z2144 34),Z6378,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7279 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z471,Z4101,Z471,Z471⟩,⟨Z1476,Z5414,Z1476,Z1476⟩,⟨(R u112 Z2287 112),Z6730,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3179 u54 54),(R (R Z7505 u21 21) u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z680,Z4657,Z680,Z680⟩,⟨(R u96 Z1650 96),Z5815,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3392,(R (R Z7685 u21 21) u85 85),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4939,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1929 34),(R (R Z6122 u21 21) u85 85),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u118 Z2763 118),(R (R Z7095 u21 21) u85 85),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3616⟩⟩,⟨⟨⟨Z292,Z3860,Z292,Z292⟩,⟨(R u96 Z1244 96),Z5231,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R (R Z6461 u21 21) u85 85) u101 101),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7326,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4201,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u32 Z1522 32),Z5558,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2334,Z6812,Z2334,Z2334⟩,⟨Z3229,(R (R Z7569 u21 21) u85 85),Z3229,Z3229⟩⟩,⟨⟨Z739,Z4751,Z739,Z739⟩,⟨Z1765,Z5872,Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z7007,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3430⟩,⟨⟨Z1021,Z5056,Z1021,Z1021⟩,⟨Z2001,(R Z6178 u74 74),Z2001,Z2001⟩,⟨(R u118 Z2782 118),Z7139,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34129 ok34129)
