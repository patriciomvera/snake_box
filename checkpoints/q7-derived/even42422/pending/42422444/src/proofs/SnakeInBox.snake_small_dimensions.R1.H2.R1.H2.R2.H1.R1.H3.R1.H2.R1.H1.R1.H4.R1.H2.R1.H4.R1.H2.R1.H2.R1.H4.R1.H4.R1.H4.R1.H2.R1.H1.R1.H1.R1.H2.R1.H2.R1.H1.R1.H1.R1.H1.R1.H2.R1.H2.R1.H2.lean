import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28794 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783705504496336912) (lf 90117) (lf 90117)) (node (lf 3288702993) (lf 6641539521041959993372) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785989) (lf 74770146426888) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955257345633878072) (lf 945847186716147748) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 96217938927759) (lf 927831144039825438) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416524441) (lf 9150566932148176764958) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356819) (lf 7748380185467472363532) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 1126007667169984562) (lf 1056889) (lf 1056889))) (node (node (lf 10330428900450345598984) (lf 1135002771931029550) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2105533) (lf 88520215904270) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 1062927584633176078) (lf 1810649) (lf 1810649)) (lf 3326245)) (node (node (lf 100617059377319) (lf 5829855753602429288464) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906480269) (lf 141300532297778) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107185) (lf 8560235088593331830806) (lf 132507192107185) (lf 132507192107185)) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 1134986279256612880) (lf 22541666230281) (lf 22541666230281)) (node (lf 168228903354419) (lf 8043591149838238384156) (lf 168228903354419) (lf 168228903354419)) (node (lf 103366625961301253300994070) (lf 1044909887320375304) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523849851) (lf 945863679390810148) (lf 8523849851) (lf 8523849851))) (node (node (lf 82209907429036952849072140) (lf 783718705078321192) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 499757) (lf 7896017206044386557996) (lf 499757) (lf 499757)) (node (lf 16980353243) (lf 8781532961585907662860) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 1108015258624950322) (lf 3326211) (lf 3326211))) (node (node (lf 6107127819) (lf 1116992774085738550) (lf 6107127819) (lf 6107127819)) (node (lf 14228750533) (lf 1157552657650221078) (lf 14228750533) (lf 14228750533)) (node (lf 16712081641) (lf 8781596013080202592270) (lf 16712081641) (lf 16712081641)) (lf 3391789)) (node (node (lf 1044936280432255142) (lf 7526983229984559317008) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14966972615) (lf 1071965573770756166) (lf 14966972615) (lf 14966972615)) (node (lf 16846315731) (lf 137447141048346) (lf 16846315731) (lf 16846315731)) (lf 3244399))) (node (node (node (lf 1155211) (lf 1080947480969371672) (lf 1155211) (lf 1155211)) (node (lf 65424633159703) (lf 7895981169550786134046) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 9003083039456151584776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 1126030756914511908) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537345171) (lf 810742501865848876) (lf 10537345171) (lf 10537345171)) (node (lf 516151) (lf 9371909859828724056118) (lf 516151) (lf 516151)) (node (lf 6376054815) (lf 675618012786769934) (lf 6376054815) (lf 6376054815)) (node (lf 3326223) (lf 9076743947946906239044) (lf 3326223) (lf 3326223))) (node (node (lf 86441664369572614550798350) (lf 1144027565989544014) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15638077637) (lf 115459526115354) (lf 15638077637) (lf 15638077637)) (node (lf 132507057627309) (lf 1098960780235325462) (lf 132507057627309) (lf 132507057627309)) (lf 3547567)) (node (node (lf 59926403915789) (lf 5829873772398985314328) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 630578716367486984) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 134148203626522) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 963859940924637212) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655849) (lf 8855256897381701435422) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 945832893064888332) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634747966) (lf 7748524314949199642662) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 47832447000599) (lf 1144008874291871788) (lf 47832447000599) (lf 47832447000599)) (node (lf 516129) (lf 1044909887320236040) (lf 516129) (lf 516129)) (node (lf 778321) (lf 945833992576598030) (lf 778321) (lf 778321)) (node (lf 3244315) (lf 9224444002425929318470) (lf 3244315) (lf 3244315))) (node (node (lf 1319065) (lf 1117012565295038554) (lf 1319065) (lf 1319065)) (node (lf 119860593524874) (lf 10804936740) (lf 119860593524874) (lf 119860593524874)) (node (lf 132507191861423) (lf 9002758787979561713686) (lf 132507191861423) (lf 132507191861423)) (lf 3277139)) (node (node (lf 131403519221927) (lf 9371657641756916432920) (lf 131403519221927) (lf 131403519221927)) (node (lf 120410819158163) (lf 675614713312362504) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775538359) (lf 1071972167417741338) (lf 136905775538359) (lf 136905775538359)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 918823943845543952) (lf 1204363) (lf 1204363)) (node (lf 7583703057) (lf 7822131141761518780444) (lf 7583703057) (lf 7583703057)) (node (lf 14564368581) (lf 1125974681820889096) (lf 14564368581) (lf 14564368581)) (node (lf 136905775456441) (lf 1098969576328445988) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 113811198828687) (lf 981874339568369694) (lf 113811198828687) (lf 113811198828687)) (node (lf 499739) (lf 9298239963929923944478) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 9224119711366920847372) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 1098987168514752562) (lf 2105593) (lf 2105593))) (node (node (lf 10268893321) (lf 927840490224205876) (lf 10268893321) (lf 10268893321)) (node (lf 1450145) (lf 1071945231530573838) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 1125977980355887118) (lf 1777873) (lf 1777873)) (lf 3260711)) (node (node (lf 1384489) (lf 6641512492847125954576) (lf 1384489) (lf 1384489)) (node (lf 130306960629901) (lf 141302814277682) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057856721) (lf 9076870023447705403414) (lf 132507057856721) (lf 132507057856721)) (lf 3195235))) (node (node (node (lf 10268844169) (lf 734173610880778264) (lf 10268844169) (lf 10268844169)) (node (lf 64324987412517) (lf 8043708243428550230044) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 1125974681821003784) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140443) (lf 1062958370958917668) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 114908697059469) (lf 918826688061136936) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094074909) (lf 9371756731943835041836) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 9224263826554996965388) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 1126030756914511922) (lf 3514795) (lf 3514795))) (node (node (lf 10478020867438799962124) (lf 963882481382768716) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1468220762757849154) (lf 1107974029086474262) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 136355549880488) (lf 9224416950041839468558) (lf 136355549880488) (lf 136355549880488)) (lf 3309875)) (node (node (lf 1044936280432255112) (lf 8043492064049366286352) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14966972559) (lf 1071984265468428392) (lf 14966972559) (lf 14966972559)) (node (lf 68727597867061) (lf 945847186716147738) (lf 68727597867061) (lf 68727597867061)) (lf 3441009))) (node (node (node (lf 24740957921293) (lf 1144003925751349272) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015642742935) (lf 7895990176750040891422) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 7231763265011608305676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245789) (lf 891803990382493734) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12147990681) (lf 927836092177694764) (lf 12147990681) (lf 12147990681)) (node (lf 4228309023) (lf 9298276037806919712880) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 78068681228302) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 9224434994127162933316) (lf 3457297) (lf 3457297))) (node (node (lf 855771900802154638) (lf 1080980466318344259) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15637979273) (lf 129753177489434) (lf 15637979273) (lf 15637979273)) (node (lf 131957301805228) (lf 82466727821334) (lf 131957301805228) (lf 131957301805228)) (lf 3342661)) (node (node (lf 129754184654988) (lf 8043483061248158040088) (lf 129754184654988) (lf 129754184654988)) (node (lf 1712333) (lf 7748263089678137262088) (lf 1712333) (lf 1712333)) (node (lf 1135043461982617780) (lf 945863679390810138) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3219847))) (node (node (node (lf 918828892453707914) (lf 1134996726765027356) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825639449) (lf 7896125284738862252062) (lf 3825639449) (lf 3825639449)) (node (lf 2040025) (lf 1125976880844062732) (lf 2040025) (lf 2040025)) (node (lf 140204578889967) (lf 9224317884044176670758) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 100615985504407) (lf 918829992434565166) (lf 100615985504407) (lf 100615985504407)) (node (lf 466993) (lf 76968230133772) (lf 466993) (lf 466993)) (node (lf 761937) (lf 1125977980355772430) (lf 761937) (lf 761937)) (node (lf 3473693) (lf 9076843034835289964626) (lf 3473693) (lf 3473693))) (node (node (lf 24741763391493) (lf 1117024657037197379) (lf 24741763391493) (lf 24741763391493)) (node (lf 1679437) (lf 141303216980004) (lf 1679437) (lf 1679437)) (node (lf 131957436039342) (lf 945838390623223830) (lf 131957436039342) (lf 131957436039342)) (lf 3539285)) (node (node (lf 131404458745999) (lf 7895990173451506008088) (lf 131404458745999) (lf 131404458745999)) (node (lf 1089988771796639890) (lf 8559964864919107715080) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310421719) (lf 1126027458379579418) (lf 140204310421719) (lf 140204310421719)) (lf 95668450910254)))) (node (node (node (node (lf 872488965) (lf 963849490866397200) (lf 872488965) (lf 872488965)) (node (lf 16174686383) (lf 9150296715071022415900) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 7748380183268449107976) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 108856349179940) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 927837191354318991) (lf 1116982328389730334) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1007679) (lf 7896026211044618059816) (lf 1007679) (lf 1007679)) (node (lf 6241869853) (lf 1044912086343630860) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 1062964968028782642) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007063) (lf 1144013272338382900) (lf 119309428007063) (lf 119309428007063)) (node (lf 581699) (lf 82465788272662) (lf 581699) (lf 581699)) (node (lf 9445732885817342951584) (lf 9002893891570336563214) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424553)) (node (node (lf 57727112241161) (lf 6346382602065745772560) (lf 57727112241161) (lf 57727112241161)) (node (lf 61029271330831) (lf 141303619682354) (lf 61029271330831) (lf 61029271330831)) (node (lf 9445818464107209818288) (lf 3355738138) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3342691))) (node (node (node (lf 1138699) (lf 783709902542848024) (lf 1138699) (lf 1138699)) (node (lf 134153036562613) (lf 9150566931048665137180) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976631495) (lf 9224263824355973709832) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654890217714) (lf 1071972167417741348) (lf 139654890217714) (lf 139654890217714))) (node (node (lf 114910844559497) (lf 1080956280485314600) (lf 114910844559497) (lf 114910844559497)) (node (lf 8389107741) (lf 9150666019036560490540) (lf 8389107741) (lf 8389107741)) (node (lf 9298154428528259072156) (lf 9002956940865608237068) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3293449) (lf 8781541999571487998020) (lf 3293449) (lf 3293449))) (node (node (lf 14832345229) (lf 1135019264605519939) (lf 14832345229) (lf 14832345229)) (node (lf 14564253893) (lf 17247272986) (lf 14564253893) (lf 14564253893)) (node (lf 62129722466349) (lf 82465788215318) (lf 62129722466349) (lf 62129722466349)) (lf 3359031)) (node (node (lf 385035) (lf 6346436645261274316816) (lf 385035) (lf 385035)) (node (lf 131405532684431) (lf 1108015261510713452) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028083) (lf 1107976775717404698) (lf 139104933028083) (lf 139104933028083)) (lf 3539313))) (node (node (node (lf 81000834017446539126980612) (lf 756694358065217564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855785096552431766) (lf 9297942726354516951070) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901719) (lf 9224011624975863758860) (lf 8120901719) (lf 8120901719)) (node (lf 139104664395965) (lf 1071947978161668134) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 98966516727954) (lf 981879287706239020) (lf 98966516727954) (lf 98966516727954)) (node (lf 8523341855) (lf 137449759055994) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 1062927584632979470) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 8560235114981610897478) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843072142) (lf 1080981569252753494) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 972891882010476680) (lf 141303619682330) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 69826572574767) (lf 1107967979624366102) (lf 69826572574767) (lf 69826572574767)) (lf 3293511)) (node (node (lf 1433647) (lf 6346391613663047041048) (lf 1433647) (lf 1433647)) (node (lf 1712273) (lf 639585916293333000) (lf 1712273) (lf 1712273)) (node (lf 66528440148023) (lf 1126007667169984538) (lf 66528440148023) (lf 66528440148023)) (lf 3441021))) (node (node (node (lf 43432789811215) (lf 774708756708950046) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 8855364983772758523934) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694811) (lf 891789696731217932) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578824383) (lf 9076870032243798425638) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 118208171532435) (lf 963865988708352046) (lf 118208171532435) (lf 118208171532435)) (node (lf 96718788214909369626001440) (lf 1157554856002420748) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056849) (lf 8560036925811680657422) (lf 1056849) (lf 1056849)) (node (lf 3408159) (lf 9076861049233799479378) (lf 3408159) (lf 3408159))) (node (node (lf 1315079681179164676) (lf 1144046255204073539) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14027432133) (lf 891803996489564198) (lf 14027432133) (lf 14027432133)) (node (lf 62129722695761) (lf 1125982378402398230) (lf 62129722695761) (lf 62129722695761)) (lf 3359067)) (node (node (lf 1071961176731410574) (lf 8855256894083166552088) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327403610195) (lf 74769206820872) (lf 64327403610195) (lf 64327403610195)) (node (lf 1117028513516011702) (lf 1108016358136594458) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 734172510832263184)))) (node (node (node (node (lf 4630618117) (lf 1080943082922860560) (lf 4630618117) (lf 4630618117)) (node (lf 11879653521) (lf 6641602571436743295004) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003847) (lf 9224119709167897591816) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302006923448) (lf 130849266090020) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 44531361898509) (lf 1144003926154002462) (lf 44531361898509) (lf 44531361898509)) (node (lf 8254808091) (lf 6715425585324827770924) (lf 8254808091) (lf 8254808091)) (node (lf 6241755165) (lf 1107962482066341900) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 1071984262045827122) (lf 3260675) (lf 3260675))) (node (node (lf 1946378251) (lf 954863187500105782) (lf 1946378251) (lf 1946378251)) (node (lf 1459208065340948484) (lf 882794047717539862) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1908841) (lf 8560181040999756775438) (lf 1908841) (lf 1908841)) (lf 3244331)) (node (node (lf 89464347826477860678582280) (lf 6198817656675055681552) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16040730831) (lf 141304022384690) (lf 16040730831) (lf 16040730831)) (node (lf 16846332147) (lf 129749620129818) (lf 16846332147) (lf 16846332147)) (lf 3178861))) (node (node (node (lf 1812062219) (lf 954852741401444376) (lf 1812062219) (lf 1812062219)) (node (lf 34638307680295) (lf 8043537107742221467678) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 9076743914961557405704) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 1126027458379579428) (lf 2072701) (lf 2072701))) (node (node (lf 7674638256168252833928) (lf 1144006675268616232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12684992669) (lf 9150666023434607001652) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 9224434963340837355532) (lf 8523604059) (lf 8523604059)) (node (lf 3162383) (lf 8560235113882099269700) (lf 3162383) (lf 3162383))) (node (node (lf 17044242358287) (lf 1080977171206242382) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027382921) (lf 107762944606234) (lf 14027382921) (lf 14027382921)) (node (lf 1639371844329504812) (lf 891795194289274902) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3440961)) (node (node (lf 4094009381) (lf 8043555114444149587984) (lf 4094009381) (lf 4094009381)) (node (lf 5436465229) (lf 1157560360137310318) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 115454224252954) (lf 139104933028053) (lf 139104933028053)) (lf 3277175))) (node (node (node (lf 112710479093899) (lf 819744752848519196) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653869361651826838) (lf 7896017198347805163550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 747674506507796492) (lf 8120901657) (lf 8120901657)) (node (lf 9445872510601273245884) (lf 8707745999584586399782) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 116560313417880) (lf 1116987276527599660) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819226783) (lf 747672307484598280) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 1125977980355690510) (lf 14966972575) (lf 14966972575)) (node (lf 3424537) (lf 9224317901636362715206) (lf 3424537) (lf 3424537))) (node (node (lf 270361) (lf 1144031964036055126) (lf 270361) (lf 270361)) (node (lf 13893214347) (lf 141304022384666) (lf 13893214347) (lf 13893214347)) (node (lf 1648379043718479918) (lf 7305658333195195957270) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3457359)) (node (node (lf 7449468967) (lf 8043492068447412797464) (lf 7449468967) (lf 7449468967)) (node (lf 1522263958689046594) (lf 7748272096877392019464) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1684412239320891446) (lf 1107994367903711258) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3359103))) (node (node (node (lf 9961593097067841052682) (lf 810737553727979550) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16711622839) (lf 8043744273325080887326) (lf 16711622839) (lf 16711622839)) (node (lf 14832853203) (lf 1125976880844144652) (lf 14832853203) (lf 14832853203)) (node (lf 9445881521099197104318) (lf 1044942872669356082) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 963870386017198226) (lf 1080959579020197934) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564833) (lf 88520215707662) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 882783596854001678) (lf 1827033) (lf 1827033)) (node (lf 3178789) (lf 9224444009022999085138) (lf 3178789) (lf 3178789))) (node (node (lf 1324087980348211239) (lf 1144050653250650179) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 15906480325) (lf 1071947981584711718) (lf 15906480325) (lf 15906480325)) (node (lf 111225898279995991998988336) (lf 7748524306153106620438) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3375457)) (node (node (lf 3288719401) (lf 9371909843336049639448) (lf 3288719401) (lf 3288719401)) (node (lf 12544308436063486623812) (lf 1062924286098096136) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 66528440393833) (lf 1126035154961088538) (lf 66528440393833) (lf 66528440393833)) (lf 756683906732064784))))) (node (node (node (node (node (lf 548869) (lf 810737552788455440) (lf 548869) (lf 548869)) (node (lf 7583703085) (lf 6715326497336932417564) (lf 7583703085) (lf 7583703085)) (node (lf 134704470319301) (lf 882780298319003656) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554793) (lf 1044926379994693668) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 113810124972175) (lf 954852741804097566) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622825) (lf 9298140884738121613342) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 8707610877302113878028) (lf 16846151899) (lf 16846151899)) (node (lf 1056881) (lf 945864778902454322) (lf 1056881) (lf 1056881))) (node (node (lf 10330573028833030774806) (lf 1144009973803499566) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1515697) (lf 891801246435426318) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 1071934784022134798) (lf 1810641) (lf 1810641)) (lf 3162407)) (node (node (lf 95668787273890) (lf 6198790635077291409424) (lf 95668787273890) (lf 95668787273890)) (node (lf 130306155323533) (lf 115454224252961) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074449) (lf 8781596017478249103382) (lf 132507192074449) (lf 132507192074449)) (lf 3514795))) (node (node (node (lf 1188972292932182020) (lf 1144003925214478352) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1482805) (lf 7896026204447548293148) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1071931485487251464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 1062957271447273508) (lf 8389615707) (lf 8389615707))) (node (node (lf 82209907429036952849072136) (lf 783718698635870248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 499741) (lf 8043591158634331406380) (lf 499741) (lf 499741)) (node (lf 14832853149) (lf 9224254819355742208012) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 1126029657402867762) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033204142090) (lf 1135007172595253302) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1630279) (lf 1062938032812687382) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 9002956941965119864846) (lf 136905372803241) (lf 136905372803241)) (lf 3359023)) (node (node (lf 1044931881915957384) (lf 7600770206279531741200) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040714439) (lf 1107994370789785670) (lf 16040714439) (lf 16040714439)) (node (lf 1126035163149394130) (lf 91262820859930) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3285391))) (node (node (node (lf 1171595) (lf 1116982327987077144) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407855638) (lf 8043555122140730982430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 639588114645499916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 1126034055449444388) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14295441555) (lf 819749701120606252) (lf 14295441555) (lf 14295441555)) (node (lf 516143) (lf 9150666036628746534988) (lf 516143) (lf 516143)) (node (lf 8523604047) (lf 9224047654872394416142) (lf 8523604047) (lf 8523604047)) (node (lf 3375377) (lf 9224317900536851087428) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550765582) (lf 1144027563506122819) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027366537) (lf 141301337702426) (lf 14027366537) (lf 14027366537)) (node (lf 139104127393965) (lf 1107967979624284182) (lf 139104127393965) (lf 139104127393965)) (lf 3178821)) (node (node (lf 90673421238059478307602444) (lf 6346382606463792283672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448525) (lf 630578717038575624) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863540) (lf 135247849472026) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3506553))) (node (node (node (lf 774704907479523466) (lf 981874339434151964) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825655833) (lf 9150404802561591132190) (lf 3825655833) (lf 3825655833)) (node (lf 1777877) (lf 1062926485121351692) (lf 1777877) (lf 1777877)) (node (lf 115457138711704186634616894) (lf 9076689888258703278118) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 47832447049751) (lf 1144008871808360492) (lf 47832447049751) (lf 47832447049751)) (node (lf 499769) (lf 1125988426656464904) (lf 499769) (lf 499769)) (node (lf 1056863) (lf 1044913185855143950) (lf 1056863) (lf 1056863)) (node (lf 3375389) (lf 8707908153360427843666) (lf 3375389) (lf 3375389))) (node (node (lf 1319057) (lf 1135026963804553306) (lf 1319057) (lf 1319057)) (node (lf 13826097290) (lf 17247387684) (lf 13826097290) (lf 13826097290)) (node (lf 140203773255855) (lf 9076545764274534137878) (lf 140203773255855) (lf 140203773255855)) (lf 3293523)) (node (node (lf 131403519221903) (lf 6715371531134182948888) (lf 131403519221903) (lf 131403519221903)) (node (lf 133605092909203) (lf 6124994647185017716744) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204444672215) (lf 1098993765584617498) (lf 140204444672215) (lf 140204444672215)) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 927831143100301328) (lf 1335435) (lf 1335435)) (node (lf 11879702701) (lf 7895918118056491204636) (lf 11879702701) (lf 11879702701)) (node (lf 14832804037) (lf 747672308289945608) (lf 14832804037) (lf 14832804037)) (node (lf 136905775325369) (lf 1107976775717404708) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 783713206245908618) (lf 981871586225709086) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8254890011) (lf 9298275992726942973982) (lf 8254890011) (lf 8254890011)) (node (lf 6241869909) (lf 882782497342373900) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 1107994367903711282) (lf 2105585) (lf 2105585))) (node (node (lf 12416393367) (lf 963869287243235380) (lf 12416393367) (lf 12416393367)) (node (lf 2105521) (lf 1071934785297694734) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 7748515294555805351950) (lf 2105561) (lf 2105561)) (lf 3309863)) (node (node (lf 26940786663461) (lf 8043465042451602014224) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898083468) (lf 141303082745906) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057660081) (lf 9224443976037650251798) (lf 132507057660081) (lf 132507057660081)) (lf 3228003))) (node (node (node (lf 11342585993) (lf 756694357796782104) (lf 11342585993) (lf 11342585993)) (node (lf 11363716799950966136882) (lf 8043735265026314502172) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804250415303) (lf 7748515291257270468616) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067229403) (lf 1071965570347876388) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 97316511015049) (lf 927833893154439208) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107765) (lf 7896026213243641315372) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 8560235083095773691916) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 1108019656671526962) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020239958042) (lf 1080976068271767619) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14430101703) (lf 1125988427595989014) (lf 14430101703) (lf 14430101703)) (node (lf 1941613) (lf 9003083042754686468110) (lf 1941613) (lf 1941613)) (lf 3326259)) (node (node (lf 385069) (lf 8855148803294062952464) (lf 385069) (lf 385069)) (node (lf 16040714383) (lf 1108013062487457896) (lf 16040714383) (lf 16040714383)) (node (lf 66528305913909) (lf 1044926379994693658) (lf 66528305913909) (lf 66528305913909)) (lf 3457393))) (node (node (node (lf 42333143965709) (lf 1143997876692082712) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802505322663) (lf 8043564129339985739806) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 7748272099076415275020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 945847186716246054) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14295474329) (lf 927836086473351212) (lf 14295474329) (lf 14295474329)) (node (lf 8523341879) (lf 88520082333708) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 882783596853805070) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 9224444001326417690692) (lf 3490065) (lf 3490065))) (node (node (lf 999887088878010510) (lf 1117009266760155220) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 15638077577) (lf 141303082745882) (lf 15638077577) (lf 15638077577)) (node (lf 138554371571884) (lf 945838390623109142) (lf 138554371571884) (lf 138554371571884)) (lf 3162439)) (node (node (lf 1062952877965025420) (lf 9297861658262689251352) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16174948557) (lf 8559919828922833928200) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 1062957271447273498) (lf 2023543) (lf 2023543)) (lf 3375485))) (node (node (node (lf 918828892453732493) (lf 1144003926019784732) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639541) (lf 8043699237328807100446) (lf 8120639541) (lf 8120639541)) (node (lf 1777817) (lf 747674506507878412) (lf 1777817) (lf 1777817)) (node (lf 140204578889951) (lf 8781695105466144456742) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 118208171548823) (lf 918829986596020270) (lf 118208171548823) (lf 118208171548823)) (node (lf 466977) (lf 88520081571852) (lf 466977) (lf 466977)) (node (lf 761889) (lf 747675606824828942) (lf 761889) (lf 761889)) (node (lf 3490077) (lf 9224416987425234813010) (lf 3490077) (lf 3490077))) (node (node (lf 29139809902597) (lf 1135039058432458864) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535388872717) (lf 135247849357345) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017433774) (lf 1071939182068645910) (lf 139654017433774) (lf 139654017433774)) (lf 3359063)) (node (node (lf 855780697969049742) (lf 6715425574329711493144) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1089990970819895442) (lf 9002686722688942260232) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204310421687) (lf 1099008059235991578) (lf 140204310421687) (lf 140204310421687)) (lf 100066497421366)))) (node (node (node (node (lf 2483101701) (lf 981874338628845584) (lf 2483101701) (lf 2483101701)) (node (lf 11879686313) (lf 9297870667660967264284) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587207) (lf 8560036922513145774088) (lf 48934106587207) (lf 48934106587207)) (node (lf 136904835801273) (lf 115454224252964) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 927837191354310794) (lf 1116979577060089886) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8254906395) (lf 8855364989270316662824) (lf 8254906395) (lf 8254906395)) (node (lf 8389369941) (lf 1062926485121548300) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 1071972167417741362) (lf 3219847) (lf 3219847))) (node (node (lf 7969822190145161576584) (lf 1144013269854871604) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 680003) (lf 88520752660502) (lf 680003) (lf 680003)) (node (lf 2900034) (lf 9076680867865308987406) (lf 2900034) (lf 2900034)) (lf 3522857)) (node (node (lf 57727112224777) (lf 7822122127965194256400) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322848423588720590862) (lf 135247849472033) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9445818464106941382832) (lf 107756703219738) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3178857))) (node (node (node (lf 1006739467) (lf 810737553325326360) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 135804653068499) (lf 8560235080896750436360) (lf 135804653068499) (lf 135804653068499)) (node (lf 139654890217690) (lf 1108000964973576228) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 7674566190327676371080) (lf 1080956277062393896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058221) (lf 7600878309163263246382) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 9076743917160580661260) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 9002902928456405270596) (lf 3178765) (lf 3178765))) (node (node (lf 14832607389) (lf 1144026466477916236) (lf 14832607389) (lf 14832607389)) (node (lf 15637995717) (lf 91270269943834) (lf 15637995717) (lf 15637995717)) (node (lf 68726792233005) (lf 747680004065935382) (lf 68726792233005) (lf 68726792233005)) (lf 3350935)) (node (node (lf 163830319906826) (lf 6420223621556246741008) (lf 163830319906826) (lf 163830319906826)) (node (lf 131406606491791) (lf 1157560360003092588) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104664576213) (lf 1125991174495322138) (lf 139104664576213) (lf 139104664576213)) (lf 3178869))) (node (node (node (lf 81000834017453136196747268) (lf 774708756574732316) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1107989974287311014) (lf 6715425577628246376478) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401625) (lf 675616911664529420) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345131228) (lf 1098969576328544294) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 116558702772370) (lf 981879282807103532) (lf 116558702772370) (lf 116558702772370)) (node (lf 12819292335) (lf 725162012505718792) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 1071934784021938190) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 8707809067571555745862) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 1117010366271782998) (lf 1318945) (lf 1318945)) (node (lf 1044953874766020744) (lf 135250735710234) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 62129856700463) (lf 1125982378402283542) (lf 62129856700463) (lf 62129856700463)) (lf 3342663)) (node (node (lf 3288719399) (lf 6420178589958019465240) (lf 3288719399) (lf 3288719399)) (node (lf 16174948497) (lf 6124958618387998687240) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 945864778902454298) (lf 69826975031351) (lf 69826975031351)) (lf 3473789))) (node (node (node (lf 43433863553039) (lf 774706001822973982) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 9150512888952648220702) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844770185298) (lf 945832893064970252) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 140204310388959) (lf 9076897053841562697766) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 118209782210711) (lf 963865983540813870) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 1071945231396356108) (lf 1564861) (lf 1564861)) (node (lf 663585) (lf 8781397854696597929998) (lf 663585) (lf 663585)) (node (lf 3440927) (lf 9224435001823744327762) (lf 3440927) (lf 3440927))) (node (node (lf 1315079681447600132) (lf 1135043456478969976) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 15906513101) (lf 1044926379994693665) (lf 15906513101) (lf 15906513101)) (node (lf 62129722695729) (lf 7748515298953851863062) (lf 62129722695729) (lf 62129722695729)) (lf 3391835)) (node (node (lf 8781505959783715618958) (lf 9150404799263056248856) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995625029) (lf 74770146344968) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050661371592886) (lf 1126030756914511898) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 702640711203520528)))) (node (node (node (node (lf 4630814725) (lf 1116982327450206224) (lf 4630814725) (lf 4630814725)) (node (lf 16174686377) (lf 8043555121041219354652) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 882780298319118344) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854496202495295672) (lf 134148203626532) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 26939175837705) (lf 1144001175226966046) (lf 26939175837705) (lf 26939175837705)) (node (lf 1007643) (lf 7527082324569524437036) (lf 1007643) (lf 1007643)) (node (lf 8389369885) (lf 1125976880844259340) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 1108013059601662002) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 963870386754863158) (lf 6107144219) (lf 6107144219)) (node (lf 1459212463387459588) (lf 891801246972297238) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642281) (lf 8781541969884674048014) (lf 66528037642281) (lf 66528037642281)) (lf 3260715)) (node (node (lf 89464347826477860678565896) (lf 6346391609265000529936) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027448463) (lf 945863684692525124) (lf 14027448463) (lf 14027448463)) (node (lf 16443662547) (lf 130849265975322) (lf 16443662547) (lf 16443662547)) (lf 3244397))) (node (node (node (lf 122891) (lf 963859940656201752) (lf 122891) (lf 122891)) (node (lf 30239992635415) (lf 6420241643651337650206) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 9224317867551502254088) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732084845) (lf 1071986461069115428) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237139) (lf 1144006672785104936) (lf 1237139) (lf 1237139)) (node (lf 16980091053) (lf 7896125297933001785398) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 9224470992137856385036) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 8707809066472044118084) (lf 3211535) (lf 3211535))) (node (node (lf 52228882915351) (lf 1080977167783411779) (lf 52228882915351) (lf 52228882915351)) (node (lf 15638143175) (lf 108862456250394) (lf 15638143175) (lf 15638143175)) (node (lf 1639378441399271468) (lf 945838390623027222) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3473729)) (node (node (lf 3020201997) (lf 9297933711458680799248) (lf 3020201997) (lf 3020201997)) (node (lf 7583965263) (lf 1126030756914511905) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 127550328553498) (lf 139104933028021) (lf 139104933028021)) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 918823944650850332) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974220062870) (lf 8043591150937750011934) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384981) (lf 76969169600524) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 8781532975879558823974) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1116987273641484332) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 747686057956655112) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 747675606019506190) (lf 17114587295) (lf 17114587295)) (node (lf 3473689) (lf 8781713137456840015942) (lf 3473689) (lf 3473689))) (node (node (lf 270353) (lf 1144031961552699459) (lf 270353) (lf 270353)) (node (lf 14698520715) (lf 91262015537185) (lf 14698520715) (lf 14698520715)) (node (lf 1648386740299874350) (lf 7748380190965030502422) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3539279)) (node (node (lf 7449468943) (lf 8855148807692109463576) (lf 7449468943) (lf 7449468943)) (node (lf 1522266157712302146) (lf 8559928836122088685576) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1684415537855774774) (lf 1126008766681628698) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3383707))) (node (node (node (lf 9961593105863934074890) (lf 810734798842003486) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416622761) (lf 8855401012569777553438) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139091) (lf 747674507313201164) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881518900173848766) (lf 1062957271447273522) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 963870386419859607) (lf 1080959575597277230) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548473) (lf 78067741761550) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 891790796242960398) (lf 1827025) (lf 1827025)) (node (lf 3195173) (lf 9003083092232709718120) (lf 3195173) (lf 3195173))) (node (node (lf 161631296618535) (lf 1144052854756982908) (lf 161631296618535) (lf 161631296618535)) (node (lf 13758931085) (lf 107762944606258) (lf 13758931085) (lf 13758931085)) (node (lf 111225898279995991730552880) (lf 8560181045397803286550) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3408225)) (node (node (lf 3288719377) (lf 6198817663272125448220) (lf 3288719377) (lf 3288719377)) (node (lf 12544308438262711230532) (lf 1098953083653931016) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955258445950943288) (lf 91262820859940) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 774708755769425936))))) (node (node (node (node (node (lf 548875) (lf 810727102260609040) (lf 548875) (lf 548875)) (node (lf 3288670225) (lf 7526983236581629083676) (lf 3288670225) (lf 3288670225)) (node (lf 14295916741) (lf 945830694041714696) (lf 14295916741) (lf 14295916741)) (node (lf 136905775554777) (lf 1062940778772611108) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 113811198713999) (lf 954849988058832926) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622809) (lf 9371927861033094037534) (lf 16711622809) (lf 16711622809)) (node (lf 16846119123) (lf 8781397853597086302220) (lf 16846119123) (lf 16846119123)) (node (lf 2105599) (lf 1062958370958917682) (lf 2105599) (lf 2105599))) (node (node (lf 84628054252200188107210760) (lf 1144009971319988270) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515681) (lf 945844441963970574) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 1098956382189010958) (lf 2105565) (lf 2105565)) (lf 3211559)) (node (node (lf 100066833784994) (lf 6346364587667236257808) (lf 100066833784994) (lf 100066833784994)) (node (lf 130306960629957) (lf 115459526115378) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192074417) (lf 9076743922658138800150) (lf 132507192074417) (lf 132507192074417)) (lf 3539297))) (node (node (node (lf 1188972293469052932) (lf 1143993478645571600) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 31339638579237) (lf 8043600157037493141532) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215052822) (lf 1098953083654127624) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523833435) (lf 1126007667169984548) (lf 8523833435) (lf 8523833435))) (node (node (lf 82209907429036952849055752) (lf 810740302842593320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1024061) (lf 8855247897879028072492) (lf 1024061) (lf 1024061)) (node (lf 14832804045) (lf 7748524300655548481548) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1099009158747635762) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1135007169977540662) (lf 1286173) (lf 1286173)) (node (lf 179225630400578) (lf 1071945232067444758) (lf 179225630400578) (lf 179225630400578)) (node (lf 16175145129) (lf 9076743918260092289038) (lf 16175145129) (lf 16175145129)) (lf 3162419)) (node (node (lf 1044936279962468488) (lf 7822131135164449013776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13893165199) (lf 1071972170840522834) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 882796790993436698) (lf 2007157) (lf 2007157)) (lf 3342703))) (node (node (node (lf 1155085) (lf 1116976278525206552) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 6715398556030482104350) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 639588115316588556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 1126035154961088548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12147990675) (lf 918828892922937388) (lf 12147990675) (lf 12147990675)) (node (lf 516127) (lf 9298276018015710412876) (lf 516127) (lf 516127)) (node (lf 6375989279) (lf 78067741704206) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 9224416979728653418564) (lf 3408145) (lf 3408145))) (node (node (lf 122606218043535) (lf 963886879429279828) (lf 122606218043535) (lf 122606218043535)) (node (lf 15638143173) (lf 127554154201114) (lf 15638143173) (lf 15638143173)) (node (lf 138554573168844) (lf 1125982378402201622) (lf 138554573168844) (lf 138554573168844)) (lf 3227973)) (node (node (lf 103365905588364) (lf 6420169582758764707864) (lf 103365905588364) (lf 103365905588364)) (node (lf 1712335) (lf 630578717978099720) (lf 1712335) (lf 1712335)) (node (lf 1117027414004367540) (lf 137447141163034) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3539321))) (node (node (node (lf 918820095555379338) (lf 981870486714081308) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639543) (lf 9297978755151535980574) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 1098955282677186572) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186097745982) (lf 8781596026274342125606) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1252030385236410391) (lf 810743601377476654) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 499761) (lf 725162012774154252) (lf 499761) (lf 499761)) (node (lf 778273) (lf 1062927584633061390) (lf 778273) (lf 778273)) (node (lf 3391773) (lf 8781695129655400267858) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 1144034163059310682) (lf 1368227) (lf 1368227)) (node (lf 14631403658) (lf 127554154201124) (lf 14631403658) (lf 14631403658)) (node (lf 139654084813006) (lf 882787994900512790) (lf 139654084813006) (lf 139654084813006)) (lf 3342675)) (node (node (lf 131404458746023) (lf 7895963151853741735960) (lf 131404458746023) (lf 131404458746023)) (node (lf 1089990970954121427) (lf 675614714251886600) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204444672183) (lf 1108000964973576218) (lf 140204444672183) (lf 140204444672183)) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 954842291477438480) (lf 1335443) (lf 1335443)) (node (lf 11879702697) (lf 8043492070646436053020) (lf 11879702697) (lf 11879702697)) (node (lf 16443416773) (lf 7231871349203642138632) (lf 16443416773) (lf 16443416773)) (node (lf 136905641238745) (lf 1125991174495322148) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 927828394321764490) (lf 1080953531370700830) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 516147) (lf 9372080983420424912926) (lf 516147) (lf 516147)) (node (lf 6241869901) (lf 891789696731332620) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 1126008766681628722) (lf 3162371) (lf 3162371))) (node (node (lf 14563877015) (lf 1080962877555081268) (lf 14563877015) (lf 14563877015)) (node (lf 9445588753034933305504) (lf 1107974028549603342) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 8560172033800502018062) (lf 1777825) (lf 1777825)) (lf 3326247)) (node (node (lf 22542605918217) (lf 9297843639466133225488) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 130852689133618) (lf 1695823) (lf 1695823)) (node (lf 132506789224625) (lf 9076897045045469675542) (lf 132506789224625) (lf 132506789224625)) (lf 3260771))) (node (node (node (lf 11342651529) (lf 774708756306296856) (lf 11342651529) (lf 11342651529)) (node (lf 11363716799950966136868) (lf 8043744272225569259548) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119311441649815) (lf 9002893888271801679880) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578857179) (lf 1126008766681628708) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 114908697059465) (lf 963862690173468712) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094009373) (lf 8855256905078282829868) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 8707809035685718540300) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 7748524331441874059332) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 1117004865827602499) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14362984647) (lf 2416189466) (lf 14362984647) (lf 14362984647)) (node (lf 68727060930637) (lf 9076870019049658892302) (lf 68727060930637) (lf 68727060930637)) (lf 3391797)) (node (node (lf 3154485259) (lf 9150296708473952649232) (lf 3154485259) (lf 3154485259)) (node (lf 131406606491847) (lf 1157560359734657128) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727329169461) (lf 1062940778772611098) (lf 68727329169461) (lf 68727329169461)) (lf 3482023))) (node (node (node (lf 42334217707533) (lf 734173611149213724) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802505322647) (lf 8855220868584682405918) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 8707502790911056789516) (lf 1777753) (lf 1777753)) (node (lf 139105067180253) (lf 1044926379994791974) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14295670937) (lf 954857689941966892) (lf 14295670937) (lf 14295670937)) (node (lf 4228243487) (lf 88520216551438) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 891790796242763790) (lf 17114587355) (lf 17114587355)) (node (lf 3211543) (lf 9224471022924181962820) (lf 3211543) (lf 3211543))) (node (node (lf 999903581619609750) (lf 1135023665269669972) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 15638143113) (lf 130852689133594) (lf 15638143113) (lf 15638143113)) (node (lf 1957999) (lf 1044917583901655062) (lf 1957999) (lf 1957999)) (lf 3211591)) (node (node (lf 129754989961356) (lf 9371648634557661675544) (lf 129754989961356) (lf 129754989961356)) (node (lf 14027432081) (lf 9224002615577585745928) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 1071964470836232218) (lf 69827109511255) (lf 69827109511255)) (lf 3391869))) (node (node (node (lf 1171471) (lf 1144000075715338268) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 7896134291938117009438) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 76969169682444) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889919) (lf 9076861025044543668262) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 118209782161559) (lf 927837191689322542) (lf 118209782161559) (lf 118209782161559)) (node (lf 401441) (lf 141296639705100) (lf 401441) (lf 401441)) (node (lf 1056857) (lf 7231871352502177021966) (lf 1056857) (lf 1056857)) (node (lf 3522845) (lf 8781713144053909782610) (lf 3522845) (lf 3522845))) (node (node (lf 1315079681447624741) (lf 1135039055815114819) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 59928551661581) (lf 141303753916452) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 1098960780235522070) (lf 1974385) (lf 1974385)) (lf 3408215)) (node (node (lf 1071961176731410598) (lf 7896017195049270280216) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1089990970954113170) (lf 9076473698983914684424) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204310192311) (lf 1126029657402867738) (lf 140204310192311) (lf 140204310192311)) (lf 139648916504643)))) (node (node (node (node (lf 4630585349) (lf 981863889644314640) (lf 4630585349) (lf 4630585349)) (node (lf 11879686289) (lf 9371657643955939688476) (lf 11879686289) (lf 11879686289)) (node (lf 65426915254355) (lf 9002758780282980319240) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854497302812360920) (lf 127550328553508) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1187857) (lf 1134996726899245086) (lf 1187857) (lf 1187857)) (node (lf 417819) (lf 9372026945722454507560) (lf 417819) (lf 417819)) (node (lf 6241820701) (lf 1071933684510507020) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 1108000964973576242) (lf 3227907) (lf 3227907))) (node (node (lf 2080612379) (lf 918834390481076278) (lf 2080612379) (lf 2080612379)) (node (lf 1613893) (lf 747686058896179222) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 9224254820455253835790) (lf 1990819) (lf 1990819)) (lf 3162411)) (node (node (lf 89462576903014139050622984) (lf 7895909104260166680592) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12322920488879407095822) (lf 141303753916466) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 9445818463007429755056) (lf 108856349065242) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3211625))) (node (node (node (lf 1812045835) (lf 819744752580083736) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796967) (lf 9371927859933582409756) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976631447) (lf 8707809033486695284744) (lf 122609976631447) (lf 122609976631447)) (node (lf 138555311407322) (lf 1126015363751493668) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 7674638256168252850316) (lf 1116985077504344104) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058205) (lf 7896026214343152943150) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 9224317869750525509644) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 9076689904751377694788) (lf 3244301) (lf 3244301))) (node (node (lf 990895282853224588) (lf 963883580894396494) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13356277897) (lf 10804936730) (lf 13356277897) (lf 13356277897)) (node (lf 1639378441600868428) (lf 82466727739414) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3375425)) (node (node (lf 1417261) (lf 6420241635954756255760) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 1126029660020228204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664576181) (lf 107756703334426) (lf 139104664576181) (lf 139104664576181)) (lf 3211639))) (node (node (node (lf 95117487743115) (lf 783715955829489692) (lf 95117487743115) (lf 95117487743115)) (node (lf 1107989974287310998) (lf 7527082316872943042590) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901717) (lf 675616913275142156) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345000124) (lf 1107976775717503014) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 116560313385106) (lf 1080958479508570156) (lf 116560313385106) (lf 116560313385106)) (node (lf 12819292319) (lf 88519813054472) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1098956382188814350) (lf 14967038111) (lf 14967038111)) (node (lf 3375385) (lf 8781596043866528170054) (lf 3375385) (lf 3375385))) (node (node (lf 270367) (lf 1135024764781297750) (lf 270367) (lf 270367)) (node (lf 1044953874766004360) (lf 141303753916442) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 69826438094895) (lf 747680004871340054) (lf 69826438094895) (lf 69826438094895)) (lf 3457357)) (node (node (lf 3288719375) (lf 6641539518842936737816) (lf 3288719375) (lf 3288719375)) (node (lf 1728595) (lf 639585917232857096) (lf 1728595) (lf 1728595)) (node (lf 1684415537923154006) (lf 1071965570347876378) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3506557))) (node (node (node (lf 43433863667727) (lf 783715955963707422) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 9298086841542593069086) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357961242) (lf 1044912086343516172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099734106334) (lf 891820483057057842) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 819742003801809042) (lf 981880387217866798) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564857) (lf 1107974028415385612) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 9002758783581515202574) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490079) (lf 9003083080138081812562) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 1135043453861691459) (lf 1368103) (lf 1368103)) (node (lf 14027432077) (lf 1044926383820439590) (lf 14027432077) (lf 14027432077)) (node (lf 111225898279995991999184976) (lf 9076680872263355498518) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3539291)) (node (node (lf 1071961176664227982) (lf 9371765728147973521432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 882780298318921736) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050111280234678) (lf 1108019656671526938) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 734173610343907344)))) (node (node (node (node (lf 1122313) (lf 1116971880478695440) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 9297933718055750565916) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003799) (lf 891787497708077064) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 135247849472036) (lf 2056315) (lf 2056315))) (node (node (lf 44531361882121) (lf 774711505823563816) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548349) (lf 7600869300864496861228) (lf 1548349) (lf 1548349)) (node (lf 14832853205) (lf 7748515293456293724172) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 1126027458379579442) (lf 3293443) (lf 3293443))) (node (node (lf 2080595979) (lf 981884785264377910) (lf 2080595979) (lf 2080595979)) (node (lf 11953868503918561476612) (lf 945844442500841494) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 197919610052648) (lf 9224263827654508593166) (lf 197919610052648) (lf 197919610052648)) (lf 3309867)) (node (node (lf 128105521160329) (lf 6420178585559972954128) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858267791) (lf 1126007669787672644) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846348531) (lf 134148203511834) (lf 16846348531) (lf 16846348531)) (lf 3162479))) (node (node (node (lf 221195) (lf 981874339165716504) (lf 221195) (lf 221195)) (node (lf 65424633258023) (lf 6641602572536254922782) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 8781695088973470040072) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329366109) (lf 1126029657402867748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1728659) (lf 783720904101576748) (lf 1728659) (lf 1728659)) (node (lf 16980091037) (lf 8855401025763917086774) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 675618011176157198) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 8781596042767016542276) (lf 3244303) (lf 3244303))) (node (node (lf 52228882915343) (lf 1117005965339246659) (lf 52228882915343) (lf 52228882915343)) (node (lf 14564253833) (lf 141300532297754) (lf 14564253833) (lf 14564253833)) (node (lf 139104396091597) (lf 1062931982679490582) (lf 139104396091597) (lf 139104396091597)) (lf 3506497)) (node (node (lf 7315234853) (lf 6715398548333900709904) (lf 7315234853) (lf 7315234853)) (node (lf 5436465169) (lf 1126035157578367094) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 129749620244506) (lf 136905641074869) (lf 136905641074869)) (lf 3408249))) (node (node (node (lf 112710479126669) (lf 927831143905607708) (lf 112710479126669) (lf 112710479126669)) (node (lf 1515577) (lf 7600878300367170224158) (lf 1515577) (lf 1515577)) (node (lf 1777879) (lf 882782497342177292) (lf 1777879) (lf 1777879)) (node (lf 69827243729007) (lf 9076680881059448520742) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 30238650343447) (lf 1135001675037114412) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325151) (lf 88519813251080) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 78068681310222) (lf 778333) (lf 778333)) (node (lf 3490073) (lf 9224434995226674561094) (lf 3490073) (lf 3490073))) (node (node (lf 1319071) (lf 1080983768276009050) (lf 1319071) (lf 1319071)) (node (lf 14698537099) (lf 91270269943844) (lf 14698537099) (lf 14698537099)) (node (lf 140203907735759) (lf 8560036930209727168534) (lf 140203907735759) (lf 140203907735759)) (lf 3162451)) (node (node (lf 61026049777679) (lf 9150296712871999160344) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522266157846519874) (lf 9224011622776840503304) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204444672243) (lf 1044950569250865178) (lf 140204444672243) (lf 140204444672243)) (lf 3408255))) (node (node (node (lf 9961593105864873598986) (lf 819744752982736926) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416622745) (lf 9371909846634584522782) (lf 12416622745) (lf 12416622745)) (node (lf 16846135515) (lf 7231871351402665394188) (lf 16846135515) (lf 16846135515)) (node (lf 1056895) (lf 1071964470836232242) (lf 1056895) (lf 1056895))) (node (node (lf 963870386419851410) (lf 1116988376039227438) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548465) (lf 78073982910478) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 945833992576712718) (lf 2105567) (lf 2105567)) (node (lf 3227941) (lf 9224471044914414518380) (lf 3227941) (lf 3227941))) (node (node (lf 161631833489447) (lf 1144052852273938499) (lf 161631833489447) (lf 161631833489447)) (node (lf 15906611405) (lf 141300398063666) (lf 15906611405) (lf 15906611405)) (node (lf 111225898279994892218925104) (lf 8781541974282720559126) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3440993)) (node (node (lf 7583703087) (lf 6346391615862070296604) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530437) (lf 1125974681820807176) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950812216) (lf 882796790993436708) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 774698305241579536))))) (node (node (node (node (node (lf 141841429250052) (lf 819744752043212816) (lf 141841429250052) (lf 141841429250052)) (node (lf 7583703081) (lf 7600770212876601507868) (lf 7583703081) (lf 7583703081)) (node (lf 16443416787) (lf 1071931485487136776) (lf 16443416787) (lf 16443416787)) (node (lf 136905775456473) (lf 1071947978161569828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 96217938911371) (lf 963859941058854942) (lf 96217938911371) (lf 96217938911371)) (node (lf 499763) (lf 9150666011339979096094) (lf 499763) (lf 499763)) (node (lf 1126021967399051474) (lf 9076545758776975998988) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105597) (lf 1071965570347876402) (lf 2105597) (lf 2105597))) (node (node (lf 10330573028833030774792) (lf 819754099167117364) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105529) (lf 1071934784021995534) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 1107963581577969678) (lf 1810593) (lf 1810593)) (lf 3227943)) (node (node (lf 100067236438178) (lf 6420151563962208682000) (lf 100067236438178) (lf 100067236438178)) (node (lf 121509793800333) (lf 141301337702450) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507191877809) (lf 9076843001849941131286) (lf 132507191877809) (lf 132507191877809)) (lf 3162467))) (node (node (node (lf 92919001391241) (lf 734172511369134104) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538661834789) (lf 8043699236229295472668) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 1107960283043086344) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140467) (lf 945864778902454308) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 79724190736521) (lf 819747502097350696) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074925) (lf 9150395803058917769260) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 8707754992490189996044) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 1108016358136594482) (lf 3482023) (lf 3482023))) (node (node (lf 51129237069837) (lf 1144014371850010678) (lf 51129237069837) (lf 51129237069837)) (node (lf 179226167271490) (lf 1098966829831716886) (lf 179226167271490) (lf 179226167271490)) (node (lf 16712016041) (lf 9224317870850037137422) (lf 16712016041) (lf 16712016041)) (lf 3277107)) (node (node (lf 8560118009301034123400) (lf 7895918111459421437968) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16040845519) (lf 1108000967859552338) (lf 16040845519) (lf 16040845519)) (node (lf 68727597867093) (lf 891803990382395418) (lf 68727597867093) (lf 68727597867093)) (lf 3375473))) (node (node (node (lf 15944059559941) (lf 1134996726496591896) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802102669479) (lf 7600842271570151194654) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 639588116256112652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067245805) (lf 882796790993535014) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14295474323) (lf 918828887084392492) (lf 14295474323) (lf 14295474323)) (node (lf 1040447) (lf 9150666041026793046100) (lf 1040447) (lf 1040447)) (node (lf 8523603999) (lf 747675606019424270) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 9076861041537218084932) (lf 3440913) (lf 3440913))) (node (node (lf 122608365592719) (lf 981901277938794580) (lf 122608365592719) (lf 122608365592719)) (node (lf 14564237449) (lf 141302814277658) (lf 14564237449) (lf 14564237449)) (node (lf 138554573168812) (lf 747680004066017302) (lf 138554573168812) (lf 138554573168812)) (lf 3293509)) (node (node (lf 129754989985965) (lf 7600761203478323494936) (lf 129754989985965) (lf 129754989985965)) (node (lf 16174948559) (lf 7231754255613330292744) (lf 16174948559) (lf 16174948559)) (node (lf 1135041812513849524) (lf 891820483057057818) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3187075))) (node (node (node (lf 918828891648401546) (lf 1116982328255512604) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825639465) (lf 9371765731446508404766) (lf 3825639465) (lf 3825639465)) (node (lf 14564368537) (lf 1107962482066145292) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711701987074490430) (lf 9076743931454231822374) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1252047979033116695) (lf 819750800632234030) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 499745) (lf 88520081489932) (lf 499745) (lf 499745)) (node (lf 761945) (lf 1071934784022020110) (lf 761945) (lf 761945)) (node (lf 3440925) (lf 9003056058540317540434) (lf 3440925) (lf 3440925))) (node (node (lf 29140078370853) (lf 1144034160575987779) (lf 29140078370853) (lf 29140078370853)) (node (lf 14631420042) (lf 141303082745892) (lf 14631420042) (lf 14631420042)) (node (lf 139654084812974) (lf 891795194289471510) (lf 139654084812974) (lf 139654084812974)) (lf 3391829)) (node (node (lf 131403384938639) (lf 6641602569237720039448) (lf 131403384938639) (lf 131403384938639)) (node (lf 981902380739747986) (lf 7748308125674411048968) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775308983) (lf 1126015363751493658) (lf 136905775308983) (lf 136905775308983)) (lf 94568939282476)))) (node (node (node (node (lf 10872832138) (lf 963859940119330832) (lf 10872832138) (lf 10872832138)) (node (lf 11879702673) (lf 8855148809891132719132) (lf 11879702673) (lf 11879702673)) (node (lf 9003002018649834406084) (lf 7305658325498614562824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641238713) (lf 107756703334436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 927837190414786698) (lf 1080950779504255006) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 516123) (lf 6641602578033813061672) (lf 516123) (lf 516123)) (node (lf 8389369947) (lf 945832893065084940) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 1044950569250865202) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507017) (lf 1116991674574110772) (lf 119307280507017) (lf 119307280507017)) (node (lf 565315) (lf 88520752578582) (lf 565315) (lf 565315)) (node (lf 1712289) (lf 8781532962685419290638) (lf 1712289) (lf 1712289)) (lf 3408169)) (node (node (lf 57727112241189) (lf 5829873768000938803216) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197523471) (lf 141303216980018) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445818464107210014928) (lf 91262015537178) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3309923))) (node (node (node (lf 92369178460297) (lf 783715955561054232) (lf 92369178460297) (lf 92369178460297)) (node (lf 16443220149) (lf 8855419025868775440412) (lf 16443220149) (lf 16443220149)) (node (lf 135804250415255) (lf 7748524298456525225992) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144052860663513306) (lf 1062964968028782628) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 114910844559503) (lf 981877088682983464) (lf 114910844559503) (lf 114910844559503)) (node (lf 8389107757) (lf 9150503889449974857772) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 8781596011980690964492) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 8707755023276515573828) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020239958028) (lf 1135019267223158860) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14027382981) (lf 10804822042) (lf 14027382981) (lf 14027382981)) (node (lf 68727060930605) (lf 9224443971639603740686) (lf 68727060930605) (lf 68727060930605)) (lf 3424565)) (node (node (lf 368651) (lf 9297870661063897497616) (lf 368651) (lf 368651)) (node (lf 122609439662223) (lf 1126027460996972648) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407239156768852) (lf 1098969576328445978) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506545))) (node (node (node (lf 42334217805837) (lf 711654507528044572) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968320663) (lf 9150368773764572102686) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 9002650696090946486284) (lf 5973401685) (lf 5973401685)) (node (lf 139104664527069) (lf 1062940778772709414) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14295670941) (lf 963864889196724268) (lf 14295670941) (lf 14295670941)) (node (lf 8523341871) (lf 10805583898) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 945833992576516110) (lf 14967070879) (lf 14967070879)) (node (lf 3227927) (lf 9224480030123436720196) (lf 3227927) (lf 3227927))) (node (node (lf 999903581619609742) (lf 981902377450422358) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1044953874766020804) (lf 134151224066074) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 69826572574799) (lf 1071939182068531222) (lf 69826572574799) (lf 69826572574799)) (lf 3227975)) (node (node (lf 1062952877965025420) (lf 6198817661073102192664) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1974481) (lf 5534662808028219293704) (lf 1974481) (lf 1974481)) (node (lf 69827109511223) (lf 1107993268392067098) (lf 69827109511223) (lf 69827109511223)) (lf 3416479))) (node (node (node (lf 25840603766799) (lf 756694358199435294) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639529) (lf 8043708244528061857822) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 882782497342259212) (lf 1794139) (lf 1794139)) (node (lf 140204578824415) (lf 9003083055948826001446) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 100615985488019) (lf 927837185984978990) (lf 100615985488019) (lf 100615985488019)) (node (lf 1056817) (lf 88520081686540) (lf 1056817) (lf 1056817)) (node (lf 729121) (lf 7748380186566983991310) (lf 729121) (lf 729121)) (node (lf 3359007) (lf 9003074072938827055186) (lf 3359007) (lf 3359007))) (node (node (lf 1315075283132653572) (lf 1144046257687216240) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12249124504285802504204) (lf 91270270042150) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129856946281) (lf 1107967979624480790) (lf 62129856946281) (lf 62129856946281)) (lf 3424599)) (node (node (lf 1071953480082833550) (lf 7896026202248525037592) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 9224047651573859532808) (lf 1744981) (lf 1744981)) (node (lf 1144050661371822294) (lf 1099009158747635738) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 734170311808974864)))) (node (node (node (node (lf 2483134469) (lf 1080953530431176720) (lf 2483134469) (lf 2483134469)) (node (lf 16174686381) (lf 8043537106642709839900) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470535) (lf 9076545756577952743432) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812229816) (lf 129749620244516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9346855575561) (lf 1134993975838007326) (lf 9346855575561) (lf 9346855575561)) (node (lf 1007667) (lf 6641611587432091074604) (lf 1007667) (lf 1007667)) (node (lf 8389369933) (lf 1098955282677383180) (lf 8389369933) (lf 8389369933)) (node (lf 3252619) (lf 1126015363751493682) (lf 3252619) (lf 3252619))) (node (node (lf 50029859676187) (lf 927841589735833654) (lf 50029859676187) (lf 50029859676187)) (node (lf 11953868503918561476612) (lf 88520752775190) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1982626) (lf 7748524301755060109326) (lf 1982626) (lf 1982626)) (lf 3195179)) (node (node (lf 89464347826477860678582308) (lf 8043483056850111528976) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14027448519) (lf 137449758998578) (lf 14027448519) (lf 14027448519)) (node (lf 16577896691) (lf 115454224138266) (lf 16577896691) (lf 16577896691)) (lf 3309929))) (node (node (node (lf 106507) (lf 927831143637172248) (lf 106507) (lf 106507)) (node (lf 65424767508519) (lf 7895963155152276619294) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 8781596009781667708936) (lf 135804116164807) (lf 135804116164807)) (node (lf 139654823035098) (lf 1108013059601661988) (lf 139654823035098) (lf 139654823035098))) (node (node (lf 7674638256168252850312) (lf 1134999476013858856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091061) (lf 7896026217641687826484) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 8707908114877520871436) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 9224263857341322543172) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 981897974504865859) (lf 1302559) (lf 1302559)) (node (lf 15638077639) (lf 17247387674) (lf 15638077639) (lf 15638077639)) (node (lf 1639378441600868396) (lf 882787994900316182) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3408193)) (node (node (lf 3288703013) (lf 6641602564839673528336) (lf 3288703013) (lf 3288703013)) (node (lf 1712209) (lf 1108016361022341230) (lf 1712209) (lf 1712209)) (node (lf 134706483601589) (lf 108856349179930) (lf 134706483601589) (lf 134706483601589)) (lf 3252619))) (node (node (node (lf 95118293049483) (lf 783712101566103580) (lf 95118293049483) (lf 95118293049483)) (node (lf 1107986675685179542) (lf 7822230222052832739358) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973385241) (lf 76968230076428) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513899808129212) (lf 1125991174495420454) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 116560313417874) (lf 1080958476085649452) (lf 116560313417874) (lf 116560313417874)) (node (lf 17114325175) (lf 74769206878216) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 1107963581577773070) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 9002956972751445442630) (lf 3408153) (lf 3408153))) (node (node (lf 270365) (lf 1135024762163740739) (lf 270365) (lf 270365)) (node (lf 14698537165) (lf 137449758998554) (lf 14698537165) (lf 14698537165)) (node (lf 1648386740367253582) (lf 7231871356900223533078) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3359055)) (node (node (lf 3154436111) (lf 7600770210677578252312) (lf 3154436111) (lf 3154436111)) (node (lf 50033618231379) (lf 7305550239107557474312) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537923153974) (lf 1098987168514752538) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3539325))) (node (node (node (lf 9961448981879765196810) (lf 783713201077731358) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12416639129) (lf 8043735266125826129950) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844770185242) (lf 1107962482066227212) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 9445881521099733975230) (lf 945863679390810162) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963857191877664914) (lf 981880382318731310) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564849) (lf 725162012908371982) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 9224119712466432475150) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 9076870056433054236754) (lf 3522847) (lf 3522847))) (node (node (lf 30239724216359) (lf 1144050655733727352) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832738501) (lf 1071947978161569825) (lf 14832738501) (lf 14832738501)) (node (lf 111225898279995991999184944) (lf 9224254824853300346902) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3318163)) (node (node (lf 1450033) (lf 8855401009271242670104) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711230546) (lf 945830694041632776) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039929) (lf 1126034055449444378) (lf 2039929) (lf 2039929)) (lf 756694357259911184)))) (node (node (node (node (lf 13745036271621) (lf 1134996725959720976) (lf 13745036271621) (lf 13745036271621)) (node (lf 3691421747) (lf 8043564128240474112028) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 945830694041829384) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979483) (lf 137447141163044) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 82208726765350394861289480) (lf 774711499381112872) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 499765) (lf 7822230229749414133804) (lf 499765) (lf 499765)) (node (lf 14832853197) (lf 8560172032700990390284) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 1071986461069115442) (lf 3318163) (lf 3318163))) (node (node (lf 6107160603) (lf 1080963977066709046) (lf 6107160603) (lf 6107160603)) (node (lf 14295867589) (lf 1044923634303172630) (lf 14295867589) (lf 14295867589)) (node (lf 197920146923560) (lf 8560235084195285319694) (lf 197920146923560) (lf 197920146923560)) (lf 3326251)) (node (node (lf 828759099802173576) (lf 6641539514444890226704) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 131405666967695) (lf 945864784204152902) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880275) (lf 135247849357338) (lf 16577880275) (lf 16577880275)) (lf 3211631))) (node (node (node (lf 9597722763) (lf 1080953530968047640) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258007) (lf 7527046288075924013086) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 9076842994153359736840) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419772) (lf 1108016358136594468) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161207443) (lf 783720897659125804) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 9150548930943806783542) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 675618011847245838) (lf 8523604055) (lf 8523604055)) (node (lf 3293455) (lf 9002956971651933814852) (lf 3293455) (lf 3293455))) (node (node (lf 86441664369572614550798358) (lf 1135020364117164099) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15637995657) (lf 115454224113690) (lf 15637995657) (lf 15637995657)) (node (lf 139104396091565) (lf 1071939182068449302) (lf 139104396091565) (lf 139104396091565)) (lf 3522881)) (node (node (lf 7315234829) (lf 7896026197850478526480) (lf 7315234829) (lf 7315234829)) (node (lf 5436448785) (lf 5239505895649074839560) (lf 5436448785) (lf 5436448785)) (node (lf 139104664330421) (lf 130849266090010) (lf 139104664330421) (lf 139104664330421)) (lf 3424633))) (node (node (node (lf 112711552868493) (lf 954852741669879836) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655861) (lf 8043600158137004769310) (lf 3825655861) (lf 3825655861)) (node (lf 16711885015) (lf 891789696731136012) (lf 16711885015) (lf 16711885015)) (node (lf 69826975227999) (lf 9224254833649393369126) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 47830836387863) (lf 1135001672419401772) (lf 47830836387863) (lf 47830836387863)) (node (lf 516153) (lf 141296371384328) (lf 516153) (lf 516153)) (node (lf 778329) (lf 882783596853886990) (lf 778329) (lf 778329)) (node (lf 3522841) (lf 9003083073541012045894) (lf 3522841) (lf 3522841))) (node (node (lf 1319069) (lf 1080983764853276739) (lf 1319069) (lf 1319069)) (node (lf 14631420108) (lf 3355738145) (lf 14631420108) (lf 14631420108)) (node (lf 140203907735727) (lf 8781397859094644441110) (lf 140203907735727) (lf 140203907735727)) (lf 3195219)) (node (node (lf 91277957943850287122137102) (lf 9297870665461944008728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953392339) (lf 675614712641273864) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775538391) (lf 1062964968028782618) (lf 136905775538391) (lf 136905775538391)) (lf 3441023))) (node (node (node (lf 87420906365067) (lf 918823944785068062) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711622837) (lf 8855419026968287068190) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 7305658327697637818380) (lf 14967070931) (lf 14967070931)) (node (lf 1056893) (lf 1107993268392067122) (lf 1056893) (lf 1056893))) (node (node (lf 1253401) (lf 1135002774548742190) (lf 1253401) (lf 1253401)) (node (lf 1548449) (lf 747675612126429198) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 1044913185855258638) (lf 1826977) (lf 1826977)) (lf 3309861)) (node (node (lf 161631833538599) (lf 5756068777307456864272) (lf 161631833538599) (lf 161631833538599)) (node (lf 14832738445) (lf 108862456250418) (lf 14832738445) (lf 14832738445)) (node (lf 132507192107241) (lf 9076689879462610255894) (lf 132507192107241) (lf 132507192107241)) (lf 3473761)) (node (node (lf 3288703017) (lf 6420178592157042720796) (lf 3288703017) (lf 3288703017)) (node (lf 14564368595) (lf 747672307484622856) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445145505848) (lf 891803990382395428) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 783715955024183312))))))
set_option maxRecDepth 524288 in
private def p28794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186230bc6890c2d18563448614829f05740a746798d0a19e233bc6850ced19d634286748caf1a1c32b46558d0e1952329c6870ca5018615c80608e231f04388473f85e213d47c6873ea03f1be438147358e6a0bc280ec2f10e821cfa0fac03f014e019a0f7c1ef05ee07d278fc0391e3d406e188870c8e471f6c391501986f6073a80bc3111f793f9e34386851fcd4056114816c8d831ccc36046bf8eee1afa3dcc41f06511af63db813900721af403e47a38f461ee23a6c7c90e9a0c9618883248d1f1a3c0b94f4d86223d323a8c3110ea205fa3d0c7b70f411be63e386f902dd404e238869aa02305fc34ec0070d3a1c2a807c513000e1a743c7500d807a1d82805c31106524026003874d0f921a4234dc69b07b9401e015808c8f3f1f243cf4f4d9e9a05fa802c07100e6292a787c5131e1e0c9278fc13900fa001c78f86bc8b6716cc28b5003842a02d2800c4cd0cf53ffe15e86569ffb0f2424f85108af71a0c2bd4ffb87a202d27fcc68704fe16ec30b4ff78562190a7fac6ef0da93fce22e84d1078a14427f8c11f0c46087c6e24fef82ae0a8c08d812a9fdb114c06f8102825f056c0258499025d0ab60ab82ad009204ba322c67f092616b432246c984e2116427a86c902053fae02083609fd3009c0454fe78b3a18c2386c70d02f93f96382817c8f231e442894fe386f6010403240c7818e3cda7f0c4951f891b2e3c186ca9fbf08241e080a09fbb0e040e34fc989363f245ac86449733126c158864502562d663ea86eb8f061baa59bc30f16cd28d62cb8516942b3f7451a811f14291bde59b829b052a2e62355c6ab0ded2cde5ac8297166d3d767ae857c9fbb046c08a8a848dcb055c3724fdb88aa055c13886e5820e1b9409546ad82ae11dc3b886ad0dc604aa7ecc62308ed3f5e158849b1fab055c0974fc582b23f1239cc2f1020a1ce436cc7c10db13f4e39c82f09fa3010479747218e421f3c36246a582b21a92363c6d90f821b1a398c7db0e613f3e13885fd020e1f0c36ec7830db93f36021800e9f9703b47b64fc9856204ba354c6a902b21b7408346c98db21f043be46a78d4e1b227e3c7a70ddf1f6c377468f8d1e1be27e2c1070dca04ba3dac7c90f691ca639482208e871d0c18d468f8d1e1e1a34cc699000d1cbe397822a9f87042405d80f89f83033c2e04fbf881a0c827dccfb902e13ef67878512863b1d0c18e47878f0e144a372c6e50f9e1b5a3d5c6a70f551c4e35587128d4b029436386a50db2041a3a5cf1b0e953eee10483c10af91f363e787cc9f731bfc3a3c7770e8d1cbe39787c10fa11b7e35586de96cf0c643a1c5130e861f1c3c34af195e206ec5b3476187ba001c3b087a30d313ede01187030d5f1f1c3574f4b8e0a05fa386c70d1e960c9a7dac43906593ece34284d70a213ec625181349f5f148c30d4a1d854a0a8450e4fad85e217fc3df87389f3f0f247cf4f899f1204ba7d5c4f51eca1f643bc4f9d82be128c7ce4fa985a608340c081ea9f4f0b4c7c54eff86060bd477f4fa58b32145a7d1c20b03953e86020800e9f3f0c7c1a84f9d899614427cdc3c509963e5428883571f33118c19045958d160f3c2ca44fd89fa13fc1864f978d1616527cac49d093e0c8239bc73705e13c1e2898f0703653e4e2b785589f0b3e141784f9182ca067a0a5c15d02953e3e2ce85ee9f1b1aac3c24f8b830209423dfc6a50f7d3e2627a86e50f9e1dea7b8cf71025101860af84ad00c204d27c3c52503511d9e3e787668f031aa43c084f49f0b1cd43ecc7db0fb11b363e486cc830f05940c3472d8f9e1cb27c1c4690c311b863db86e09f0310341184f7f8a4e186a7bec31f081d3dee3e0872e9ef3167428b4f77856608c27bac1650a2d3dce0208062829305740a44f718dd60bc4354873c9edf05740b089ce8227058423581129edb05840894f6385623d8a7b5c7b70d793da633485f49ecf02f400746678cfa130c3334f658cfa199a7b1c67f09360bc409787371ec31f3c3724f5f8d0615ec7aec2f10f561eb439d4f5b8b3e0fb23b5c7db0ed51d5e3ed87569eb31c543ccc7c70f313d5e0d987150d1e1e6429d4f558e0a05ea3c4c7890a253d4e38486d18f461b423a8cf4906491c7e3bb87508d2b1a5400346a38d461c7a7a8c71d0d3f001c34ec69f0d393d3e351870c9e9b1c341948f4b8d461d4a7a1c3131e851aee3e486ba9e931d443bb870a9e8b0c4c7a24f478d161a142b24f4588323d0e19483dd1e831d343e4875e9e7f0c7479ec7430d1e1a3634680069e77006c0b94719802e05ca34bc71902de1a5c37e4f3986260fd479547018d461c0279bc37b06410f6e18983da9e6b3c8c38a475d9e361d7278ac0071e2a05ca3b1c7770ec53cce3d187609e6307640d947058a261c143e487889e5f02ec0074f2d86f21512795c3db0d371d8434d878c9e531a1c34286308e531d8c3bb87289e4f07740bf4f258d0e1a142d086308f1b1e342894f21817a3c82392c7251e471f1c37c40c5818a003a359c7c70d653c8620280d68e4f1e8c3934f1f8f6e1a5278ec40506411a4e38b86930e0a05ea78dc7c70e853c6601f80a7011d3c5e0038f158df21f1c3464f13807e003a788c51306523c3e3c48f0d8f921d32785c7b70e311e2e3c585129e1310e41f64f078e321edc3c54f0582fe3c0e38b8f018f921c1277fc16503d5) (q (ReplayFast.packedGroup 6 0x3ca679486f6a2630da41c6836295872b0c541512f86d241ba896c01b1f720c6a895c3a506cd2abe3458689155d44a60df90d2a24f0b4433251258f121e1482d51238fb21992890ca27022a29aa521c9fd0236290a88fc5150c614476375812aa23704b47ef86a70dd11c3620f82410e19446611d82209767433c5d95117a0fa3fda88ac43f04a52b0e08a8a32955f2abc5614ac5881e0352557c6890d0e2b142978aae84df09bc300511380360c62888c78d0e4e0882788c38d1e212ece5d981bd16d9443e3c78538a21b010c0494f278e0a3c9a885c04106f60d8a884c40707d1441e0e380629e1f0e34787510581763c4a881c1bd1561176611f85d8a1b31a1c342878d1e6643641ee51018b96198a578c59d08892bb657881bd037e2bb2837d06f0a7543fe00d8316a1fb063c0bd50fb8e9e0c9287cc3191e361c523aec75d07b143de86d85788bab17e42ea50f5874a4352879c68b0d0a0e8c2b250f18e3e0c92877c1dd02f543b6481854f11f143ae0ec817aa1d31eac3744f4b83b23d2a5c8cf6d01a927c64f880df14c12d0e14a8b4296a32e4414a8b50a1cf1c2c3a38318a05300cc81450e5803605ba35ac0330d69438e18b874721c30c3c28950df8bf21e243c2851ea1bb004434f4f0783b23c1a86dc7ab0fc143662378632a1af1b6408346a98d520bc2830c41120c14356020838106c5434e01b81b2a1a306ec3c887011f5d433e180868b0d0e151c185854507020712866c0ef02991d2e3a58324a19700645b350c98182003a863c5630cf5431613c8618a18704d415a80d4a18308442c850bf83de07c41068184a17b0b640a750bb8ade41bc29c5009a0120c9285cc2d3216f09dc12950b581260234859c20f01713fb60e88feca16313ec2224b2188320ca258fcb21163e0c32857c1d91ea942b615290ab8c821f3439b50678466419a854c2330309429e72881d71a05429620883ef07c9428e05b8066a14305340494b4196862d04186509f9ea206ca84ec23d0441426e1e58f96a133110407b509782c2141c0af850d081e034a84ac2170b21416620e9058a127106419340f189aa03c422250919f0a1992847c3f519a942360df8050a11708f46a45089852a3a0a843ce77210b0a546e45083852a3732840c2b70cb141fe13c8616a0fb414c37f507b87ca096e208832684af096c17a8256a0f30a546cb50738b4241ca83bc19102f9120611e8be488f711ec2408510a0eb003428b5073817a0faa838c6350cb20bcc33d506f8f321e1a836c403064141ae2d08516a0d316841f64f3d9e7a0c62833c223044141961e58590a0c70f1c2c850618e3e0c9a82fc2951b29417614a8e74a0b715bc28e503f847e40fa82cc24101cd415e138873e9fef06347fb505583b606ca829c0130d3d41460eb904f848205fa826c6f505e1412e0eb817ea093004c5fa50479f7a0c9a822c22902e5410e23783dca0833cd40d94c0d8036004c606503f8452088281ec18d1ea940ee0eb81b2a0733d847f74f7f9efe144a5ccc7b50ec62e6281bc32107de0c9c7a083d8a06b09d412a503388da0352818c6270a2d40be33785648f7b1ef43e68640870f0e1c190502d88160c82815c1d505e140a604b8050a04f06f4810502584461712811c3c704363e5a810c1931fef004c0b74fed8466061a7f0c18903053f6e35b871c8e531ca41ec46978466061c0c281d103121a5c0d946498b32192431a46b5812e004434a86b500a13f3e114872584421c940b94fc9836606240e881829f5f005c0b74fa78bf217663c487b50bb13e2e1fa83d89f1304240694f7f8ec60f627b8c6911e1a0c9a7b1c5790f561dea5ccc5db07ba196c23786368fb7127c24347cf82ae3e223e4c1571ee11b260ac86c88f8f055c7e447c18d023f3a3dbc2751f4d1ece22b8fe08f5b12547ed479b82ae2e623cac1571ec51e4e0ac8fec8f0719fc7fb47778d123eba3a0c2751f151cce3448f7e8c031a0430045ff8d0217fa2fdc6810bf504b60ab812c8257055c095412982ae04a2331c67d0cc5199633e86648cc319f4330409f82b6027a18bc30f062d0c6e187831a86330c3c18c45fd8d0217f231fc67f0c7d0c9e1888326814b056c05240a182b602822bbc6830aed15d634185748afb1a0c2be410782b2041a081c159020504060ac8100820b056408246418cfe1902321c67f0c8515e634185788ddb1d0437646f58f061bd2003c733000d1cae399872a8da71ccc36946b78eee1ada358c7770d611d663d687588eab1eb43aa476f8f821dba3b9c7cf0ee51dc63ed87708f1f1edc3cd46b58f6e1ad23c2c7c90f291dfe3e387b28efb1f1c3c945138f1e144a27ac78509e91dee3bf84f48ef31df427a473d8ef613d239dc77909e90bc639e82f08d431cec17840078d42001a348c691000d0f6618983d887bb0c4c1ee413f82aa04fa0a0c1550281028e0ad80a286530c44194414382aa050a800c68520013e0e3448f829fff1a1c7ff500382c6400a7fdc1631ff5191615586449fbf056c7ef4fef89223fba7ddc6831f753e7e2318f9e9f63057c7d84f8d84f63dda05cc163017102ce0b180b2816f058c05b40b582c602d209ac15f026905460ae8150829b05740a645938d16164a2c8c68b0b21163e345858e830705940c146598d0e196230dc6890c3506160b281848cf71a1433d46198d12) (ReplayFast.packedGroup 6 0x19860ae815f141a131c33f8163132e054c3308a2f04120f0480e873f0f8a18f4300466182ba057c50684c70cfe058c4cb81530a1e0c242c8854d0cca1f7c3f187e50f7e407430081fb0c7a287c3c08561077a28a2121c67f02be058c4cb829b02ba054c28785cb048614642ff87bb0f8a1f6480e820103f6082450d8a1f145e42542af854d0cc22852121c5cb05362ed433f815f02c6265c0a9850f06123e5c5d78a2f0412146c297901d142e286c3e285fd168e16947c68a2081f70a9433f863902ba057c50682c502c6265c4ec829b0a1a0c140a9850f061203ec3198a15176a090c7cb86190c362ebc51785cb0b4a15bc10486610fba1f943e6901d0c8209a42498a210e6316f451542438536057c0b1899704862b8c0108527142d090e0b181610a4e00ba07dc6390a1a13fc18282f901f619dc30b85990c6903ee152867f02ba057c50682c502c6265c4ec829b02a6143c18481610b9617942f18a2501f603741318b2b0cd216445178209052a1cd43988242a34b1de43b78422a34705740af811f0236188c509429382c6054c0af8161146628c44cb89c9145e0a2c149867f04e2116410483c1203a1f143d885fd0c7615e28d0ca31022a2a028cfc54d02c6057c4cb86c7077a28bc2ae8a28a33b045424d8a8293b305740af816113b204544e4519b8a1e0c242918f96a333028c35386a0a09b0374131904d0285465e0ae815f0c4a1884561519586f6431c885519388c60c2a883c30905fe057c0b191068c93127c324519186260c3c615518f837605ba823c313061e3ae281dd18306a92dce01d903a8dc3055c0ad81550052263a091c6e102452b86188904695b32dcc570818f15b12dce0c6819316e546360ed855896d72e4c1148b6aa3173e9433b51898072001a8c3c37906c9461601e8006a3070f1419640e5827203928c0c2bb22ff082c0e2517d8b3a18da8bdc36507860d9a3c2c5990c8e18d237dc7850df545e61f780d6a2ef136c33b4b878786168434285a120d22e1c1f5517595da132c1b24f2b86263caa8b9c1c11f5d45c60b2911583da022a560c16302be019255ec30502ba0be40b080f5222a03da53ec6690ac929ee01b8ae493ef05740b08abd14f603744fb49f982ba05845608a7d01ba27e28b7c41101ed29b60ae816113ae03845364b298832106c594516d82c60574046516b82f63d24192516982c605748b3c3a5011945960b1815d02be00c401d9165007a00dc573806506ae02328b2c03d15f1458e569818d1625458611d8b70a2bf04ac09f86ef0dc5457608186d91fa5456e26382d1028145661588640a2af0b0c1785155871a02320e6c3ef01b107260e482fd0399454e017845d07a20c2a363c209078215ea225c27108b2041436380a2888f112c27c8446a2a31174220514f80de0b340a1514d84ea08340c081a6a29709c42fe447188e20f6a8a4c043074a0d8a8a3c211204545161d58362a287016c068514188be1852124c249030d44fe20d83d8a27b02ec07a513b878e163a89cc277030944de16e84db029d44d62d48d6ca2670b6c7f951038c6618dc2cc8658a1e7135c86cc2d70ced433e2b2856b04223e5a863c32106ca118c265849d078a0c2a85ec32d1e8f13247a350ab89aa42f2811c3cf0b2540660f38186a02b135c33c4ffd86f240627f9c4d7218d3f9e14080f49fb709fc06a4f9d899613441f64f9b890a41a27a3c45d0a21178686285e10a2d3ca61bb833106153c9626c84db0ad52ee601d80069767106c7a1470d86221c325d6c3c70ac208442c94b958796164a5c7c0bd080a0c841f483eb068e13242884b8b879e163a5c4c4d502951b4e07383290da61d4a5c3c45b09a20c2a5c0c6690bdd2df62b3856b2046060a5b6c48506c92da62b280850acd2d8e0218364968714bc5a14b5588be18625a8c45b07be1112277c4e709da13bc31082c721551cce14187329697126c3e68f610c860a6c0964b4784d616a42fe4b43840615e2598c4d316612cf626a80f305aa0532598c2d70bda19da576c37906c52b7e15d85430cad2b2610e80b88be711b423085f2958f117455cc46b01f12abe32b8fa50cb11bde0df908d1fb6434a345c46d0c3516d62da85168d1312142d0836500120faa343c57f0ad11a1624f84a507d511ee6b483f51ac90c06180847a8a230c047fe450b86023fca282c3011f350c361808f9c86170c042884307861a0c0637b8f290b322d4459e86850dee3ca42cc8f25219e1a2c34486870a16141418583070602071c1188b4b15be17e45988b690ade2ac455c8ac915da14cc2d68aaf158e0dec2074b3196622d2c56f85f9060e1bdc7948599060208c418590cf038e2cf434481bd04522a9a598cb4b15be17e4180830b219e071c59e86850d161a245c78b630ade440a56fcb4306262cf43c38f230d161a245988b63171206f4294818921ca05bc5be801306922b7a598cb4306262cf43c38f230d161a245a38529031244cc14a8b3096970c1c37b8f290b320c04118830b219e071c5a183131fce2cf43c38f230d0a1a2c3448bb9172a2ecc5b690150452062455285290ade2eb25a3cb89052a2d1a59ed0cf17160a545a5468596861bdc7f386851e8e0e3487986870c6611bc59e8b811e8a2e5259ec6f716860c4c7f390f3052a43645aa841916792d0e37b8f2516862e1a899c1bd2029))) (q (q (ReplayFast.packedGroup 6 0x263c3e28a0f0d0608241e08aaf09de15343008a150f7a0b1c32b866514261f743f087d9091e0a943e687ab0e7619042bd84590b4a146430d8a108c0313bc2a68aaf02be03ec08f816302ba046c4c787c5141e0f04341884d02a60bfc2838bbd168e1b1c3d786010f012d1e07d811f02362ef42778aaf02be058c0ae898f0f8a283c1e0868302420a6c286830502a60bfc283851920fe172c3348657176a284c24782a50a5e1cf43bc8a430f9a1efc32085a50c36284428d8b4713f63e34500507f8a32057c0ae816113822134286830505fe141c30c8a1104e241fc86b8601891e122c50986011411435e5de815f02c605744c783c10d0605844e0815321ae1de283fc15f02c605744c781611382213c5d745df8f9a190a277caaf02be03ec08f816302ba046c4c787c5141e0f04104868302c22704426829b0a1a0c1417f850709de1964509848f054a449c50a82c720fe114c22c8a0b1422185c2ef8516a0ff05740b0815f138214340a9873b0e7e1f6413182710cc6280c50885cb20fd449e28382ff0cb213fc17c8f5f8cf6198433c4bbd82be05740b089c1109a114c22c8a0b0d4a2842277caaf02be03ec08f816302ba046c4c787c5141e0f04104868302c22704426829b02a616945de8a13091e0a9432087d50f02115c22984591412282c50885bd0d4a280450a826909dd2ef60af80fb023e057408d884d05fe141c7d28656965716cc06c4aaf81f6047c0af815d0236213427f82f9096a12e45058a151656057c07d811b023e057442682ff0a0e2abc152829f142628042da8658955f03ec08f811b02ba057c25c8a15096e281c2b189ff058615340b089c1109a12d450586a5142209c426f8163131e1f1450783c104121a0c28681530a1e3d7c17885190dba0cac1a9801d020d1f1607d811b023e05740af850f061216443e284b9096e28542ae8a068f8b03ec08f811b224e2ef40ae815f109a073c509848f0cfe054c27a86df224e05740af8163131e05844e08aaf0f8a28444fd82710042041a893c15d02c2057c4e08459155e28425dec15d01f6047c08d815f109a143c1848591039e284c152867f0a9a058c4c7816113820a6c0a984e1077a281c5668561155e28544ff8a11058e07ec1389090975f007c8074b2b8cf62b8e2f48516959b143c184855d0b212abe28783090a423e5a3dec2ff0a0e440a300c5b30cb116fe263912689db1ef430041cf85fe141c55741198dba040a07dc29b02c605740a9815f13b203ec08a82a31352222408c84df09da139c22b845308b229dc53c8a81039e1a9450a81cd0eb6407410282090b7e28e23adc50d02ba09b41348a3914b616f439941cd8a1a0c140ae87e50fae198c2e586170b4a16e40e646a58a1a13fc18282f90bc60b7e8c58616839f0574444815f05820b1c52f8a33142904660ae80fb022a058c4d482a313b2057c08c8a390042081413682df142a1d6c53f83c10d4a05740af82ff0612011402481cf148518f6136863c8eb7058c0ae89a902a6143c18485910aba1da4537809114960ef480282c3159a466216fc9d904da058c0ae811513520a8c0a9867d058e18f208cc15d01f6045444481631352276414d815302be0bfc283875b02320b7c131827104d2297c5408a5b233629fc1e08a33142a197c2e585e714f212fc33187e30f0246742dd86588cbf05740af8115111228cc50a816313520f04151850d060a054c7fc861920fe467454186330a3216945de86410fa61f543d587810cbe1b1a519c50d09fe0be42f2918b20fd0466147811894630c1417c825291170c2417c81ec8ed3143c184855f0b21046607d811502c605744d48119041216fe3e28a7e839b1904541411981f604540ae81cd14b627640b189a902a61d6c1518fd30db20bc43e28a7f0dd640743b487d71116046417f8507146219642d285bf14ee125451941cd82a603ec08a875b05463f4c36c89d9039a041a519c107025e0fec00f8f3c946303ec08a829b02ba057c17f8309233a2a0c3c1852f038e290a3e2c50f06121eee2928f968eb70574341868114fe466c54041cd82ba03ec08a888905fe141c0e6867f155e2a0a0e6c0fb02ba045444589d902c626a408c801f000e1d24111888905460a6c286815302be141c17886eb025e44840e68a77062e0c7c5ce85171f4a168420741cd82be05840e646a98b7616e406c463d8042081435440fb82be03ec519815f0a0e0bfc32b865910c63e92121c4ff05f228d48c540fb82ba057c50682c502c6265c4ec850f0c720a9407d8a3104e2116412186330c7a14643ad820103f6082450d8a1f145e157c84a475b8c7218cc22c82710cfe057c0b1899702ba283427f815305f240743e2875b0f6217fc2e5867b0a9a467c7af8a2f0aba28a42628071072918f631c827108b2090c319867f02be058c4cb84ff02a6143c18482f91f2e28bc10483c1203a0bc43e286dd0c7a17fc7af85cb0a9a19ea31ec7d70c7218cc14d863d0c7e17e45d886618b3a18d231ec15f0612143c7cb8a2f0f8a058c4cb83c108b209c433f815d141a054c29691210c7a13d409d81028c7b116428684ff02be143c28382f90c7a124c8a58a2b0b960c7c33d838b069e01041d18366848719fc0af8163132e0574506829b09fe054c287830905f22ed41218677142a131c33085191f2e28bc104856f2121) (ReplayFast.packedGroup 6 0x1dce08a8a208caf05740af91a08133011c04c85d515cd0c7602083648133026432b831d06ca0d7c0048f750a1a13fc182816302ba057c17f830905f205842d0859d166a2d045a9877301ea2c3c222823f083a2aec511804b137d1dce17c83050a1a13fc0ae816104aa03dc1958440863b011c32b8785169e0da41bc8b39061e00643da831c839f18d431b81652061026659980470cae1e145a7816306120be40b081cf0ee62ce48c3837900860d7c57c81eb071a075c04c8335005e2cec0c4916a81332d14599830502c60c2456a81a7032202644d9477380321ed43b4c30f0e85073e01b80470cae1da459c8019039e1dca3dac30505fe0c2417c83ef07ea41cc5a04773808e195c3b48b39061e2ccc3c2830905f21dcc1b48f07169a15fc3da868706ce010c0f547b596661434182830905f20eac57c81eb0ace075c33486170a520624873817a8ee7011c32b876916720c3c5998b6315f21e2c7858b728ed313fc287830905f2461c1bc800b00860d7c0f58333076a15fc28b87690c4e15123b4c57f0acd1d362cf843707d91c5e1d583668d5b08242bc466184120f047b146578ae62cd22ebc45920ad1756020838106c915ce14b8b56839f06ec597404782be17540b18047036a3dca023c2ff0612071c02340fb8ee21b8a023c5d5008a011c07d815f039e058c4dc8991097615cc24882a3025a1874371877108ed17560af80fb008e0c2417f81cb16922b9c0df8163137215cc30e8991054612440e784bb0d5915ce0b182ff0a0e195c5ab86231375011e07d81cf1692011c29d8041008602645738af915aa06fc1b6806f00e22ce486983350e2e1d3459d453b86d20d9204cc04100862b9c04b8af8808f057c07d8b4902c6011c0da81bf1ee62b9a023c30905fe071c07d81cf0ae602642b98ae7006e057c50d80470baa14ec869871d11a61a7a2eac15f1436011c469803715f201bc2dacf5121a515ce0b1815f1ee502660e784bb058a03ec5a48ae7006e026457c81410de21dcc1f88f570a77010c0b1815d16550fc62478fd8813303ec5738037039e12ec5a4806f013206cc38e87150ec61e6429d862316ae2b3c182815305fe0c2417c8639091e18d423b85990b4216743b88b4f16822d4c39d83f1082a0f622b8cb470de10a460208ac08487180c29441cf81f616d40e7850705fe19645a4815d0612090c59781c7037a21c20e7c5b5052213fc17c81cf0cc113be13884591f59073e27782a30b6a196c14881cf02ba03ec5a48acf0a1a0c140a982ff06120be40b0854d0cd22d4c31a85a10b322d0430b8b4f06261da45a285f90ae615c454089dd09221e243da85d70baa0b0413184b508a61cfa3b4cb4f0546058c0ae85190f8a1da454089ad09221b1c874812a8f8b0c1417f82308ed3058c0ae8769150626bc36387af0f7b1bac7f747698a1a0574283852d0b52169c52a8f7d14ad16d63de82908aaf188c3108a848523057407d8b5716920a4431d8b4f09fe268a148c15d01f62d245ab850705fe195c0e784ef159e2a0c248862505462a342ab829102ba058c4d78209112e054c17886eb025a0124025906e8aaf05840ae89df112a098c1388a6514662a2a0e7c0fb02ba058c17f850f0a0e0c242ab865716ae16d42c889ab150626bc3128a8d0ed215740e787c514a126ae2ab80fb16ae2d2431d8b4f09fe05744d1c2f90c4618844448a850c0328d433b45b594fe188c544455789de057407d82f90c021ef42da876914e2158c2ab8ff28b6b1ef4300815d0b6a291c5668a4c8b6b1ef430084ef01f605740af82ff0a0e058451889a3039e223454485b50cb1073e0ae855d1102073c53a49a38cd20574567850d060a058c0a981610c72126c15886350b32185c4d5855d13ae268c5308a7293570ac424d816302ba054c0b089db13562a1c530c2c303f609c4527d11d05e128c63de860109de03ec27f82f90cf6155e2ce85570c7218d22abcb49169a05740b1850f061216444d5865b02be155c3ce87990a6a14dc1b4804b036a01ac573460181f60bfc283860122060e340b1815d14621da40488af9149e26bc0398a50949f058c0ae82ff0a0e196452780730fea073a527c8751f491f1604887c49463141c17f815d15121964446816102be16d2300c4ff05f218e431986610c7218cc1c680fb02ba143418281630cd22d4c31a8599166a185c3008af901221da40f38b33146208f4530460181f613bc567860102c605744d48a7f0ed24012300c2b1093605740a98161096e180455783bd20561da44e98f8d149d40ae158849b02ba054c0b089db150e3e3622c8bb58e7a2d1e7b0812a955f058c0ae899d0ed226aa300c2b102c605740a98161058601cc4d6898104e23fbc375902a89df03ec0ae815f02c6143c184884d141a263c2778a0f0b22073c509862316ae18cc3b4855d155d13be0ae815f141a03ec27f82f909de1804509862316ae18cc330c6610cf52cae0e8808a8c0305740af884d05fe141c32b86590486440a277c15f02ba13bc3008a12955f27fc0488a070f8b01cc57c46018a0e0bfc32c815f02ba058442685b58b6a2caa277c56d02ba057c50680fb1692143418286390c4614bc5ab89fd0c6619a431a8b530b32185c5a78a110b5217e45008b451f1a14a207dc50d060a058c0ae815302be0bfc2838161053603ec08f811b1382)) (q (ReplayFast.packedGroup 6 0xa2c09e8139058a05844e4850d060a054c00f84e70cae098c39a8fd30fb21b6433181050b96115c30b85b91455139e22c82710e71112e18482f90ac607c200fc15f00d605745068163132e026408e8161003e2722149c15f06120be433186650b9e1534512818103e50a2e0af816300d6265c0ae8a0d0276026409c81cf023a0b140b089c910ca218c0a982ff0a0e187414586551322285433e89b30cae11641388fd30db22ebc082413b839e07340af806b01320574506811d058a05844e48163132e2194431815305fe141c09d861d051619544c88a150cfa26cc32b82710d421a9c5d780a2827705840af806b1392058c4cb813b01320574506811d003f219400f869f02be01ac43285128277073c0e6815f00d6057450682c502c6265c023850d060a054c05186cb02760a4c32b861704c63fe43c28a2115a20a7c178429382be058c0358997039a0574506816113920c1417c844b01b6037412a8a248277057c0b1806b132e073405186c30fb21b2c0ae8a0d058a05844e480990b960a4c32b844b01ba037c09d8a25145a198c2f68a148527073c0af806b02ba2834162886302a6098c14982f1053e288427881268527057c03588630132057433e89d715a1098e0b0815f00d62724431826304d228945108a33024d073e0e6815f00d602640ae8a0d023a0b140b1899711a60a4c26e84970926448451584e7039e285431985570bae028c36185bf0fb244022ebc16102be27240b1899710ca007c79e831f173916fe273815f00d6234c152867f02ba283416281611392011c295850d060a054c36286cb0f9a0bc431f82710b4a185c32b455782ba057c0358a0d02c6265c18482f900da01bc50f81f100d6057c0ae8a0d02c6265c0388a2900de287c04c81cf142a139c0e680470a5615342b085bf21ee26b20e7c15f02ba01ac5068163132e13fc17c85571452175c0378a1f0ac63fcc44586790b3a073a2ebc06b02be155c51488d30526124c515815d0132125c89084dd054a19fc0e68a0d058a05844e48163132e218c0a9904d144a28cc32b82710d420bc435386f50146050c00e80df145a0cac7cf455782be01ac4698293092628ac0ae8099092e448426e82a50cfe073450682c502c227240b1899710c6054c038904d144a28cc32b82710d421a9c3ac80a3003a3e7c191839289cf0a6c04c429382be01ac46982a50cfe07340ae8a0d058a05844e48163132e218c04c815309ce188450a80a1145201c4262904d0bae289451986568143187427f82f902ba057c04c88d300d6188450a86770b9619e42a6886301420a4c278c5dd0a2d139e0af806b054a19fc0e6815d141a0b140b089c910c60264023852b0a1a0c140a986430f961f543eb87d9203a098c1388269144a195c5108a33142a131c33187810b96115c3988616839b057c035815d141a0b140b089c902c6265c4318099008e14ac286815309e213a41df83c1077a44844d68a290a8214f44698a1d0142190c3eb901d04da098c1388a17144a195c29185e08143026427f815d02be0be430e8621142a157433c406b81320734035828f01410e460c081ec80d7058c0ae8099022a26a4023815f0d0619fc4d68a830a7a14fc535806b00962b2a0e6c16302ba026408a89a9008e13fc0af82f9040207ec1048a43149626b429f81cd0abe3d7a0e6c16302ba026408a89a9041226b4023815f0402290c2a08a6b0a7e467446982a30a56155c3c187d50dd604ba050c15d0132045444482a313b2054c0af82ff0a0e028426f84e708a6115c22c8a7914ee195c352875b142a40740e6861d232e16e432a40a182ba026408a888913b2011c295815f0142098c138826914be195c52d8a33142a049c469919d232e1e0c3ea87cb0fb20e4425f8a790bce26ac32f89ac8723058c0ae8099022a26a40a987810782198c4d685cb1355049e28682ff0a0e3fe42dd917d0ca902860b1815d013204544d482a313b2011c295850d02a6057c28786a1203a1cdc17887ab0fae3d8436e89dd0c7a0284093873f233a126424a9121020e29dc29e801d063e26b41aa8519137d049e04c811502ba28e40b189a90546011c295850f061213740938579135a14942c9839111a6190c2ab855d0abe4014537439182c6057404c81151352011c0af853f055a290a093c06d02ba026408a888909fe057c28782f90a9a0e4453783b5065629e425f8a150cf219ec2ce90310c6902860a982a30e6e277480e87d70d421eac353816302ba026408a89a9008e14ac27f815f05f2049c05084dd0092012c52191210a86150446989ad0c861ab430e85570a9a19e24eec16302ba026408a89a90546011c295815f077e0f0489089ad0a7a15044698a4300922d2a093c6a10e7e1a9c09380a093af40c450a49bf84120f047ae49bb82be058c4cb8099008e08041048a1b0a7e26b2354c0470f0a169404c852b0a1a0c140b1815d02be046c08f898f109a264450a862509720b1c3548a13054a18fc3e587d30fb21eac33185cb0c3214647dd89b98a42283a354c16102be1aa24d9c15d02be0264023878510c6264450a8a0d058a27642d281530516465c14c85bb144209a439b872d045526b60ae815f145e045453f49ab8a1a0c142908618934705740af8a17022a28e24c8c4ff05f2180232bc6570131234e04c815d02be2b0a3dac2c70cc5) (ReplayFast.packedGroup 6 0x4f62ac813d21f928a60c781931821288e0538a23099e0232511c0091445289e20d8328944b0c4478748658a263cac3a388649447029c78c808d14430b640a647798836442c1bd838d0ef20c7250fc41b064d13f618384fd0a1a110a1c4c389061528760848fc3215603d250dc18f031a2f6a50bc04106ea0c2c1cb8362942b085c10e80668fb70d9c1b184c90fb5284e1d0837494230acc0e34a0f84620ad40694a0d84fa11847b64a0b82be058c0314a098d621bfa503c13101a5280e3c786fc8d370c3c34d49fb826201a24f6c30f201d1c1e01e900e86eb0dd438349eb830e40d40c147738ee6280408d8a5a8ee7047c3b949dd847e4442122c2451fce06124ecc2d70ad5275e16c856a937f2adc52980df13d526e64dc8a5901ba27b24ddccc1052a32f24dcc0e301c227524d9c0650572019a4d5c161135526b668182291a5526ae0af80d093470b6c33c49918942194a445c7010e56222a469c22911151ed61b487b4911705c40c490a90441219629d8316909f076482747d7852a33f23e9c1d921f91f3624e84a506c91f1e1d1832c8f8302fc21487b987fe0fa23dac46f06391e6e1d1878386ce42f41b1477988de3d0a3bbc71f0ec61d6e1948741871a410c1b3473f890a2db45c383668e7308a488c47338aae1e42398c01b201d1c1e1bf830a8def121c00f46df9e8e0d9a36bc463081d1b261fa86ac8a7711bc29d46c586d21aa2361c15920991ab61898f7e8d530c3c79e44e782b2139a352c15b137d13be0ac84ee8d1700dc37b40a185820282330c0412329197e00d90e28caf0cbc794463fa18e0d8a31ec0372119178634086c88baf0ac43e345bf82b21f0204cc1fd013115e600b918e8aaf0c44003454386f245d2278c0112051138633f879a892f0c443dc41278b76049a023c459008d069624d91588347069418181a2891b010c8b34457817e3c22225c4c916a10bbe2ce8f6885d316745c042e5808645a2171c2dd22ed0a4e2348732851f0a14345428b87a62b22131c4ab15bd073e2578ffe839b0bdc1818250827b1e84383413b849e061a093c2b704fe1954280861a81430a7c12f86a08133154c2bd406b899a19e2023c2710bfd007e27f815d02be0be4023852b0132007c08d811f024e285409d806b09ba138425b8a070142284c15286430fa61eac7af815f02c605744c7854d0aba1ab450740a182ba057c04c8127142a007c08f811b109a40c417f8507014104ee0ae815f0236047c42682ff0a0e18748d180a193221952035c099051e05740af8099024e2854035801f0236058408f89c108b221340b1898f0d02011c29584ff05f204ec3d8813d14860a8410080a109d2123c2468a13140a14f450781cd0af102863eb852b02ba054c0af84f50c860284509413d82be058c0ae898f02a604f427a83bf078228142a08a0e827b05740af81ce827701ac04c801f023605740b0815f023e27041388163131e1a040238153027a290c09d81cf891e12345098543140904ee04c815f02ba007c08f815300d61a0408d8163131e05844e08271027a290c0938a1508b22134023852b09fe0be409d8a130a7e283c33081cd8a9a40c433c413d8542080480e413b80d6026400f811b02ba05840af811f138209c422c8163131e1a04023852b02a60a94321901d0faa08241008781141e290c1df85411409049e0358099003e046c0ae816102be047c4e0827108b2058c4c78681008e14ac0a9862509720b1c0938a13091e0a9432187d50fae1e0480e83bf078208045028a0f0a82290a093c2c7003e12e4312806b0132046c0ae816102be047c4e0827102c6263c34080470a5614340a9850f024e12342458a05141214f42a18a0f1486082415089bf203a14643f286650cc60c7c2a785cd069e281c1958a0a824f011c04c801f0236047c05082c709721894035815d02c2057c4e0827108b2213c0b1898f02421a04182815305f21cec27a87d90dbe198c2e585cf14062ebc08280db04a902860af816302ba263c1df83c1140a14f4507406b803e026408d801f0132028409d83050a1a007c354861b0a3201ac2e5809902ba057c08f884d024e27ec4dc815d02c2057c04c801f023e27040b1898f0042011c2958fbb0f4e1ebc3ec813d177a285431287b4827b1b7413681068277026400f80a10a1a1aa43994127803e02640ae815f097212d450a86a5141502860ae815f023e2842035c01f0a1a0c143548616803f0264286830502c6057c0358863132e007c1028209142e26b405086570eee148c51a8618814301ac00f809902be058c4cb8209135a049c1028a1703f6287c174815d141a05844e482f908b2028408280db01ba1d0451240a180d6007c4dd88d302be058c4cb82011436011c04c8209135a15045138497077e0b94177815d141a14ac0a986d70db21f343bc8643098a0284514412782be058c4cb8205142e0c14184801d1f0d007e0ae815f00d628340b089c902c6265c04c81cf027601b409c806f00e2287c514844b003e0b8c14f8a21024e195c22c8103008e057c03581cf027601b40ae8a0d02c6265c0378a1f00e228a4225801f053e2884093865701320a8450d853f135a2854145813d039a0b1429586d50db61f643d582930afa146c4d1401f82ba057c04c806b039e04ec0368a0d02c6265c0378a1f00e228a42258a150cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1c5658b4700360c3c14b879119a6234c8218de295772d1c83c4707968e0c3c5458abb00361c1a5a3c295061e2d3c7ae8b471f5a409406d8175052e17a44278df48bd3003400485e89f5b0a545a78b4704763d7400d830f1f5a0764808911102ce3d527d6cb4f168e036c0ba8f0f001a00242f48df0968f3d7400d8b4f061e3eb411e8707061e0a5c81a9043168e290a7d6cf5d00363c3c18787071fb13d765a78f0f061e3eb48268fe71e1e41347ae8faca09b0a546cf4fff883a08fc564c6990ec21b463688ac8969f0a547ff8f0f169e363c6d890251b5e410c7ab502580360fd4812903e969f3ffc7878b4f209937d66f790431be52d3e5a8801b061e003428b8bbd169e166414b8791177233625a7c30f1bea2d3c3c88bb9211d41366cf8f5d9eba410c14b8da0a08700347d24fff852a00345258acd16a2290c28b85991ffd40d605d8d4496a3006c1fa88d316a140c60da8548a057191c2e3501f87420cb2787c295001a3de480f8f0ea0530d9400f837d061540963958b5095e3036c578501f852a409400d8019001a145c2cb901f18ae17542378f391b394096006851713da2ef42cb88650076423a80fc1731b312bc60048af0a02f0fd418d5013801a3de27d6c29514951bde28386f69f0f085450846cd8d9a05ba5aac27916a93da6395909c9ea308fc7a14f4b80422f225a2c23b047e399a445c88b0f2105ce0b98baf1ea11d7e3af859905363da20b9c173168a368c0b98f510036002418781bd14be3d2a5a2c1731ea200245a28f4b8dbe33220b9c295017a05ca5a3c229222105ce0b98f51003614ac0048315061e2d1c0de8cbd20222b2c5a286df199d3c3e14b8cd3817a379a65ec0bd1bc12f6e14a8aca965702f46f24a73852a0a5c6f34039807204e47d6869882e70a540b98f5100360c3c5398b2b0f22403c7a781b1209d2cae7a88a7307aa006c1878175037a40447c34a739ea2006c004830f14e61e444328bb90dbe423a539cf51037a05cc00d8009061e2cac11f841d0e4a088c5a785130bb20fbc3b185f707ba17242378a7296573d44004830f159a1b7c3c887010d462f6c01d80bb197905ce14a81731fb23d4400d830f165608ec7878f4b1be12cae0b98db11ea2002436f8b4519ad05ce14a8f51037a006c2958009062a0c3c0b9901114be2d1c36f8cd282e73d440de800d0a2e165c2ce801b16562d2c37f817304520a5c6fb4b2b801a145c2cb800907ea36bc36f8b2b211d40460ec87890f0e3c04791817f043e05ca802c2971bd12b8657085ee9fff02ec7f9c2971a89213e3c48f01109d3f9e20e878d0da23ccc82c811f07b914de3cc853690cb0024187886494f3006453c4fd98176350a7ddc5f720493eb636880e69ebb2d3c1fa8d9c9ea33eb47a88fbb149a3d747e1c29b1c3d3eee14a8fad9ea200341878a4b1b220a5c6d08f790a2e367c2cc841d047e17645a791110b5636727c6c50309f60f2424383609ec7165c7b14f878176003400485e91a7d3dfe7b28f7d82863dce35587e49ed302ec6b845e987461e6c196851705f20c2427f850d05ca07ac22285e90ad53d8e30185c495e30e8c3cd832d0a2e1f6c27f850d15e13d7e05d8d529ebb003428b85990b3a386c70e83f5169d3d6630185ee9e1f00241d18f0f0d8a0d8a7abc2971b652b7e2f885ef15be0cb27a8c0bd1e793d0e6a1823b1b613d0611d90109af302ec05e8d788ed30fd43b4456385b6158c80a4f3f803231ca78fc1d71e3d3cf683c8e1287133d6429c438387060e22794c1bd0365234e380872b11a51bee37d905a9e1f00243cd83a322ca0d9a1cec3af073a0c2a784c43b075e0cb26a0c22f0b9134f6382904a9a7710ec1d6832c9a5700f44f64bdb837a29aa52fc03b0d3e297a5dec0090dbd2ebe01e8b9d803627b25acc0a700c9285e3208b591fad284e509848308fa285a5c3c1db213d2e061878f3e94270d9c509836496af0b4c0f54b538bf210742ec4a7794ee01f229dc53b062d1b7e17286de96a31d2418d4b4f883a1ab25a5c0090e8e1d8c5a4d0ff0a7714ec1ed4b4780120e8c3cd83630a0e143c883838a968b06f4595c01b061e00ec34686951e463c2c5354ae18be22b7e16b901494b30c3c52c4a65861e299236fd149074a1b7c1964ad59c2602fc6a44ad19aca02fc73b4acf817634d2546c0bd151904f62b7813c959b02ec6994acb817a36a2564c11f01cd2a2e05e8a8a957702f455d4ac38e3e287a560c01b14e12aee05d8d4a956f005c01b81bb1e292abe01b900e951b02ec6b44a8b817634ea2bcc18f0af12a260c7901f21f92a1e0c181d122511d7e1fa875e950b00d40034a83943e3d0489f4a819ff600ba53fc3110a2529e601a869e94ef3dac3c54a75817a39da539c3650c7244ba511c00914460d9a538c311201d29be0de86ff0e3a29ae7e490e494cb006c52c4a618ea61d2419291312225297e38e8b7294b7374414a8e8094b300ec80747778eee1c2a52bc71f0ec61d045134a55814e00ba529c38d14a3405c5134a4d81763522525c0bb1a61291e20d8ae0948702ec6a0475d8eba43fa51cc039201d28ce3a987650eb528c605d8d3c945b106c5168a1e940738540c88dfa8ebf02ec6b646cd940614e208ec75f0d9a04740734a2f8836404a516cf4107b928ae7de8a26944700245114745a21e1d123a5c74b2225) (ReplayFast.packedGroup 6 0x15c0ac815b03021b3c03f80c4934b266417e86450182017402b82d502b2056c4d48fa9134926a6060805d150126064d489810c8a030402b82d502b2056c12887d10fde1b3c0438f2e8fa3191406087d100ad26a632280c100ba015c16a815902b6266417e8b57134b1b3c4cfc0b509f6053a4ccc0c100ba03424c3c20d005d260632280c100ba015c1818275150200bc3e8c08100fe0564062c0c5001d1b3e4c381ab13091916060805d00ae0b540a982b9139608b618181c48183015c16a827701d203040a48a2f04a101de040907e80bb015c16a805d04ee03a403b80e582ca094203bc05700ba030407482d51e26052202ec05705aa05640ad805d014e00fc01787ef001e03bc0a684d90f6e3c6202ec05705aa01dc02e814f099e13647f540c5905a06ac417407780ae0b540ac815302b643a401789851f5206ac4c3405781ca031402b8155018201dc36782b9042a016c0e24057818a015c0ac815b02aa26044e8805b01560ae40e240c581ca05640aa822d019220a4062422d81ca015c0ac815b02aa08b40538b43130108b602b864504ee08b409a80c1021228bc17982508d9f056c0aa87f5001d08b63228133005208b2322c0e502aa05640d589d313aa20a479787b716be273a2d6c1bd037e2ba2116c2eb05ce056c0aa81350192032c25684af133e26944d089af0a6616b432287d11ef608b40b3802d13310396021805793be00a402b407790e2003a02bc15b02aa015c4cd89df0466042406480771f5206ac4ce407782aa056c4cf899b02b226640b38b2d15f62c4401e80e50d9e3dac0d5807680af277c15c89e11352015c5a1c15b02aa1fd486449a982b605547d881350192032c4d484af133e26944d785ad09d60bac17384e50c4619043e587d10ee23dec115829507e1277e0ac815b02aa26044ef89e18572016c80185030269277e0ad815502b2260427982ed05d60b842728153003a27440d589d31f520b4c10781f103d6273c2a6817521fe0c1c15e82b513be27540b381950e222cb43ef87a9053619945a189e10abe276a87fc15502b2274413989d516bf059c596829516bd400e02d9002a13b017484e50f785aa133c873814ca1d300bc13a89caa1cf03bc007507f83060942839c3d320fd272e15c83070426085401749bf84ee26fa4e4c15902ae27244e5861f139927ee0208a0b06160dd44fd4fcb86261a7a124c1e504910e261c481b29ec70c4c0088a5e8b8b101c839859b07d23d8c26485c50891034606880d5095204d24dfc4611f9526e64dc89bea1cb1274266830aa1c3046c1ed4e3f878e15848604e2b9a9e38fc20f8e2aa1af366431d8d9ca18f3e54243508f853e423a855c3d30b2542a62578134a13f17446a8509d895a04d2847c2670e69423608480f6a0ff087405a50738b360faa837c2d304220c1a82cc4690c2940be2cc85c70b8211a413f8618875b0eb481750578afe41362a48545057640d62538654a057127422d84c90615409600680d48b8b40cc2e25011826212c2800c2d504a53f9e8bd8fb306cd3f667a383770a160d9a7dcc4d30c6d3eb61908f4707d53e367dc83189ed3075c0ed8e649ebf23e445e852f11fd3d7614b8bfc9e1f010462b453b87ea14ea361c2c90d853c061e28f8c9d130c4434f476186261d82352c6830d4938b618890089beb05947bc4d399e8e0c822ebc67f0bad02661dd809899a7075c6734cbd83ae00ec7a04bbd8062403a5ccc0410f352d2610d8594968f191c3174ac9874619a43cd856b05f20c240f5411d8476047411d841b15912b0e0b28fa495830a5c716453b8eca1d2429d4a5789a217d2517c1651f991d7e1d2832c8dbf010c36f42898c8e152a090c28902421d7a469c23d209521961ab854885132194090828914951b2605d8c5285130a244328121001a006c3648acd11a628ba364c86502420a240068f791fb21b24517cfa514852196432803d052a04845608a4c945702ec62a46c987ea08a47b48a2e8d371664815412182420c3c5618512838708ec3c4900f1e0206c40bf41218242070c6db82890242070c8098dd9083a08fc14481c30d92375c2cc8dd9061e144c5cc878882432194004830f024211bc1b3838d14550486432841b0d350476090841b023a0f72432c1c3052a384414a82890386003443283f51f4a3a22432c01b10c90a261448a57206a291c0e18a570512376a567c45b0be1295e1448a57052e2b3a565c4d31345295e565841b00120c3c52b851295e3086c2c84acb8512070c542c2971b6d1cce05d8d3885132a14144873300363d7a1ecc41907b12a165238a848e671ccc542c28903860a5474648d387ea234c517c7490eca00245a4428985120a64517873300362932399c03d061e1cca517c30f145d1c86187801915091afe0a2808c8513070c14b8baf1c21070e1ea85e915962bc45a38173197a34ac00c801b002a2ef409c81db007a0c3c87087910d7e1a8c03b807d036608041de80a505121c840e14bbd977a17a466e4cbd9a56006c70c4b478bd22d1a5a7c219016d2d2e2698674968f0c3c5de8cc90f222d1c5dc4af1801a2bc45654b4780363642565c5e90ebd16be2fc85ae95770bdc800475f801a145c56790e10ebe2d2c5264a7987a20d52383c30f14f117a614a8707157605d406d8b471e1e0c3c595884f0bd232f255dc2951576)) (q (ReplayFast.packedGroup 6 0x5740af87c5140a01244d047c582c605740af804f009a263a3d2c41b0ec11ca602191448d2b10743b0457382c605740af8a3f13fa012c4cd41238272048c34a4559871a402a279c1d916990bae18787070a250b9e021808a82e305c45cb829b166905c614a8572800f090c0b88b2709e6001c0f9c00b0a2d001e121800706d2058c0ae830905f20d8c0f98af7075615648b8851683e7090c1738ae5000e0da41b1838d0f8a0bac0b88b2703e62c6c3948a350a2e166c4cb900a8e5301b41218ae505fe0c2417c81651626071458a81eb0376075c45e41f380da001c1b4824305ce2b941b1816302be0c2417c83a3164a15647ba8517162a07cc0ee885500961ffa2acc24302e22c9c279c59b0b321bda175c00706d2058c0af803100ca090c53d400784860b9c53d8243000e2c64279899e800f090c1738ae5133e06ec12182eb162a267c0038af70ab213ac58e455984860b9c57287c5060a0bfc18482f906263f2c34686b50e161acc5698051066a2c6c1a48e2d163e01cc87e42eb848605c459381650a2e166c39440078486058c0ae82eb0086022c0f38b25011a0e340e889a905ce2b943e280070d3e1e9438e8559225206cc2b68b23036a219400f42eb8486010c0b1815d13560bac59249ab8086058c0ae830905f2153488a47c58486005c58944eb817a13aa0b8c1710b4a1f124cfc243162505c60b885a5133d26a6121831105ca2c6a4d2c16302be3f8a0b8c24313562c5c0b0815f01b2101458e8b0f001a00241f78b13045226944d4816d02e206d400b8a0b15c926a60ae815f0dfe1d8c1ed90e1023e28024d2c243060a058c17c8161031200bc8b18b15030a16dc12a499f8a1a057c283816101b2103c05e89aa933327cc06f8abe932f090c5948983163926560c7816c93271abc346417d831a3edc0be498d82fe3d24193498b86221a7634e817a8e1f058c5b08add16de075c38744e5931613945ba498b831a06445b242438486007a387c097037626d22efc16302ba1c3a121c24305cf01040b1815f14160b9c032424384862cd42ef8b8508de05740b08aef13162dec09087210eca45bc1ee4989890a007a4c3cb0316e213fc0b1815d0a1e0c2417c8ba103e60ed40ee870e92ff0c447b84243803e090c2efc0bf02ba057c0b085de89d7057c0b0840501a5090e18282ff048602ec27545ed87ea44b22dbcf790ded158613885fd023304643e1424382c2057489e824300161ca2121c987049e25fc182816306120584121802f06920682121c987049e090c2b08987049e25fc37b859902ba143c18482f902c2404c07b81eb0bda007c31886470b2215ac1ab8fbe8ac3058c0ae830905f245b4045856103d9090e4c385b70dee0c1418482431f223e922dbc5b70a1e0c8c2868352930f16dc19180bb131125fe2db83230176262405d815d02c203d4127816102ba02ec07b841101ea08cc2db83230a1a143c1a8898712fd262628684ff02ba058484c47299f4a1bda2dbc5b702be058405d80d313560fbc111815d02c203d407b823308221ca22dbcb9f131205940af816113162e6c2f4909701a626ac2db851693170c140af82ff02c202ec4d58f8101a51bde27f86f6931302ec55e498782c605840178189203526160eb8f549307106c20f8ba6930327cc4f785cd13e925fe14a8b32904f2dcc781904a8fa3038407189d28e1f2acc4de807114891b86580829515f11b3e09c815d14da2972322c1d71511177e07b83df01a516b617f83091ff913ce00d86a889d708c44d544e5832606445ae440995de0a5457342ed85ce0c2417f81c485d70eac04642e785fe0c247ee42e188de007a116cff71e6a2dca0cac40908160c2a0a9c465206503be23283e8818b06141068186810f118423383e880ff0a6c14b8d9080ef116c253830a80bb0b5407c814a80af03e40a6405580aa01fc07482d500ba09dc02b802700ed015e02a807f01d209dc0ad815700ae0b540728087001e030c4c980bd167a05344ca84cf132e0f5c59f82951705021e02a807f01d20b5402e8277010e00b483f40c1841e07c2055c4f305da0b84272854f0af6436c332407f80aa015c370405d80aa015c370805505aa03a40a4405580ae05640ab815513820b5402e814900ae01740ab815902aa270416a882702b625fc077800f00fe270c10a8055133d01fe0ac815700ae01740ad897f07a202ac05a820f00fd02ae0ab815900ae209c0aa89c101de3e8203fc1ab138901760ab815900ae209c0ad897f02aa270403f90e702ae056402b815b12fe05544e08081138a01740d589c280bb055c0ac815b00ae25fc053805d05f608b202ec15702b2015c0aa89c105aa056c4bf80ab02a60c1c15d8255029a055c0ac81551382056c4bf8083138e02044e284cf09b645f44e689c90ad615545dd405780ae0b5402e80c1018a0024077814d029213dc26c813505f609440ca802f0302023a0cac05d00ae031416a80ef029a13dc09a82fb02920204015907e818b015c16a805d018a0ad40a98273060e0654055814f09ee04d20cac0c100ae0ad40ac815b05aa054c1398307130e272c36740c58182017402b84eb05da0bac173815902b60074322898102ea05944cc82bd134a03143e88989130a1b3c4c1898d0b5a021c0b390f7032a262c38786230bbd1f463e889a4818b26944c086450182) (ReplayFast.packedGroup 6 0x188c77e8e43038232ea31fc1bd1bd518ae250800b09560d922ebc1bb037a318a10ac02d1f2104c6024804b118901960988065095612bc327863e82630acc2ef800d1eee0c0c13e8a070389019615985df00ca11bc09890110bad04c61be837f0391019610a8065095a127c4314065856614542ef85c1001a002c19085d7026218ac032865701a5085615985150bbe17042d2800d00160494069821512c6127c7ca85d70c56019432bc5450a061404014852106a9175e32b81c8842b049433084f70bae3f5c29586e903922844353862b05ee08541058217093e204c47a895d1fbe01b4037814f1111198615980450392071418182170462193c1be85448caf151410b81c48c7f0724315c00b00ca3e1c03445df80161f322dbc8690a66216a2d6cc13187e08f461040558a32059402a8ad916b6064456b457383fa455a2acc46501b1028e10480a2800f02f420280068a230cb48c184cb02c5039e0bf8f5301cd143e05d908c8807166c20180068a1b116c22043299bce0a5c6dc4007800e0fa20bdc17b1e920ca2285c3c5079e29f2003c0071f590656003819480ef001c03b4507800e41ba282c0071fcd13fe00390e489fb001c81544f3800e3f62275c00723250e0e003838289cb001c3c1439d800e0e72224c0071425110e003873e86eb001c1ba4409800e2e62185c0070f350c2600390bc860f001c3304305800e454a180c0071e8d0bfe0038d3885f3001c5c742ef800e195a176c0070c7d0b8600383008523001c2884243800e142a0e5c0070a0905c60038fb282c7001c1854161800e0c1a0aec00707420e8c18584a702b9057e1bc832082bb15142a582172045048e1d28aec823b010c38b40918cfa0b2c7e9401f8f423c2c1c781db231a06cc2b69030800f0a441778007023a007c59d829102be058c7f181cb13120582003c29102be058c7f181cb023a007c1768007024626240b88ba71746106c204871d0ab20a440af81631fc62bd4021815d01222bb40e89129176105c608e81231312010c003829102be058c7f181cb05da05740b8898322aa402a0b8c01f13120a440af81631fc6072c0038b9f083a2e7c17682e10ec1048e00f829102be058c7f181cb0246090c00382ed09d605c2121c00705da0be2091c0070dc204e4148815f02c63f8c0e5811d0a1a090c27f801f08920bb40ae8ba315ea0c4409184eb1306269c025804914d216b45204171973e05c45bf42f9883e25fa172cf9b090a09660048366839700f4432416185da001c4c1897e803f058400f417186263ffa0b0c17109fe090c286811d090a11143e3829102c218ac19984ff0486143408e8485088a0b94148815f02c63f8c17c830504aa0cd417f850f0612164c2798f2d03e2072c0c381a704b2110c27e416182e213fc121850d023a121422287c705ca0be4182825505220cd428783090666164c279851702ca3e440f884fd06120c140cf8007088613940b080e301c23dba272c17709ca2b6a0b0c00702ba05844f280dd146d13f628683050c320be427f867b000e13f44fc8ab5157e2a442a8851b175113f628683050c320be427f867b02ba13f45228a6714c615442e68bb689fb14341828619000e058406f89991302278c28d8baa89e7001c0ae816109e627c44fb4443800e05740b084430d75096617c84ff023a19ec182824304b21434222800709fa076c2a88b0d160a10744fc44fd95e62d345bc87a5161113ce003815d02c227dc07180e113b5110e003815d02c21f42204c2ed0d3e3f2c1888b9e85df13ac37b411d852213ac08e42e7900e05dc3ff411d84860c1417c850704a20bb4003850d09fe143c18486f705de07b420483110646110c17386e1076a177c367838f174a2de408e8b8c85cf058c0ae82e685df090c18282ff06120be47bc82ef001613f41728ac8881310241728b7f052a2cea204c3090a0e0be40f682ff003e4594003829102be058c7f182ed08121b843e28987066a16dc0e285730e1e04e459984f30fd23d024c3c243060a0be4128800716fe45844c347c58a0e1b84148815f02c63f8c20482ff003e0c241ab83790396177c3d2829516dd1e9618482f903da001c0b1815d02be04e40eb899d13fe012451d45df86120be40f68243060a09440038af916662cd4279823b0bbd141e14881650a0d0f861f0832085db0a444d282ec8a0f13ac2db42ed85da005c20442ed965e0a545b0429185220bb428684ff0a1e141c3d289fb07151e9614883810f4a263c4f687c4931f1f1400d801915d51e9601e87a510cb00dc57347c596720a545bd47a580820a441c091068d27075c3498b728d77292406e89e88d230c4c807429185222dec14882951671048e091800685231a4400c801b05222baa348c00705fe0c243e280450f4a1a4409c81c50ae51a460b889890f4a1f14019830505fe0c2417c8b410d220b844324691861e00cc00386910d76104420d8b3b0f8e0cb45a6838d03b62e1c354804d00f5219617c82ff060a0c243b08b408f4b1f140b88007060a0bfc18482f910ca2be402182e516c600dc5b68b3b08de1e945a0486590ca010c14a8b0090cb1f1401a8171061e2db41b1838d10ca2c141729009173d219614a886505ca2c02432c007052a219420d8b7e90cb0d9423787c5006a1d823e2c291081115ce3e2857282470b8409147c582c6))) (q (q (ReplayFast.packedGroup 6 0x19c06845ad82ca16b23e8c7d1180120265f7829917bd1fee0e390d503891fc63aa860f0c22003413f828501aa103453c47e980160d8a3e8c1651816063c61047c5822a34d23dec8a102ce22f23dcc8a701c222b23d2c7a51236037444347a581be038443e47558c1e18441418285005e0f443aa87a5081a0d3a042c0851dfd1e96024802f07a2058c005901f09a21e6e26483668f2b22dc4578ff110dd1e0e6ac8d630832356a3aac285001a3f6a39fc82b02ee20ba38bc8c300b62162387c28d098e0a5414b86f7827e3dcc33146e18d06081c39a46cf8982131c4ac46a18b5609ac2fe4685828a03f2330c2951bc918fe28a800d0c7d195e19b81628c9f145400687b88c9304340b1463f88c611741f4462b84e603522ffc00d02ca002c07b80fd0bbe09dc049825313b234b22efc00d02ca03dc85c80fc8b6f145400683e909920faa2dac18d0026262a29fc1bb002e16d2270c165003a00844528527034512c60b2852503450e1e00680f91296251441c891901c2427a02ec05d029d0dbe03f8e1f055b0a546d0420388fa0d92024c2030091019615d853f042e071a031c165041607b2027c1bb19050126024800d0bbe035a024c063009e19241b7829b009e127c024836f0c46080c43182ad00ca018c2d283870a5613821c3c045037e17fa1b7c065055a013c0df81bb06fa38f2024c2ad0406013c24f80650c5621a44b1811b009225ec31282e383763682024c62b0bbe2534027849f12c6003410185150d0a21a408d832907ae255403282ad0092207c02280630b82140c28084f70bc62cc433b82e3088a0bdc07a810901710ab6027837f02610196027849f0406018c2d2862b00ca237446888530c4606943de87d4809f080c31580650bbe140c00584b100d2152c02788c511ba214c156804b0ff60dbc29688d5043a195c2c8436f88fa0abe1578ea3053636f2157c297052a37b2156c0650c56013c46e820310a60ac4005806900c6169424481310c3a285a098c131193609be14a8c6882630a6c14b8c5a809f0194315854b0016080c03485df096204c4434892f009e09bc23e82ad05361a82156c5d718ad09be1c385fe82630194315854b0016080c034813104de04c4101800b00ca01a4370413186de080c42d84890c56018c2d2800b00ca01a42a582ad055e18740d287d50dd604c40df8fd4826317fc08a887f226e0e1c0988809010206ac4744387852a324a1b7c62b0406177c258847d0a6618ac101800b00ca01a42a5826f84de0a6c2ff42ad8a2a18c4156853304de1884435804f0b6d0ab6499862104de06fc350426f8b6e06ec71e4203895a128c005836480c7002c03184ad09460d92031c62b0a2a018c23e863480c70dbc10185df001a034c13e8231053a0bf4179862b00ca12240318f95070e0c841c2896311a219fc327881300920ab42db86eb0d421f54367406386de080c2ef800d01a609f4118829d05fa0bcc31580650a0213dc28a800b04de1a1424f896311a2251c330838300c61bdc444811506521aec86b863f07ea18ec6e546f78a06140427b814d029e020c08480eb065a0d42330c67f09ee12240b2864f1026012410082ad0dd61f5433086f7022a22240a6810901d2067c48e88af058209843ca46f798ba0fd4630464f82ae140c27b848902ca02e4084802704a20534457891d111207fc1608261022a293a137c065001601a4327826f0dc306fc35081bd052e31b2367c63b0cc11a860de8c788cc3190414b8c9684df193c032862b0a96002c034836f0bbe0034069827d04620a7417e85030912231446e88cd0a5a23547cb85910a32195c7ea86e70f7e0854290889d11b211542d3826e8caf231402587fb0e5202d2327c0650c56152c005806906de177c00680d304fa08c417e85030c9e23142db804b0ff600a405c464f80ca18ac2a5800b00d2177c1b7800d01a609f411882fd05e6140c27b85b70092013c40480b90bfe042408a814d10fd16de65c829719250dbe10185df001a034c13e8231053a0bf4179862b00ca002c429886310d2127c7ca867f00d2152c2db836e8bff175c6cc436f801a034c42d848902ca085442881ff0bfe21340aa82c50c9e042401482510fe221641df804d04c20dbc3aa86a08c9f2134281850102ca02e41a887f1091a01340f58c4d00de21522ffc5030a0213dc0a6814f021245241a842038a06140427b800b08de40a400685df01a609f4118846f0a2a18ac31a84b105fa0bcc03284f7040617fc32788cd129a046c31186ba8c9f140413e86170a2a18ac23786350bbe00341f580650c9e237408d83290d760f5c31289550bc625ea327c5150c5611bc31a85df0a2a003423783eb0236195c311832907ea0ddc6e845ff801a11bc28a863507d6034c0b2885310d2217c31186bb023e21340a6810901d6067c430885107ae39a471a818d1875080e00685df01a609f4118862b0c9e080c43388690b4e217a101c5df0c5614542378635001a0fac14e82fd05e6019428184f702ae046c7f786e70dd61efc33088dd12e6253434084550d7618944bd86770b960ca41eb89551662248c13282c105e217fc10185191f2e25aa35dcded037a3682330c6231bda36840de88cd0b4e2362327c5df08de145431586350962019428084f706ea193c32bc11b1bee0a5c6e0464f8a2a11bc31a885310d2) (ReplayFast.packedGroup 6 0x14840cc828504f21e9c024861302c61afc173860901220284068828304fe066c2bd848189c212045f6457b86061e9c173828504f209fc14180d1014202443098199033602dc02481630a32097417d8917123e0aa404087b8833701240b185190a2a003412e82fb06060bd41a4819b0aca134c3ca419b809205940f6873f055205dc47c8207077615ec0cd87110f5215f42958659038e3d7a2bdc17711ca00343de914303890aa6483891f11ce081c04c87af0f621bac389819b02ce230c0e2805f008a1c5c48a82a909323f520ccc519012202840b2827904ba0c0c17a867b122e148448f82070776066438887a90af602642a681ed11cd19ee17387a70092184c0b1860901220344005827f04f20a14181867b06921e6c41f485391da24e42a889408f2b13343ca483f8092058c41f847f10a301240068ac4907f012428a800d0f2b0fb456246bf801a03d426a80f88cf700340b280b718161fc45f1814501e90b9e3d380490c26058c3048091014203440b2800b050609fc13c8285005e0b9c6058305120e1e543f88eff0d7e2f8a173c7a70092184c0b1800b05ce22dc04644e182ca1fc41208c2685cf028413c8eff05ce09e40508eff050a0a0c270802f0f4e012430981630122034413f85210e7e15a433d88f902ee247a39fc91702ee23b233dc67b120e239c2a988508cf700343ca817710a2153c48184d309b603e43d288af10e9138639f883481231e9c05080d100920a0c13c8285003a214c0b1809109c220d441b87ef10be148441f88131dfe1cfc33d481382ca002c18182f5011e02340f684db0ac919ee0b28eff0ad219ec2a9807319e513863d3804910a6058c04884e1003a0284068800d02ca09e41428021100e202c42f86090a42205c40984d309aa1fdc2b2882301ea1fd477f854f01ba19ec0bb8d5e902700844038515001a0594005832d01f2203c07088130ba6208c26684db07da02343c18eff02ee19ea42fc61506a6211e21d832c81230c0c3d3801d016e024400588b70f7315b40b2800b06060bd404981ed10b61592048c3030f4e007405b80d101221ee20cbc21f1069024625983030f4e007405b806d09c20284068804902ca002c13c828504ba0bec17a851910be20d441b883f113a212433e82cb118a024c41481ed02aa15342bf8659038e211c41682ab02ce07fc04887350e221f6437781970cce09040a148c5801622de267836690bf182418187a7003a02dc27080a101a209e4142852110bd22760b2800b06060bd426d809310cf157c0f6485f8a2a00340b2891f0fee0cb407c895101c2204c2e9896f099a0fb43c1818d2115138600e87a701420344024827f04f20a14181883309c2200c05b846902c61ee428c885f0a42243242fc4b3121220cc483800d02ca0c0c17a856d040e0eec3fb80f91216038442f88e50ad205dc2a98d5e90bf01b40b281ed0102153443c857b05923f1c0a147f782ca002c18182f509a613542b281ed01251ee623486151e120d4a3cac8031212059400588e5011e05dc0398bd28cf720bc01087fe872b39ac0c98e06860b0c1460541018db20402182cc1504522ffa050c0d100920594141827f04f20a1418182f5114a217c3ca84690c2a1fdc45587b909f60e54050830503da19ec45088b90aaa2146603886718451ee614187f70f2a03442348615050a20ac13f88a504f2229c024800d0016058c290885101f222b43dc88130ba6216c45c4851916222ac41588a7001a059426984d51172159407a886f0a9e03746b58d5f047a204a3fbc46904fe0a0c45280d104f20a143fb479584fe0a0c452828501a209e430587950fef0f1442847958c1609fc14188a504f2229c068804905f61fdc1e88163113a19ac26684db0caa1e5244ec60b00921fdc1e8816304f21454005879b0be9219e1148c408fef0a0c305885f04fe22940688049001609e4142830305ea00bc44e85e310ce1fdc26a816307960d8a3fbc7f7005e22ac41588a7001a002c07a886f011a0374457c071179d2276415800d01f21ee4444cbe117ca08a45f5486791621fdc4558165001622e42b2854f03da22840478073135a339a42fc85f10c70f143d3c00b0eaf0f241b140a18a3220ac0ac88a70a9a160c458868307a21fdc10486c70f5602821cac519115613ec1db882b114e003417a80f9115a1ee425e88130ba622e433d854d0b0615a44588eff07a201b43fb86c70f4e1d5c1ca485f90a609fc14188a5050a20ac13c88a701a2012428a800d02ca058c428885f10c60cb407c88ad0f72204c2e988b9099a0fb43c1823d10cb359c20c8d6890c7214c068885f0c2a0a0c142827904fe229442888ab0092058c41588a7001a059426a84d301ea21bc45c80dd0a4222c42b2854f1b1235ac11e8d5e90bf0a1413c828301a209fc452885310a201240b1801d0c12217c21d835290bf01240b18515001617d442dc4cd06cd214602481630a2a05c452b885090a7003413f815290a320ac4538049001a058c0b884d909a222e407a87a5115a207e2e988139ade35441148d8c8fe308fc11d8c168c2305943f88be88b5b059430885ad0fe32f840c78be28c23059430786111a8e1d560c98d5c8c2306340c8823d1c6d183e501818d03263932068c7f10eaa183c308800d001609fc14282fb0606035420685b906aa0f241e78545038e)) (q (ReplayFast.packedGroup 6 0x2a3c00e8469154e09c422e8aa1089a3f5437186e70dd21c8c36c86a702063f7c0708aa5153214948a681a720462a5c0ba854d058607ec0ef4069857a0aec15b8a1902ae230414e82fd05e602944f3806909f21134234845d154e2a843408271040a007405c80b7008a3f5437386eb0dda1b643c98a3d0102020c54b8a9d058615cc25e82f1154a13d40fc83b9151e2a6c292853d2135081613886810dca3f1408a80450d8628f405c8081029a00ac54b80db151e0b0c0fc84e680d30adc15d88c1014a279c01682bd053a0bf40b180691ff602e4036801d00562a3c1368a1902921b9409584530dc62a8437781408293045408d8a3d099e2a8a034c02d02c60adc15d88c1014a279c0228069003a00ac0538a8f04da0aec15b829d057a28643d98a9f05e61b0c09686e30dce1bbc3b886d9040a28f426a81491542036c2298104840b12cc15d82b7058a04fc06f8717154101a60168163056e0aec46080a505fa01a405b4141896613542648a3d0ee604a6162814080d300fc25982bb056e0af417d80d900d23e7c78483af0df62a741968aa70252135451e40a585f60bf401481130172441405b402d857a0aec15b8a1905f60a7425584a709422a8c08d812b0dd21a9c01680d900520292016ca19153626dc02583bf01b200b4052c1130176035a016c01d005a02941028a8e8ae30aec15b83bb02522a7415e8a190932124454d835715450eee15d82b7057a286427d8509077612642488a9b05222a8a1ddc2bb056e0af450c8115053a15c41db8503058a0454340815702821bc47b0873d08a22a8412183d1153a01c44db412985760adc16282bd1432045414e82fd07762a8409487130dc61bbc3b8814100da01c44db80b7003a1c5c54f87ad0052279a38bc2bb056e0af450c811509fa01dc55184d308ef2aa431284768e270adc15d82bd14321bc608a829d02551a8629e859087770aec15b82c5057a286408a868102ae0a7417e84510e261bc43778f61025204b439d8045077a0eec1dc89b7154a2a6c35080b882530adc15d82bd1432125454f846305760adc15e8a1909222a8c244812902c51c4e0a0813f00da01c406f89b713ce00a405b412985760adc16282bd1432045414e82fd099213345508aa908a2173438986670fba1f8c7b086f5028201b403889b7016a0114094471385760adc15e8a19022a1a040ab829d05fa15342a78aa50b2214f454d849907722ed2388c5cd0cc51bee2dc86168d87045408d8a3d1546133c0a746a1895614f484d83490715175e2eb8c57037e366233dc4550d411856142846d1ed9184e074860b89b60532304c4a50bc70f240b1457d88da0a1430b457b8ba6198a1e0c3df090d0b7e2f1845f09a60b7a051c3c1014513862708e29037e31c2270c1bd0376329a182cff505cf037c08242a99ed233ba153c57f0ac9072e57681cb230d0a0e1fe81628337064c37d902683330dec176419786223ef484940d1802a00645e140a1a2f610e41d083e701231f34275408584fe09e4142800d0a2a03440508091032e13ec27c84cb09b2135c26886bf07da17d430a8199010a14840cd40858a2a17d404287a51052038c41d4085810a0a0c01088331092207c41d42839046203c40f8802810b00740248303010a02dc1ce8283031a05dc6a889030ba623c2141c1650f06351c6aa8d610452242a0cdc01d0a2a17d40248165060620d4493891b123e1e940108807010a02dc5b488e7073a15443c1818d1a9d06660cb84f901a209e404884d70a2a13442fa8615001a132c1f682850d7e136413f8199069221420ccc1650332120418289b917c5066641a89070f4a22220cbc091009205662348101878a058a048c0a1009200340b28279050a1e9c0488199033604043e8815902c6182c22f87f101f218420acc19902021e9c06884f910bd04060cd819901221e9c05080d100920a0c13f8279050a0bec181802f08d241640b185cb09660aa42c9854d0ce615ac77f808100da029c0e284e1020220dc4a088c9110219f415381ff0d85040612e8101032e056406e82e6832f212441688290cfa0b2c33382a703fe05547c2410180da01240b186bf09660974080882d032e059c6a4410182b20404173c89910e219f416582e682030b240a181010de513864198909122221e4165866701ba3df2154c6bf02ca0bec18182f50af615f40f680b5055220cc484890d11ca154c0bb8d5f01ba038443c84d512150aa60b2857b03da0aa4270860902ee076c675822919e9182602488f90f7a23b42a781c700be240c2a2866b0ca913860b284e1043e37ea270c00b02ee1cfc47c854f10b6240a154c2a91c0e386411d8d4e85530aa40c78efb04523a62154c2a91cdd066e0cc80910f4e0284068804902ca0a0c13f8279050a0c0c17a8835120e245c0ac819b060a00bc234905902c6138448f857b03da239c2a98e6f1c0e0aa61148e5083370a1413c883502b2245c13f8907033202443d380a101a201240b2828304ba0bec18182f5033600bc234905902c6138448f857b03da239c154818f0afa154c669457d86060bd40b2857b03da145400587f70126136c2fa457b8ce61592270c5cb122e097417d83030b261534339856b124e3bfc040867d014e21f40e282d111860b9e33382a703fe3e120cdc27f03321e9c0688049001a054c42f81628333) (ReplayFast.packedGroup 6 0xa54646473f86f23e6239ec04306151cee3a390168e4b0c841e281948c7b1acc31e428f89f60a3a1c8c20d05a60e42391d0eb1e06137a38bc03b1e51186e1d08397032a16ee1778320803f0e3c0188379003e43ea2d8c03114e1100e0468a21011d0c5e004840280a71acc78d8053062e04948bc45598ed61b52257c48706bd036606c81cf856e16ea06cc0d9010a00340a9804b01ae073c257428f874e433a0e7c04902c6021430c81cf074e002c147853d06c512be00680d7057a002c2c9858f0a7a285485442cd9222242443c88e503f70b340fd41cf857a0124005866b0ce6073c2c9853d142a04d2147d0cf0b1d0a1633e9090824f11b4142861881b303647bc85b081b316c409385170b2e0a3c06c82fb057a156430d40d9851e049c32a84a7095e03622d8c5170b624162389c67d058e448c84745bb84fe16ec118471185a2198a378c36309060562376c48305211bae1b881628dd3132c26780928dcf16645a346e586be13f419646e38086110a363c4310d8710040b146998b36001a345c3c507a20232341c2411fc9182e1cd83628c031684003417d802605f22f0ca7d0ad608445ab443f887e1f1a0f2c1e516fa0b5c0c345dd82ca3d9a2c3c20b0ff515ee021912a8aeb10dc1f6857387d20cb48c184cb093a13aa224c041089115c6234861689ff010422144f588ca2b3a274c2f305fa07aa273c0090395138e114801703761c9226fc1d921a51376139825305e608c2263c23d20ed13163348a7d219e161c84d44c39412008a25ec0970d1512e625680d2896f00bc1e8834e8943283c06a44918ad203cc2b2447785fa0c0c1184475831a3e32225c71f0e8e0c948988318882b389c1148ed687d7430c06943c1865a460c0b843bb890a0faa1dcc313006a004434c42df8b364422161c2dd0c150b0625f8710853b12fc2bd426d8dde04fa12ac21b04ea0582102c67f058a42b20fdc4c700ea15547bf41df8502067a0d3c2c9098a050a0a4c2f305fa07c20a0cfa304160bcc0f8412f841e02d2079c2db0ced03ae200832081c315148c0854881870bdc33b40b7865e10041fe816308621f1a052c1f30615027610d85252045026e15e909c809716e430d402d85760adc01680e1013600b415b82bb11820af450c82fb053a0bcc04e84e307920f141e78a9b153a2a94025812f098612f425b82090dd22aa45508aa30d4e18a416f8fdf16622a9c0368a9904ca1b0c16087c8813b286404e8a9f092a0edc1e78aa50d061f3c02583c91535027654f85091182137c22a844f154e2a841e483c507a20f3c16f8a9b153a26dc5528aa9058e153c09786e30dd21f643d58f650d8e172c28c8618813700b415d82b701360f3c552409b805a0f2415d82b701362a8c016809d096e029204ec2bb056e0af450c809b15461a0c01684fb076e0bcc04e8aa7077628f424881571fde3d8439e845108b22a844f380eb0299027615d82b71536027455482bd1432026c55184910d0600b428483b70a06055c46082fb05e616e437d82df0c3617745508fef1ec21cf422989e70682030c1f6840e813b0aec15b82bd1432026c551802d0a120bec16386250972027455386fb0b96198c81c87dc813b12e415d82b7057a2864341802d05f60a7417983bb147a12e431282c709220edc0ab8fef02823d84331873d0b96173c22c8a9913ce03a412a409b805a0af415d82b71432026c553809d0c3a18a455483c91536126405b8aa101e6130c05240f385760adc163802d057a286414e83bb147a050433185cb0b9e112c0798a9882831f747b0812f01c30f444db409d805a140c04e80e106e6194a070c2bb056e23042d9409d85760adc04d802d09f6140c15e8a191536126404e83c105760adc553802d09f623041798aa1016e180455440b788a21a0c01683b7057a0aec15b8a1902ae0b1c2e684bf1f56153c052c3c51539027615d856d005a140c2a48652813715b40168503057616e404d865306e6152204dc2fb005a142437d82bb056e23047bc402d856e0aec46082bd14320bec016848909ba13a424a849909222a7c54d8aa301362aa4163809d154e11942dc81630df6186c26585cb0a322a7405b8aa50a9e3d943f087ab0aea14ac05240b78a7a02967bc8990813b0aec15b82bd143200b42488aa3092a2a7c26e84890ae228f426784ea81370aec15b82bd143200b42488aa3092a2a7c23184fe8107181c0b140699cea0a5c75b402d857a0aec15b8a19053a00b403489b70106058c0a4812b1432058c0a484b30dc61f6437787710136027451e82c500e204fc54e824302e2132c5508aa915461894331841d08e9027625984cf09b611dc551409b8dc61dc437787d90dda28640a484b302ae05045508129147a133c26d84d915462aa454e867d058e189433183bd08ea105427a4083856e0aec03489b7005a0af450c829d05fa0bcc27c844d08d211742358aa71542279c138809b00da020c7e28107008a012c36d8a9b0d4e028c552853d1f2e0d141c5409b8d8604ac37386d902061e4c06d81511479020e15b82bb08d6279c2348aa704e21a0422e8aa1057a286422684f902ae0bec14e82fd05e601b4041804b0136027454d80a502563fbc08a8aa3147a053406d85e1097a0d5c54e40a58dce1bac7b086d905e21cf43c982c3097a28f454b80891539020e23589e70042))))) (q (q (q (ReplayFast.packedGroup 6 0x4a40b280ab0a2a003430e825701ee09dc1298637057e370c01e8115001a03dc0958e8b01b638740b28e550d9e082438887e30dea050c0eb85b50a1e309a104c00d01ee177c0b28e55120621ac0ec81d71d4e17fc683810d073e0c320eac03d0d2104a6006804b02ca04a411980fd052a3d0a095c46b056d04a628a800d02560fa402581d502520c4c33041d5852a367c00b801b18ce3cdc6e741298156012c0b2861d052a36c40948cbd03ae0acc6a185df120504a602581651b6202ac367800b0c3a335c09486f50fc61c4449382570bbe024c48183ab03b237c2095c0ab0d9e012c28a861d025618c4104892712361c443ef87e30fca1f643df86f50e1e1f440668907053e0b4433e8155052a456c036822504ba0a0477f901d03aa07ea112c0cd120e119c37d892108a209ac6cf82290bf9082628a863708de18c409583ef0156012c00681650c3a095c06d85df01ee09dc23382530df60afc14a86cf02aa0594159813f12b2240c4bb86f30dde1a0422887bf0ede108c1ed87650e56088414f826b0e6a17f40e982291c15077e1128227050904ae055804b001a08cc07e812b12b2038c126412b8d9e187438887dd1ec21c3c1f7816501ba038c11d883b1c1603344858229044e39cc203840d01962d1472e8861052a1d7424c812a81b30cb41d081628157221c30e88990096059406c825710fa0b2c14e87e50ba602ac441867d0a2a18c413387a51052033443c829f04be087c5c98e551c3a40740fb81b7031621c4437806503be009c44682090fe90ade024851084cf35bc126c2951a8503660558883113219f444384bf0096145400681650c3a036c2ef80fd01ee21d4119827708ce0b3c31886370df611bc44885cd08a20b043ef87e50f7e1dbc21180d91caa07640d58ea710e2055e032856681b305941ed87650e560884135829f0bfa2dac114901d03a6382a055d11f001a221c22788990cfa12fc02581650c3a0b1c05588910b9a0b043ee87df0fc63d843b387bf0db219ec43c80d901ee20a412b87a504e2040a06cc2b7009209f40648231109a16943238157054612543c08fd507f60edc022836b062a0e2c43f40ab91320034443804b02ca021406c85d3015621f206cc1cf10f2003428a83ef07d2221c02580d901fa21f410f8d6f1d2a1e9420d88291d16049c19f861481b30034042804b02ca02ae12b82530bbe03dc17982f710ea15f432381c7035621c204fc16507320e6c0f74099801a054a025cf8f0092002c02586f106c9012e025851506ae18da02ac52101b1012e28a86371f1e447c0e785150bea172c0b2800b0c3a012c15f82f305ee0934169856b012601544438899110221e443a84bf0cc615543f087ab013221bc0fc8713160e075c5bb4099810a05940d085190a4602644464055810a059402a85270341015636781550ad6073c02a89590fda250448888b912060a7c13381f900ea02ac84782f10dde1b2c0948143022a037c43588491f621854022801d013e00a441140ab82ca2bf457f8b0b02ce06c4783405582aa19f438887e30fb21bd402a80ab03f723944508589040e07fc47c8065117902ae03a855502520a546814055921222ac47681f9211d012e88f8f8f039e021428a85f50b96059430e80e501b6012c02a81550d9e02ac2bb867d05a21c443f187d90dea050c03685e103de1f3c16682bd02c207dc2c481fb211e22aa2c4d08f114115de488886b11720b1414f82bd04ce15dc0328507052515de4a0815502ca29f44b786e10dde050c036807503de240a055c055223e3e3c042861d015621ac15e816104260834149c8e1024b06ac48140ab8d9e14542fa808501ca036c2e5804902ca0b4438887e10fc61eac37a814300da3ea43e782bd02c2095428781f7043209fc0d185190c0619642958577102e01c449c40559f1e447c0e780850a2a17d42e5861d110e2264426888110f20b1c25f82bd0cc605843ec805510de084c1068871035621d202ac1f70cfa0b1c847815b00aa02ac3fa821d1119012e00685150bea3e3c04280e501ee036c88f81cf0b96187409281570b2619f42c484bf0ce2045416386630fb2035c23680850b72012c06682930a4221e4437888d040e423a338c61d0b96036c2c484bf065a0acc15182c70cc61f747b0850f0256126424a887f1f3e220a2c9c5150bea3e3c04280e5001a03dc2368899022a0b1415185150bea3e3c04280e501b6256426086ed126612648af4589910e0454159c6cf05a21bda13fc853045f43b42aa855312dd085e2cc86470d36170413f822f05661ef410b81610c8e166431888030cda19c42c9860d0b121eba2c9c5930a1218623f8c071034d1ef632385450b3217043f8860d0f7a0f240b188038c6a133431847f18c8e1fc481747fb85ba024a3fbc6470b3218c23f8c6470a8a16642e0860506e60df40b184830cd61b9a3e8c13708221e9407188348f9f21ac42a81fb10b91f2610b85928f7b127c3c247b9893e13240b147b388d20d3a3d8c41d0482246a2c0ccc7052a33aa144c38107d508be3c285990a2e012432386310b320a2432385470796170434d827f099a058c30686050f6219c42c0822f02c11ec655d85928f5f058c0248516823335143348d3e808f011c22c81188f5b06fc27847a9890a0d7a3cdc8f7102a0f340974795988a06fc672477398be) (q (ReplayFast.packedGroup 6 0x35546b382371a6a045443080ef01c61bbc39a81f7036e062c46788ad00c20ae40e381a10a461512077c16500da075c47882db226607ac107893500e2203a071c1651ade095c48d8887009214540068cc1034e24d47a2812902e203bc6b440c992aa0a940b282571236221c28a80dd107615f42d280e3034a25142e384930192190443087d5022a4472071c16504ae246c11d823f052a36c204cc16504ae246c443894f0132047c07140ab82ca095c48d805b110e012c09380ab0c52253c04c811f823e3d42055c5f702ca095c48d851512aa04ac48585c3043e16a4055412b92aa221c0b282571236037441d85f70a2a033409589450b8221842d381151ea23702093c5f700b6221c02580e30c52054c093812b0f8a2182093c9550bee1454093890a82a7059412b891b110e087c485812b10c20454032412b8a2a0ad47e0823081c7059412b891b110e253c04c811f00cb34cc11e8d4280b7221c16281550096145417a830305f60974042895301c620ec095890b04e609ec48d87a50be222b40ab815305460a841528861119e25540e2805b00ca00bc29485ac82af05940fc820711e2219c4a8415388b21a048ae412b81c620ec04289530d020c0c17a8887058a012c0b2829f0256095c13a85cb0cd222b40f688f103f213bc28c851b20462542095c22301c620ec04289530096145448d87a50be2087c04c862912aa049e2e1913481c702144a9804b0a2a059413b827d123617c4485821f013218a44aa85c30b5235b4055ce5304823aaa04cc88702ca253c08f8dc31a6a09046d1404b8a2a059402580e3024e02644ac80ab04ae246c2e789530256242c0e786308257059412b821f123502ae055809912b20b4409386cf0096145430e80db0bbe23c43188295035604fc46786f500ca1f8c4a885510cc9049648185cd11f90266071804b02ca049412b822703fe049c28a8631039e0264493821f12210266071804b02ca049412b822703fe145431b82010c62073c09380ab0d9e0554006861d05a2174c3f58907052a04ac0ab88c3035e054c2d285b907d2246404c90250c2a035c0ef86650a9a074a0efc44f0fba1f8c3b386f5027e107420f83f90e62389a0e9c165001607bc3458029061a02320a9c085001a054c30b4157810a0aec10581c70c8e15c2095c16504ae239c0d588c300ca159c48f81fd0aa2077c7154125824e038c05586cf0096145400681650c3a036c2ef80fd01ee09dc1298631057e0bcc17b812b0c8e071c0928293039e19f40aa8295027e1bbc37a87e30cca055c10a81fa82af15340d585550aa2232483188d4824b097c0ab85cd0249055e0d588fc82570594025800d01fa03dc13b825305ee0afc2ef80db024e038c05586cf02aa15f426e82850a1e067c0ab867d0b9a23f445a82950255055e0aa890312ee22e414a8681025707e4136908e824f038c05586cf02aa012c00681650c3a055c09384190256177c07e80f7046609dc12982f305ee08ac13384dd04d6143c0e942859222173448741d382ca392c709819f183e074c0c688b884d7003402580ab01c6055c093812b01fa059413384dd01ee09dc12982f30a2a055436785df04660bdc115861d07d20fbc28780070196067c1358dfb1b22074c08a886a84d70c440b2826b181a1d0c723426b82aa074c43588b9022a06345f941d38b9a23f445a890f03b2074c3894267809602ac0aa86cf01c6055c093812b0bbe003407b80fd046609dc0b2825305e60bdc11585150c62106432381c704be003413382df1d21099e00681bd05be384a12fc8e10b9a2362115c5150c621064188800d02ca1874236857d039e1bec32383e91d22071c7098e4b037a238445e88c103b2074c3898fe48257106420f8515001a059412b8d69044e0fa40ff8465010a0b7c30b412782ae038c055804b009205940958257024e0cb411381ff07420562113c5cd0ba2249a0ffc9770ba62482093c16504ae14540068d67044e10743e889271d0617341f48921019a049c2e2857c8257055c071804b0a2a00340b285df01fa03dc13b82530c6218dc17982f7025638440ff89030b9a23f42be86471d0a071c0de88bc83ff0594724804903b2075c7438cfb0ad60ecc1cf864882af038c0258515001a05940ff822b0bbe03dc47886310c6e04ac72481ab03b2233c0ab8e868457256428a800d02ca095c48d85cf044e254c100808508d23e0c31786fb067e073c5c8422782ca359c1208e48840311a415b41ff81562564071804b009214540068165044e07fc2ef80fd01ee23c413b82530c6218dc17982f70906058c0d588cf00ca071c0e2856712a243542a8839b214d07fe4ac82d10cfa0554024851502ca187412b891b0b9e254c04286190c2e099c41d8f6d034a07fc4858ff90c5e120c1a5816283ff085c2d285150446097c2e3864b053e08ac396873703ee071c467820103fe203c01388ac834b16942dc85bd01962554485886104be0aac39781a484cf03740068f9b032e35a2113c165044a095c48d85cf08d2254a112c00d0413043407b412980161a2a071c0ab00960034094820901fa35bc3d2822501c620ec23582270272341c024851500161a2c0b184830c6d089e02581291b85089602580ab0252082400680fd1ade246c3e88515001a18dc0958e8b08363a541f48dc3022a032c42c42098096) (ReplayFast.packedGroup 6 0x55c08cc1190256042a04dc2c30a2a053416a85f505b20bdc0a5804902c6002c201836301361a8413f8155024e055e14a8df0824f003408c8127021505560b28ea71ad63a4c3d88e5082a7245c4738555124d050e02381110dbe052a095c465039e0352094c6050941049e23280d2823f059480041198b9611b408c810a8223047c02340ad815a0bd443180470092047c0b18111029902b602382f5001a047c02b827310c601240568162823f145426784db0c6d04660b282d5216d042e08581ff12a5042e11389590b9e246a04cc16505b20262082c1bd18e5009e0b28219004e067a081c165042207b206ec00d021618ac07c40c9873e002c04783d30ad1026610681ec80e7026443a80730fe9026603a80710ffd011e0238099001645ea04cc0470132142427d82908133002c1e283628107006c0e1405b8f06016c731841b1ccd016e20e841f1cc1012e11e824110c9011e023804b0092002c2358102808f012c02480c9008e0cec1e0404781ba012c04c80c90106146402d80af001a03f4024861d024e011c31484cd02c611342318345069a041441a89211232248c13882a50926169c27641058a2a17040b2878302321204082811f12960e1c4a685d1031a16a42f68d74823f046423d83f5047a35d2082cd6d047a3632023c05b013202bc0b2804b0192020c00680fd024e1e0c06e85190092002c282836508c60d141a68369020a046408f83d7107a011c4b0411f929620e4023c5d104ca011a082c1650f06247448c902507ae088c6a58d73020a2f9a08ccd85047a35a2082c01b08e903be0b2800b01dd037602580c90092002c06e810382c6133428240ef83da07bc107808c81bb021400684650c1a1282041c0490a2a19ac04185f081930264006804b00921454064808501ba19ac0b1860509ea128206ec0851f05032602d8099015e003407e851502ca17c406480dd0346229c43788b510560b2422885d104ca2fb46b18d5101de1b5408140ef89821bbc3b58143084a00ec0eb85b481bb145404c85f100b602bc06e8515013217c400680fd00b602bc08c8d871ade032408f801d0096049c0948d851afe104c20b80ef114e21bc415823502560b9a077c417082600740b2802b01de08d40a988911052041436e87c30bfa1694114815510f1054e11a84170826054c28f884310361e5c173871f0daa0c9437787f082a708d411c816502560b9c3f781530de61efc2fe85a5045220cc0aac27b08ee06820a9c143229e01c44179133106d04ae11c86d50dde0a5409f40ef90fa20d449080ef04e20c1208cc01d0192145404c85f100b602bc00680fd0096049c094811910c904a6024833d0781049e00690690c7e0b8208fc01d0a2a17c402d80af001a03f40258d511a92046611e887d106a248445384c108a609c417386d50dde00ac077c87d02ca002c403914f11ce0b6c899820d011a07aa064c515013217c402d80af001a03f4025800b0312032401780dd01de35446a48d4d047a248428d891f043a408c2ae855f11ce024c0eb8cbe81df003407e80af019214542f8818f1b0e046419e863f01de35ea08cc0c90312012428a83c1096e35ec00380ef8832360206ec00d013203f402d804b0092059406e83c102c61e0c266906881bb059419e863f0f0503260b2861101ba0322057c7d10f4a20a204cc04b009200340b2809904e609dc07b82570cd602bc0b140dd831a1d52066c87501be20ba064c1650c22351c0c88d4c815f0034056c46301a9026602582d7009200340b2825104a603dc335864880b7012c024800d02ca016c07e80f705ae09dc129866b013208940b140998096003402d80fd02ca0b5c07b827704a619a404c82d702ca094c2f280c911e2002c057819f115a02c481180ad0d160372058c3cf0a5102be47880b1019a22b405780dd0b1a14a206ec16501ba075c0ed839481bb059406e81910326336a057c00b015e022a071c1d703b639aa06ec16519c6063467840cd85fa23c4443800b04aa08641098951101e022c46783c900de24a42a480670a62013462640b191e2460c119888702ca002c05881890432203c045806f17a6406c5eb40b191e202b42c6858b171502b6456895302ca2544294851b187a076460940ab815605940718cea815705940eb81db1ca10266287805b910e012c0248515001a059402d80990cd619b433480e5123617c405580dd107611b430a83c102c602b411d821f052a242c0e780cd0c6a0fa42378da9145a369a056c165001603bc72880b103da23c40ed8ceb015a022a058c1651ca2002c05880c9011623c40ed8cea81df221c06e883b02ca002c07781ed11e205dc0eb81d9115a3fa468140ef801602c406488f10116075c071c1d91a0503260b2800b0d1607ba055c05b0096026433680e5123619a444382c502ca02ac6a48d551ad6076447881ed00c608341078211119e22b44078951037a06e4130818f0d4902ae14a85150132016c025866d01ca17c448d821f1216073c4aa82a50cfe19a444382c502aa059430e8d33046a02ac43081190936076447881ed03ee293a055c155056a08c40b080cf0b4a07dc4a284930409026602581650c3a095c48d80ab12a6026431480c901c60a5403240e38c3a02ac4a9804b013218a40648955054a19fc100846f02ca095c48d805b110e0b140aa8d6f1a92))) (q (q (ReplayFast.packedGroup 6 0xb2c35a402582da061c01282cd99f20aee14a8cca804b00942eb8da518ba3d8c5fa40258626009414a8c1a804b004c012868d031a1acc72c87ad18f90a9e06886a882130e8c19f84090f8e0c2422e83c9066a0b240fe82a702c60df425684c501a6042422242a789ee0eb4269838b0a7a18ca099c3a3054e0bcc17e82bb01aa035c23582bd02660b3418483c90c6619bc0b142cf865a10f42f142cd874611ac39e835f0906058c1e785690aca07ac3168f7485770bec1d1846308921f1c15f82c90f520d7c372849d065e142c2078f8305750b2618f82c8854f0a9c1d182cd065e0c7c37242cd854e0e8c23184490f8e0b243d4835f093a08ac20742cb837e06f463742c988c60f2418481ed094a10c4269838b0dce103a15fc3a30666029419b86e5094a0e2a153c3a301aa035c2358449026a3ec4256835e82db0744319855f0a5206240b68dcb052a39ea0b6c1bd208205b2052c3a30d0e0a9c2bf8123057e03cc05286270a8a0dcc1be82c18676058a15fc3a3054e0c2c3e3800b15c5048e0d287c680a33b6415f8eeb00a20ccc7614051857e3bac09183a300a1048e18781231cd206ec01b8f071df10afe0918e690376005c01b86450af2349c37e873d1e163cc477c4051824639a40dd8045067e30ec028818d1fee3bcc39186ff1df21adc36f857f0d0e349c070836909e1048e09182bf1d85048e02281231a4e06ec00b8335066630ec77580972042064c26142bf808a0b02091c12305823b0a028c03700a21c7438a8f23204e3bac16582bf05910b2e02887151e46409c775871d006e0db4164cec306660b22028c0450a5607240dd803703660744028836d059a3b0c1888ed902460c4476c80451a4e025c0fd87fd1df241cc1d1856880a300dc0dd81b303a2014437f82ca80a300dc0dd81b303a2011429581c9002e1adc02884f1012a349c16782cb83760b2a167c0370366074437e878f0a7215b416783ab0ad10b3e37e878f0a723c8c02180370366074477c8f310aa239a40c3808f01160b5480a88e30f0d0b3601b907d037600dc0d981d1059706e47d78fe11cd10b261008ed8858f076478284de85830c3c65a8791033706ec01b87010d4629aa091c73d02463be41998ef3066a3bac0cd8c3a84f309e42b842bf8e3a1d1c88942bb8b32192c2e142b98e9e287a15bc0430e5204741d5849f0126051424340e78272075c073415582aa3a920b6c1bd02d90ad623083ea8567063c4c242ab966243cc19642a5883228ca151c0471ef10a8600d830f177109d623087b8833f09d40cf429f87021ca214ec03b03ae1a7211bcc051c02064428c81a31c6213ec295856f0b1e0a7c14e82a1046e38ca14fc51909f213ec1a94237832222cc14f8d4b0e0a08dc83b84c719c208cc56a8684854306447848ce1046e1c0c3be905a853f22cc341429d916613442698a93152a15547aa429380123cdc88587cd08c60a161d4816284f70cc4004884705de058c7ca836084e707345ab4271830a0624892426d86f61ca2135c3a702c500964c9802484cf004c00b8bc484cb0a0489c42618272223a09ec1d90279097e05e8de284ab0c4c3c84239817a3ab211bc19121dd05de11b817719d908de0eb81db1cb507fe23c816280d7180c0ff85f105ae01aa115c0471f49089e26c805c844b0b548664219989606ec6704055879e01520cfc20d0302067a109c0370a7d028605f80a0841f00ec5c3420586262d4a032c20500c9081e00a86a8840b036c7a84201862243720ffc5971eb107f62d083ba83f700ec82a41f988ca1bea068c01b01a1048e021812283ef006c18d41ed88c618220efc3d100562d3a097c7910d46415203ac8cb10e601c403a87fd025e22fa0e9d1470305071e1e880b2838b002434590b4837307047fb41b78f2a06ec0de8c4c83571344269856a815b1a2c0b1407388ba058a023c073008e11740248243001602b20d2c4d109a615920c5c165041a067c17a81ec82ef0764687415788ba0f440b14073808e14540394155852a37ba0a1c049048504a62158162824f0dcc0b1407389923ee2037c0731102202c03788ec8223232446a854f11c102b63ab81628137059416c81ec808f01240068165008e218c056811102c6026c2368465024e0b5409482528137026c056804705d2047c0a1412781360444023800d00ba03e409341438136218c024811102c6011c006846b158e0174093c3ab02330b0c4eb814c81d3193c0b1409b8222218c024816301d20554231804705ba1454056811110c601240b1809b0232003409385f10c26172c06d844d094216942e086290ac225844a5848b12a612d41eb814282ab011c16e8515015a0444431804902c6026c08c800d024e17c430985cb01b6113441d8463094220e42d285c10c5220f425a83d70916050e21183f70ece1db2093c2dd08da179402b40e9808e02b408888630092058c04d81190a2a00342fa8f8f01d211940944119801a047c55c409b90c601240888163008e145400681650586053431882d505b217d40a18f9b024e046404d8e951caa3a2c6b781d9083623c204dc04710c6012408881630a2a0b0c318814d05aa18dc0a1800d1f3611bc04d8119071a17d414a8d431bb22ecc6f2412b852a319a08cc2c3001a0462093c00d1f36145402382c30222053416a85f50c62218c024816302aa) (ReplayFast.packedGroup 6 0xcd40e3831f057e0ba44a4881912be24ec447845502b6122c1de80710ef61d641c942bf86263b9c68f8cab1866025c15f42e985ae0ba42b785f91ddd0ba677a85f91dc90b06115802d02da09f416080f306260b4419783330b1e25a422e816309a2134c26a843d127a25e4449854f1a42360c09c8de0825310ec09442d79de23bdc2b78ee885830cbc22f816308760ccc8a0427d8626011c187827d1ef23b0213ec02d0dbe0b5c2e58313061e0b046e4816d005a03cc68582e91ae62e2409c889308be1124858827c85d30b5c2e58313005a0c3c0b6843d085a11240b18c9d005a08ac187831302ae0ce419b8c2b2282025c40e42d786260c3c6e4822b1d7e05b401685f91d721b7c36b8d0b05ae35cc21e842d0cad0b5e07980db02722e2444285ab0b4e21ec840889685830cac01642bf901a16ac2d38805210220820b6c02d06260c3c15f85a102da39dc1878313210905b623e837702d900b601685a105ae18dc242802d86220c4c713802d05ae13dc280847d22fa1102016c311062603cc76982e9194a070411582d706120b04319802d22050c26188831309920c3c756804705fe3de428643058686058a174c31106260c3c756804122160dec101824285af134c151822d22a10b2e0f9840102021ea2160c3130622105474142bf808e145a153c31709e641b2122c403017242cc17b90a081c73b8c68f8cab1866038c25e40e78482039a0f9c3770dd503ce12280f30fee0a9a079c24501e61174269812703e61ea42d084850d120e5c03b863483e707cc15ac30f0626421a153c45d01e607cc1878313054e049c2189086854f0a9c0f5824501e60ad43d485a1090a0e5c03b862e856b11740f98245081e11f43268632854f09140f9830f06261a246e4830f06261a241654249861e3b3c7668d771a2a17e409c8892848b07cc084422d808e41aa0f9c0f302be0de419784fd02db0cac1af40f386260c440798dd301e60c44189830f1d5a0de40b6822d03e60d8a116c0f3061e0c441898ead06f207ac392422186f21c9486a416d81e60c44189845d061e3ab41bc81eb02da11020f5c4c909a20d7a0b6c311062603cc2ce814f85363b62099c0430c1503ce0798311061e41746e340f388ba0de407981ff06be1344075816281e70de428184fb06420f7c12180f282470c3c18983650af6342c75e81db0f35042618782de81e717541b3835f0012049c22d82b4818729fc1c790f0814b460c16040258e7a0e8c099802505a20b5c185843f065a10f42168409001600c407983cf02c60294061833f057e161429085170666042409180d106260a6c0a78cb918f231445e681bd20a6297c5378c88829f0c4c557412387460b5c20480a5087e03cc1748025065a10f41e780c30616175c19f873d02660b44839842d02c60afc2c285210016145c199810901a207242b68031029e05b46cc81231e1d05b60b68c4318b208b45e0416d824633445fc8dad012e06344d8414f8bae0f5412481850306053c11981d102da168c32885c9044606cc38a871b1e461c9c79d82211b21042619f8313021207ac5578c5c83d70cfc084831303d6092414d8ca31a2a3b241538e5e83d70cb421e83d5029e07ac12281610b4619446a040c38b2a030c86740a587460b5c196842d087a10fc07983cf02c604cc052837d06be1b94251815f1f120d5216bc409004a0c1418482df07461f1c1af837905ad0c26182802506120c3619a82de8613009416883d50f8e1324243849d094604cc06940ed8bd64362069c0d701da034a0d6cf550f0e06b437c4305860a00941d182d107aa1f1c3ed803108221d841d1846f06be0b441b4830506262d9a182c305004a0e8c16883d50f8e1f6c00d80191e1d0c1601283050536006414a8c9a860b0b441d183050f8e0d7c237841106264032182c03d0d890ba62928b4883c300641b681e082470db409142d18616009402080b705a20c8c17082e9196a0bc614b8c8e85d3014414d832885cf006c79f42e19c260a5c71a41238e8a0c62079c025074615a42b2812301e50b4616882e083d719dc0f5856a85a30e8c196842705a207fa170c02507460d7c1b4830f21960d9c020813085a313ec01283a3079e15a42b2832d086e03ca0ffc47f03fd0b2e14a8e7683570a6c6e440b78f8e1cf405b82cb05a20de468583a321aa32741b9845d024e06ac0d284d503a2150471081bb00ea084a168c0b7059600941d1835f0f8e1324257849d02be0b42165c02507461f1c22e84370862049c1af847905ce058a093c37d024d02de16582e1016e1f1c16b832085cf0f3c24842e1804a0b7e52d82dd85360a5c6da42cb804a0b2c3e382d105af0ccc17784d3051d0b2e01282cb05a3372414d8ec285970e8c1af80250f8e132486342c99de60a6c6ef402582660092153c1bf14bd09f60b1838b09920d7a0f0d0f9225105b60f0824502c104ce004830a804b011c1d1802506be120c23e87c708ba058c1e785650c5a145a084c109002e0044601410998de004c5e34025808e3e8401240ff807600f466240ed84fa044a012c025021204cc1d187c70592283425c83ea804b04241b481330746011c39e830b087e0cb421e842d059e102418483c900620b24177837d095a12ac7d280d304fa15c419680ed01fe10b41aa8fb504460a9c8438313004a300c7118c6f19be)) (q (ReplayFast.packedGroup 6 0x1534154414f80f203b20a5c1db1a2d04b61e9808e81db00142a6830f01da05dc0b2812d20d60b7a096c005061e0c4c0ed8d0a81db000c1878313062245240764005800a04b418790831cf904b61878313062202dc076cead005a0b7a002c0ed0006001419040758082072a002c313062201d4016800480eb101403a402d800600b4091cb6d00123e6a08dc40103fe058c1b281eb00120fb208bc36306ca0e640ff40ed81da03ee30d832c81db0cd40e8805103060ccc03c80fb022e0cac0798003061e0c4c05b830701da0d8208bc003065e0c5a07dc30f062602dc77240ed808603b203cc40500f1036604e832107fa100419780d880f3000c1904007894a0a0a001c003000e03ec03c82e5021103ee18780790626000c0038311065a3ab2076c3131dda32bc6908c371cca06fc0c8869280f3001c001832d00f1034e6908d270cba3492067c0cf052a0a6c74640cf9b6e0a5c6ed4079800e01e41bc837b014202f41ad812c819709641f3407b9ba60c4c188908880f30c441898005a112374a001c00706260c441ab807b00f202846e9800706ae01e4050800309ae13dc03d83130622001407d814e800b01ec189831100060ea4003835700f2028468b83590a863b4c1bd84d9074e0f0c1c68369000a0c4c1888ed51da60d24768913b025a15bc1308d78800b0c4c1888d17194a30bc0598005012e1fca050c40501a500161888313194a30bc0598005012e045c40a40798006136426b83a7096601ec1ab8007061e0c44758830f06220c4c75680bd1eb63ad403c8f9b0cba3ada03cc30f06220c4c75680bd07ce259c4ad889b00f221b408b8dc680f30c4c18880cf0196244c425826901be114c3c985590841000e03d8357000e0c3c189831100063ab4076812700f20282076c30f062201ec00183131d5a02f403d830f00060c4475783131d5a0d5c1e180071f363d6c1f683e71d6e3ad42cd84a51d66194c0b1863b08ca255c4ba85d10b9a2494076897c80f30c3c18883130471000e03d8357000e0da4189831106f60de40f9811b1da6329403c8ed11c4e048c1898311000607040c990210d9a1bfc2b786b71daa13c41d58d16825b0c4400784e103921f9a03cc34503e500160028003012e01e431e86b882470d1c617411b87fa034a050c3ff07cd01ee1ab807b000e0e840f680d280f702841d283a106260c3c05b835706d20bbc75e8d0b03b6048c823807b067a049c08d8eba80f70e8400382ef0246411c189830f016e3af41d28d0b03b602841ab83c3071a0014001903b232211a40968381193a02cc04b880100f620745d686b910321abc28d802282470c4c18780b70742001c1778ebd06b20e9468581db014218741ab83c3067e02948c8837f0956327405980970246200441089a30c3e2092096c30f06263af41b48ebb02360cec75c411b8c3a0e3428c8f930ade44ec3ce895f11f61e644d185350c3e25c2050c0a101c70e8417740a1874a0e84187835906ae001c07182b5014208b419d846908c63b141f2859f0b3637440a5824881f718cc15e81350baa440a071c00706ae0e841e18163094a0ad4069c0bd07cd001e00382be81730ac4247811b07e203ec096400786e2001c1998071062202e474682951bb502e61b8800706660c4414d8a8480eb0c4c1888074800f01c418983110172001c03ac3091db1001e1bb824308ba07cc26a84d306f602e418f805101e60c4421985b7054e416400383e3051e3f342c781c909c205b403a8d1881730c7c22e8335017210c421c80d302c502e622e80b9087607ca05cc45d00e203cc189837b03e60b4426980b919563bac7718ee91dca06fc32e82c0817302e4079831305a2163c1bd8051020a07240b640b988ba07cc26a831305a20dec19a836900a201c407980031f0643141818185039202e424680e3059208dc0de8a29113d014615f81a500a20ddc1214051857e01440d280eb04850ba622d86c2834b117402882bf054e0afc02882ff06e21ee40f983370ada0694079807106ee194c21a84d509a60274188836700860ba44be893f112e153c6be8d1b02723752174c0f300e20afc028809d05fe0dc43dc81f309a60cdc2b681a509aa0dec188832905d2250c2a8835511de3b7468e81410a5e01d2194c3391dc10ba615f8051013a03cc18882e90282138419443558c3e153c49b43399db618ec76f433781e601c415f82ff06ee194c02881f309a60dc43dc837b06d2027419b81a504361eea19bc00506222bc449d895f12da25c430f8edd19523b840df855507110bfe15f82ff00a10ba62a782e885ff0d7c1ef82fe863714b446b409d865e10c421381f30d8e0c82028c2bf060e01c41898311013a32d40288e34813b03cc0e48313020a0ce418d82bf05360c4c168809d0666235c19b856f1bbd0aa60ec82a8820b041465681bb1c5d04160df810486730c4c18d82d100e23be414d8de0866f0c4c6ee432980e2153c2a988e3159622fa18dc311062601c476c831306220c2218cc32f06c20c5e27e832086130a5c74142e98aa62412160c1c911c50afe038810881a712b405e80d282db235c46d851b113d01c6016822b01e60c4c168816d00e216842188437090a09f6838863680e305b4016831305a208ac079827d065e0ccc2c781290dbe0b0422e844902c612cc26484d109aa07ac34083130622) (ReplayFast.packedGroup 6 0x13ec196804b0422034e290834f06f21652025c05300160d8c03c84cf08fe0cb402680470a2a05942b281ef01de023417982d3213a161c2fa80d30a8e0abc025862112de14bc470404b801a03f40b28955124621a444a805b009604546e140d3810a00340e781f901ad01560018047016e002c1b1807b00a201340b2856b11da240c069862111fe098c02a81cf117a08bc47281671eaa394205bc0b300f6014c02680470092145400684cb06ae121c1f480b71206188447f80d308ca16e40b18991078e4132069c0b311e201ec02685150bde0494060c29b1b8502de023805309960124243809f01d102ce024824300a6002c059407b80a6002c03d814301670c041b1407b80a6012402384cd090e1454006800b07d201e41b1800b078a024203cc04700a60124243800d0a2a07b41f44053809a0a6c023807900a2002c1b28367009a01240b28da300e2234413189630c42259428284d70ac6014c47a83ab03ae332203cc00b06ca0d9c02680470092059402886250c460a6c6d1807100f2141426b856300a60eac66481d711fe098c45e4079808e25ec13188e080e3011c0dd81bd02621754157405380a6002c1b380470a2a003433a901515c20bd4232860508da1282029c00b22f60134023804902ca01e403886df061604a402940798006002c1b384111e2101c602380ce80a72d2c05581ef1206189447a4051808e0dba026c0471c3e013400b801b19363a040058198809b011c0268c9b00a23a8c02990d509961752029c04700a60144751804d1936012424385d480a7000c023804d1936014475190d5071a059472b8dc500a6342478f8d710baa11fc024807900e2058a03cc3c521a901c628a87c080a3011c0268c9b00a23a5c00180471c3e06f40b28e5700a6297c68440538c7e012400580ed06c60d9c23f837480a3000c0238e1f037a013464d8dc5007a059472b8a5f222e342461480a70006011c0b28e571c3e06f452f8d09007a002c7e5871d1e6206cc75481d10756023a026c0471b8a01447408003008e013401e81651cae387c88b8c2906923a7478b857880a3011c6e2805106d2000c0238e1f009a00f4006868d1e2a088c02940518006011c0b28e571c3e01346e2803d222e30a4024800b06ca0d8c26584870e0e011c02681651cae387c00586ff0e3a15e426f8e9d1d520d3408b404d8376387a016c12102e617a474840219a7a000e01683110626000c03d4005800a0ed48854005a18e011c0f94003800a1d7c0388043005a3c0400283a50086000c3af836100e200b427e832102450016084832f009a001418380b2800b01e4002805106590016026802102120c4c18780b7005a00140c281ef1002228c0608333022503061838108812f06a417a90be80f304241d08003065e0654190404d866a0422010c109060e042419a8079062600b40108c3b1a4e0cbc0028cb50166025c400804d0302037a026c109066a01e4189802d004230ec6938cb5012e0cbc05987f906663bac0c98e3480430134084807906260c3c05b802d01f60cbc18382ab016600840c0814901e6430419980d316aa0302069c31301a6206441287f905ae197477281931c6105260c082ab06260cb41998331175a431406080d31022207440c88250ff2146c2e68ee881830c4c0608c33117625c428d897881a70c4c0a580971a3e034c0a48ce082970c4c6598caf195631cc32e8149832622ea07dc313061e02dc0f78021804203ea089c1eb020a025c640819119550086026810900f20c4c18780b7005a00140288307166226fc45189051062030401081c71001030661b865d187101360848313061e02dc0168005009a03ec079830703de072406040fb81f60422082cc111866063c60240df82120cd419981a28183041445f404d86260c3c05b824b009a077c0608182809b04241988307048e093c12585cb00f20c4c18780b7005a00140018149009a01441c88335065a460c47588f31002044c1d0901502b60efc418815102c624142298877091212fc06f867d234901360018313030622a43fc81f10416227c02682f0829304241988307048e093c1258313061e02dc016818903060cd40a481f11eda141c10583330296053c2f380fa829f06940c48003062605b4422892d029e20720d2c18900060c4c2fb851b02da20644958841029f01347a5414b8626050614b8e8e82470c3c1898ec3061e0c4c0d54109821201e603c8003064200b415a4079800601e41b187cd072e0e84275407980e201e41ae832c80f3010400180710c3a0c4c18780b7005a0d7c1cb83a109d6122425384a90246052403c917f0a9501e618783131c7e01e40ca8eba82470014001831311d6240447988f710ae12d423982b10ee21f2c321852b0a6601e484a88be805b000c0168071024500b6001802c80f30014001814f0282052a016c02d01b20422034c35f073209aa016c02d061e0c4403c8068829f000c11b814f0a5e14cc495414f800624c4298896c829723ac480852d11f500160a7800481db0e6c142400581da000c002804305d900160d283110626052c00242378006237c18d88c683e70a4c78941c18086072a0d2c1d10382060c076800500060c4c78e81f30ebe06920f9c00301da3c740e881c103060014189832b034a010c18c41eb99de2f640c88d1e838303b402880fa834b)))) (q (q (q (ReplayFast.packedGroup 6 0x117c303846d0bbe018603d806e80bb015402380490a52157c02e402780aa014c0238049001601e401382110206026c169808d07a642ac0b1805d8676055c31f8065019d009e02a806101de0bdc17a805300f202cc060804b008e059414a829706de009c0d08de9031e017a013c04706de015403080ef05ea002c029808d00ba02cc060804b001a018c0c5802701ea029c0378131047606ec163406380a601240058529016a02b2030c05300f202cc02a80c10096011c16c809900c6044402f8295052e0dbc17186bb031e063409885491bd22ff41a6838280bf22c445c854f11550156029800b00e6017c049856900aa02cc03c827e80bf021c04f80cd00a6012c023805f00aa134426b83af10ea23c4481808f019d017e001804b050e011c1b78295010e027c066808b00a601b4024800b090e084c1b2807102620da445e837b00be018416f87ff10aa197c1f9911a810f014c02380a50762021c06740a5814a030204fc053009218fc076408b811601cc47c80c100a6011c04f80cf076202960ec80b2813f01cc04388f8811701cc029800b012615a449c8055016601e411740878182012c0398053008e012414a829706de07640d880b3173a03242b4856705be0e340b883471c5a004c5fe407380a6011c02480b70172058c069806f00e6021c32782b6810f021c039800b00a6024c069806f009202dc05c8163013e145400680790bde035c563408781a601bc0248053016e02e40b1809f0016037404580a50852021a06ec0530756014c069806f016e02e404f80730092058c0868049008e14545708163001a03e406bc11f08c60372039c053009202dc05c807281a7014c05c804701ae0e3406986df019d035e060804b0476036c029800b01260464161814d01660b540a940d38092014c05b80b902c6034c20d863f0199034e060804b0476012402980b70172058c36981370c7e0292060c04b052a034a052c053016e027c05c800b0126022c04380470092058c243845b08c2087400683ab06ca0a242c84087808e1454043855d15c219d2043c04902c6145400681650bde029404380f7018102be12b80ae814b14542f7804902c6014c023800d02ca02941d880cf00ca082412b40a58092011c243821d02c600340b290ab0b22029406780650baa095c145810f01ed02e60298049001613e402a80ed0125015602980550016035a04fc0530016027c05c805501af13641b340b980a602dc024846902c502de00583c70259027e04f80530092002c049808b043a42ac07680b5808e012428a800d02ca13e4232845f08da181c33a80a507d203dc067825700c9027e029800b013e014c0648047009214540068f2502c6119422f83e9090e047204fc3ab012501e6023800b0cf2268c3fd406b82ca095c28a82c305aa17bc042825080bb002c04982d301dd014e05c80b7013e014c0b2805d09b20e9c0f7806b00dd0176006809f00ba02dc03780af00f201ae035804b008e0a5405a40cd8096011c53940c184ae01bc057c7a5015e20ea05bc09f00a6003405b80b98286014a05bc22701ed02d606b80d2813f027c0298137019a03a41c680d3000600ec0eb8a76813f02d4029804902ca07bc04f83a708d6058a05ac0cd00a6012c02380490a2a003407480d301ae21d405a8087016e040205ac00300960a34023836f01a6002c06080b506ca01c447a88bd0976098c03088ff10aa0fc405c8775002e1aac65e813e81d30334025804701bf0a5c66c40d7852e075c66c40d38096011c0b28f56819b0a5402540b5899602d2060c0470092002c27d848722f502de28a800d1f39023e20d84190e1d014e005836706c6014c023851502ca1e9c13a80b5065a13e423f84cd099e033c0328277011e15ac059827f016e030429085ef04a60bdc83281cb0a1e0d42060c00b069e072c5c540b7811e15ac005836706c609d428a8165039a095c5ca85210bdd01960258515001a05942fa80fd00de01940258047083629ca05ac047009214540068487010e058a059c04b008e02ae14a82971be5023e0b281ef09d23bfc283856480f30594139406f80960a5402580471fe501ae06688f080a7012c02380490a2a00340b2800b06ce014c24387db099a133c19680f700d617d4037805b00cb246c14a806480df01ac023800b00a61f6c00683670092121c26780f7009601ec055406b808e002c02987db001a0d9c0248487099e03dc19684cd09f213ec1b1804b0a2a059412b81cd0bde2d5c04280d30ad6039413f82f300f201bc05a837b0f6601ac04740ab808e002c3ed832d06ce012424384cd09f213ec1b1804b0a2a059405581ef09d23bfc2b282110a0e034c2fa810b049902ae023856b0156076447680cf071e26ea055c04b008e0a5c6c5408f881e08c406a407b8f4a08ec05789ee80f3011c14b8d2e80a7002c1b3836308fe18fc148404b808e01240058053009607440598079015601ec1b185690ad60f2c26681630c9e121a03dc04b00f202ac0598053008e012400584cb06ae121c327811680f302cc0298049008e012c0e88055090e01e432780ec80f302cc0298049008e012c0e88055090e002c1b1808f079a03a202ac00b0dd101360de81bb1925012e029804d0a2a0594005807b016602dc1b18079099e015402585ef0bbe095c08580c08097002c1b1807909f2) (ReplayFast.packedGroup 6 0x49e021814682473a440dc8c1e804f12142d08b6d004e41ea07dc1cb1d4206e41a48c26803b058400e8169007a005c04786ff0af2048a00ec161175e020c0a880fb003a075c01e85b5052a2f1409385a105f1007600e82950c023a3a0a8c1610106075c05c815121fa3d3c0b382a302e70a5464c4151852a324207dc1d702a203ec64f4151803a05420b8c08f0dfd05b6241806882cf1d4c849416182c2059c0b4c295188d059e5d7816102ce05a430087d682d3005c0ea4167852a33e20b2c295191d05860b081d7007a020c2da80b906920a545e24161975e02e40adc2951915009e1b884a506f212140ad8009004d056e2428f9b1f720ba20acc16900a1054e1b4838d170242948054039883e00e20a4cd1f0af2312a091c29519fd020e0a4812302a6006c0948025060e020c14a8e7c8107020c0a8c2951cf1053e09080868247052401281230dbe054c00d8017002605640a78335177e2f2c0eb8150829f05d40a741598dbe0094199801700363124650814502af05a408a415383aa048a0a7c177029e054687e8f4f04a9053e64f80b91a1905361bd81330525052609f801b02920c1c82e414b837a04520a4c13f002e1dca0a3c121001d00ae015811c811b08a4046414583b200320a1c1bd0df2026a09fc03d010902e600b81bb017104de00d8a74824f3a3c647801d19f903960ec80e482333e6c08c8431084e049a09ac0bd088504be05e84fe825b13cc1f24125817a1b8a091c123045a4224092812986761122092c03d024a025208cc1fd1f361684242874d08620462091c22d21121b7c0914125811e027c00d801717920cd464e4123823e03cc3eb411f852a3a3a08cc27d094e18d201cc2410071045e0c780f6822b03f45b940a386d2028a010c23d004103260ec80c88227006c824411182062ff2087c1bb0e31043600b80848217066c032405f8452017a084c0ad00c9041e05e800e8207004c0424101a0ae0c8207ec6a300c903ee0c7800c8007000c0d640f98006437a07bc00321a103d60018aae81e7000c15940ef8006445a074c00305390396001903c81c3000c13840dd80061c1206bc003025d002e0058fd081a7000c79340cd8006084a064c0031e8103060058fcc817f000c42740b98006297a01cc003007102de0018a38816b000c10740b380062ada058c003230902be0019188815b000c5dc40a580061762051c0032175027e00190528137000c3c3409980061e2a04ac0030a25024e0018788811f000c34f408d80061a3a045c00b0b6502260058a34810f002c789400f8016003a042c003201d020e001818f215d02063e98f031e6101e6005807880f7002c797407999923c4c62d40738872115c05f857280e3063c031406f8ada1522035c00303850196001879080c7000c7f240618016145a02fc00311150176001808280b3000c8884057800608a44ee40558b3e15d2029c003177901460018f068097000c20c8fa68093002c7d0404780061e32015c48308fa00a61a38304804f16841c583fd0a0a18da011c4ad00b204d200ec1bb002e1912006c0031ea9002e060804b001a01bc11d805500a6002c044838d03a2011c024851502ca090c3a880cf075e0e741d8815908d62b7c057400d80aa014c0058089071a074406080470092003412180fd01ee08cc2358751073a033a005c02700a20304029804b008e002c00e818f031a018c0308349067e0b7c0678023046608ec03781450d7e00a404640238182014400d805503a2002c0bf844b0e150076013805500a6002c02b801d0f6e067c0a29006803b015c02a820d00ba009c0e880c100a601b402586bf00de08ec0bc88350e061df402f825d010a248422c801d00c2041c0ce802b0db6018c40386a70146147200ec05f0182012c02b8055041a017401386bf00de08ec0e881790e161ac40288053003a004c2588023012a204a02fc05100ae0154106805d004e1afc03780c1009608ec0e881790e121c9c39c8835008e05947c881a1003a0cfc29380cf12421c344c684510b7d0176140821480af009c060805300da012c00688ab00ae01742a6805f10de0b140328233047608f40d3806f0dea03f43f184d30cce22e2032c00b00a6009c02f808d012a015c02e87e909f2014402a81d10182011c024800d114e019403782cf019e26340be841100c200a407b406580aa074406080470a2a059406d825701ca05e469d8673010a1c2c06790610bdd017e06080530096051426a806f00d608ec453405d804e015405980ef0206136c02f40579156009c02a80c100a601b402582f305ea0bdc0f482d3028e0b6c05988a710de017c10f823b047a08d40d39023114a1bcc28c852104621efc45a85a50bf5009e028805503a20304029800b004e07a402e806321fa1c2439383630096012400683c903da058c235845d00ae419c06a40638096011c14a900480c3012c02382951eb9015e060804b001a015c07c806080bb01740c4800300aa07447aa80c080bb011c024800b00ba021405881630c7e121c1b3405d80aa014c01381e903c6074402380490016058402e80810232018c0b1858306820f2416f89b3026203840f082ae80c7015428a800d08d22b1c22e8529023e157c2f7405d80aa014c01381e9009200340b2800b011a0f440b1805d04a60944217820880bb0154060804b00ba)) (q (ReplayFast.packedGroup 6 0x560ae801b002a30020aece0f0026306a0acccf9002a2f520abc1570026005c5df415797a20044622415398320044644414f98f20044604414580423b3a07cc183031203e208cc025023104be1fe82ca82370ff408d412d86f24132076c00101d904161bc854a81d70ddc07540ff878a057206bc03b01ad03be602801118e503b60c7800281a300fc03d40b9800205640a240838036005c64e401d83ae007203eca1b01ee2efa017c74703ed009e05d8d74803b055c006400782ea06340824005845a0014013801d1b2d00160178125005e001401380071b920544630807d00d70dec88584f90e49001e003802f000a009c00d8043001e01ac5454007805e010c0028083090a16845b6836722f615ec1d480b91b6a001c09640b99b6e0e341b4874a810700140138db8805f00bc0978005004e020c66740a78bd20122041c027000a00bc6dc803b0106006c030808f0b3a1c2c4698de481070c1c6e4402f800a009c1168ccf01723182014c18d0026000c042402780520104076802f004e36540418d9306f6442c18e838d00f611bc5d98d308107048c014402781da00bc0148041004e051c6c9402f80520c1c0768029010603fc0a7807d01a200bc0898bf5031a05146e6829f1b9606f400180ee805f34dc20d80a701020e341d58a271b9a1d3c3a981d90f423d3c0bd8f4d0ab6413c0c482330cb6373c2f9802e81a3034404140ff810603b407f86df1b8d03fe014814f010700a402080ed0106006c0898ccb001634dc07f841b0eee41441518dce81ff371c19e8448810703b401481090246332a031cdc7004a3732015cdb7004a36fa014c0290086018c0768c570106364c0a980ff00222fc406081cb1496175c11d82c70056366a0a9c0ed00c6364207fc06301da03d462b408381da018c62b8037007100a603180ed18ae054c07f806301da33140b0801117e236440b2808306f20c8439f801f081600a40b68d9a82cb072c03d85d71a6208ec413416181da018c662803701fe3a243858d9111a60a8c6cf40ff80c603b407f86df1b2903fe0a9806301da365462b80ff010a004419a8bf08107020c6cc415380c603b46c98c5701fe0064348406382a6010c076807b02a2316c629823b00d601640b5806282a705440768c4318b60a8c0108c6682a300dc08640338066021205ac1bb016904f600b8c5c827300dc62140ed87aa0072068c04300f5009e1988448803b0a54002801d008603b47098027029e383c1bd910b063a0e3403d846f17663522013c0051c2603b400e804318da009c70780d1180203040e08e17037e04e426f802b1c3104e678582b9149903460028043006a00442ab82a501a104d653f81338ec61c7c20c875a81db007400286df1c210226008808480730064042401d803a001470983070246383a00ec0051c2600e400e800519ba31b4707808901a30a8c70e40bf86f21522044c4190106385c1bc9036810706fc08a40278e420a9470e8089004e386a01cc01d000a384c66e8c6d03ae1c8438387650e3a44a470b82a31c3a10641ec8f8b07de085c70d401d80720074002808319ba31b470780d1002202fa068c17501d2183c05fc3351801020e0028e10807300141758c6c804f0064390853a803b001400e8e110666383a00ec03d000a3844042833f01a1001614a801d008204d400e802700fa13e4002808301da006c00980bf007230ac619910b04da08841c68c37027a30d201cc087007204da076c0ed026604e4885838d007a38b209cceb9007a063c047898b0dfe07640b78ebd037a0a7c75d4133808202c453040ed81da00f403e834d183e0634047870b21d63a4c1368e7681db010405f803d040e44c471640bf80fa0d3460f407d808201f41b1836709060dd203ec041075203b41ba8202804f0a54013403980820dec18e8203090600a2013c005003a0c1c0138a7509fe39da013c0050106006c01380bd151a0a8c67e80391d29009e024801c800b0a5400e8083000a1de40418005003a01f4020807b004e006c0098c1b01020a8c1d58e7f017e39f2002c01d00fa0f54041832302720dec885826d063a04cc1d4800482730074020807b1aca048e090804880fb007403e80fb86f6039e885831d09061c9203ec01d010603ec01380e7004e006c09182a30d461b0401e8d130272075c03e8717071a435476341238082106c51940e78036106c0738cf8804f106c020802681f703ec00d811f8016359207dc04101620a94151800b1add02065118086804f02c4519401d82a2009c00e860102c900760138151003a010c041803d01f6072c03d81c9023e054c14a804d1922020464a411f82e60c8c1ea844702ea095c20c8295009a31541208aaa81f7020c00e8151004e010c1518173054a02c414a834904cd009e0a8801d0086020c00b803501f6048c0138035002e023c37f8579023d048e041801d02a203ec01a80170086009c02181cb006a005c04786ff06920a540914027804e155c3a9415b83b2033207dc151003a020c07d8017006a3f2c38e81bb09be1bfc2bc80430aae0a940e082951d36054c74c40fb802e00d40218557054a0a8c00b80351f961bfc021829501f5054e39483ab098905460a8815b003a05440b08083007a006c021815302c905860a8815b024e00720a9c4850b422db40a9836682a3020c00b803514e1) (ReplayFast.packedGroup 6 0x554012802b01060a546f040838056055402480831586012402f802b01c632c20aac155158601240d38187052a315c00c8d92830f0a543b48d9282ab2b0c012818702aa2d448414155804a05520c3c049030e063600d8017052a31720c3c05f00920a540718c648153004c084406b866a0c1c1158109030e02a4008806a830f004c01d829517f605dc5e04097812e061a0c2ccfd024233e2004c00903310246004832f09ca0e8404885ba81ff03fc37241718036005c645414d816a009e36f802681e305c48104081802e004c5e440578bb61e8c023402781e20a8c01380571d0628bc74a8e1300ca025438f8db9151a02ec01e809f092e02c460f838d002e02046474057945e064c0138a2f031a015c15180f080af053414a8b2b1516015c12f414da08603c2013ca2f0326009c5178121032239d40a681c11d0905360c281bd024239d40a68c8d002e00dc03281430d463f220c8c027030a28bc090800901e237d40c881351cfd0646523814d02a228aa052c3ef0149009e517802701e237d40c8822b026704cc032872b052a376481f8dd682670a54399402781e2064401380f109ce0a5404a80091bea04840998dce804f37d40ca81210012063c04a8133004d06560a6822b001206540c78295146106560de8009052a01940c786c90e02290c00b90448323007c82f4185803e384209dc1bb196d041608287c91e5903c60788a731b720a6c74b40f1945e03c409082de81e328bc0c2832f074a1d7c09d827b08ba03c20c2ca2f02420b7c0c2814d145d06160c28191032a054414d8c5a832b0a5c0c2ca2f02420b7c0c881c1032a326c7518017030906560a8826e832328bc0c8819383ce40641d5910d1e4a08920c8c01f019d062e0c58094831b007c71340f581ea32420c5c037013d061604c8f0b037a050c0c4818303a2434c09841699d3e308c74c8193028505961d28043066a0c1c122413b874a0cd418381c4825f02b43a4822b202e386a08dc10919b903ee0e9821b2045039e0c880e881a303646fe40c3849e287409d401f818602f4061801f02423cf2051cd53052e352200fc01f0145030e00f80490146030c068803918d9034600f80a30092030c042801900d5030e01e81a481530a545f840a39b260a547074067871e059200fc01f1c320a546cd401f803e019a047c3790b421a2408d84fb025d02261bc8f1c80d70a5462b406780ce01ac14a8d9880d7022403381a900d60d2404782a3060e024c04a80651e1a1a8c05180a90342010c0078295148e292a054c38f03b62c848948c76814731cc0cf8c04811f0d240478f3707de030c0b48a2f052a365c5418a4a811f023c0518a2f052a292c5238d968147068404a408f80ca1a8c14b81db225231e2035c08900ce01ac07d80930f3e023c021807b20f20a540c2408f80ca1a8c0478ce318ea06fc0fd408f8ade0674064406b81261e7c035804300f60a5c0c58e348113019c0d48601017a28bc0478089052e38f2047c40501d602f41a48163068a3cdc04783ea81131804049879f00d70a5c71c8ce90ade0672033c1a91c2e019c6368f37080a384c52380c31a92034466e406780ce0d2460080370111019e70a806b037e31b40ca8e1500d606fc636837b1c36019c0738e1e80d701ac20680a3064101ae2b78e1b035a387c3008e1301ae33740c68a2e80cf0dec0208e150ade0c8c0d68099036a1e84033819d19ba07d4054806b06a506b604d863b0a6d06a60d48dfb052e383430082a31c0206ae0cb8e0a803f072c021801f019233720d4c00502f60ab414b817a82c70d141a080eb02c607fc21a80a0834f0a546ce41a5806e315a0d1c38f164106866228bd1033f00dc100419d871e46320cac40d1e6d063e04a876308361d04528418d948e29320c5ca471aa506165238d308303101479b417d9bf605ee6c880051f85059651381650e9d05e66248177837604da0bac229185905be6da81211b71059e5328c46828b01940a186a303122a1a09bc0170d2e138a071c1bb01ad036600d801918d5034e63a81911785029611f80591f760292066c297052a3512062c1bf00a100ae01580b5817a030204ec0bd0091023e1328f6c80ef00ec047402b8056027406c80e306590156712801918f100ae012832300ee015405a8ea9053600aa05ac05500ee02d4684829b199102d602a807702e6015405a80d3018a033400d81dd016e00340c6818f17e60cfc6dd40cd87aa2b44024815b1915031606280cd003602dc0308dc2819b0f54066813702dd03360ee80490199034e723801b016e368a02ac07700aa05b2064c295198902ae14a8d9280ab01dc05580bd00a901862cf806080ab01dc02a816680e70a6c6634055852e02d403b805500360324069859f00e602dc6a240d3852a36cc0108df88193006c01d80c9016e36ca02ace5f00aa051205ac07701a602d40b9c07f1c3d02d605a8e7d017a01240858c94816b02f405a416f816e36d205ac049016a33e40858c46816b02d40ed80cd0536042c62d40cd819a322a05ace811936006c05a416d852e0ab20b5c2951ba105a614b8ce882cf0a5c08cc29519b1034e03b8297017a003c01882ad173a0b7a062c24101a501de05e85a1090a07f47cd84310c6a01dc1cb835f080e046204bc0c5012e06120b2c1db0d79058666e801b19f105766fe801718f9))) (q (q (ReplayFast.packedGroup 6 0x9ea013c02b005900860a680148007009c00a40018002000a006c015001a024466d400d8042003400a8e01000a00840068e35001a0084025400d80aa08ac0068015007601540338dff004a381c0ed805f011637f202fc0251c120ccc701806501360c1c351877f18d644a470282a30032057c705863907de16ba02ac00d002a017a006c067001a001401b400d800a003400a805500fe387c01d806f012d01567df8335066601541bd806100b10156047829700aa03a2047cc0901ce38e2006c0050019016602c8c0080ab183c6004039870a40b2006c16d001a386c01c8041011e011c7998e0f07ea11c46c84039807600e402a8690807300ec70783f5028e011c799847100723c3a006c09d060e0144012803b001a390471e80c518f10146012815f025a0ccc811801905fa40d2006c333007600340128e3b00a20a6c2eb400d866a019435181d72252034c006409d82da019c708409780aa0212047c1471c49019e0338021002a023c0028e00811f0054048808f035502460028066811f0a8c033408b93da048c068406782da022a030c297029d0086033860100c2022c00a8020811700540be408386f20402033c01506de00142d08dfd00ca41d46c784ff01b202ba010c05f00420a5c722405f82fa0a5c706404b8536365a00ccf2d079e041200ac0150096006411681728033012c00a801902e501660088c6c803300540258e1300320a8c0cb8e1c809700540b6822d0032005415182951b2e065c6cf40158032022c00a805f002e311c024800b017a020c67e401580be022c00a8171009601042ee404b80be006c04580151cee006402f801b011600540b8811f0082063a00ac015013a005402f80170c0204c200ac0150116017c00b8019060e04c41a383491922323c04c80951e161c7c3b18067192a08ac02c82a3192e324c64c87171fda012a033cc5b00ce068c62a8a2b01863262045c05f00360064045822d05be0234024837b07c228947f5408b80be022c0478297003605aa047c30700be022c046c0170261022e6fa805f00360064045818d0082023414a8dce811b04d4842408b80be005c00c808d0012022a046c049011704ac04982951e1a424c630405f80320234045810900be34ac664405f8116042402f808f052e349a047c12100920a540858c4280bf2b0c02f408b8212022c166408d8b621772041ca471981017e084805f0105022e1838109010a00f409c405986f20c841f78096802b01640458015060e099a045c059027e332401d8a710031016614a808b0026005c00c811300b22f047ae86012216294c5fb408b821204fc0458cd51586037a045c085035e023202ccbdf00162f0201bcac11c21006600c803700b205ca037c02b060e029c7124059852e00dc00c82ac806f00dc00c80ce809b11ac1a9403780b2013400c802b006e0c1c035c185009100de6238037021633e201bcc47002e009419980fb028a00dc680404d809a0164015833f00d602a460f406b80320164026833f00d60484024802501522f140718c2280d701ac19982dc80d70ccc74081210116012464d404d80b2023c026802b004a0c1c07d806b1cee3a4c0158049005a0e042a481b501ad01ae091830705b9013600c805914ca00940268c8b01c639f2026c02501f600dc026833500de099c01d80f100d5023e02c80190116326c1838e810056048c74b408b8376009406b8ea880b30a5c02c80190231016600c8a65052e0c3414a803b022100de1bc815f1e5a022c8264019806e01647088cdd011e00ac7098e0f024201246368019025d023e02c80371c220cd4600830718da004408d4059806e01640478e75003633ec05b8db6811f00dc02c808f06923074183818b1919023e02c803719f60244742808f06f201d47418c8d1b6e038c743873f06420fbc00b80b10eca025e1ed840b08de01a2048c1bd0a56035c74381e5054602640328f0b0e021c5c0e8818313d6002c0c49173191901be06b8c2280b308ac02c406b84ce03d202cc03700b200ac67e80251d26076c03280990d461e8438b81fb1d2206d40dd8c8f21aa0e041c6806f23190166012803700b23414048806b02c201ac3b48cf88123340415181bd1a0a026c78d8091067e0ccc0ac901719f102466838d031a0a33fc07d85f90ade038407c827905a607c41058ab080b3016401b806b012e0cfc00a80910076040c60d409780d603ec04b81210092006c04a80650e76066c64b40918076024204bce7d01c6035c64581b507021522035c32f06660de40af846301fd016601b803b00b20cfc199801500d6024604a873b013e3092035c0fd00d5016604c80651e160164150806b9cfa39ec0de81fa80b30cd41838267009a07ec0b44037806e016414a8ccc80b300dc82f822b00b237d401b813280b300dc82f822b006e012401d829518be05dc6eb4037806e00ac2f48091057600ac04885e9015600ac04885e900d6112419e803b1586009409480970466025402c809f02e901ae048802b0bd20a54032813d015900de03580bf158600ac6918049005633846258219006e04da05fc06b019201ac05f8ac3009205e4624803702a905e65a8810b189d05560bc8d10817f009419a8307066608ac0ab80fb012e08cc0aa81b5017e06da0aacfcf01070a5466a406b80d600ac0aa80831c4201241738a588107) (ReplayFast.packedGroup 6 0xe00480030025002600880170b02002400f8025002a06f404c8f0b03f6043464240178012017c00f40158076017c00a40098646002a001c003012a0a540048315003600b462c40038056002463d83150005002618a801b06da2cda001c01d000a000c004858114ca004e0348da480030014000800b0dbe035c00a400b802600cc00f8031002a00ec042801718f6002c5238d548067004414a8013002a00cc62c4031803a00a60148e4a803f007400f80031b4e0a54724402d801201dc2c0401d803a014401b801d007202d4002803f19b100ae0078027852e0112000c0011ca1005600a8580803b008400e8021045a0132003c053000d0076008801d001b004c006401d852e009c2c0803b052a043462c401b803a006c0064027824a003a00ec0090095003e6d982951cad001e003800e8027001c0604011800e0122004c087000f010c004800700ba04840358026801300ac035801d0022001c00480430026036c01682571c1600942738307065e39c42c78e6d190e0724027856f0166087c556402d805a0042015c00700d60074021805d0026081402a812100620a5c01585991cbd00c6003801100d60074021805d0026081402a823f083a00c418380570056011c2cc8f330dbe0f742c086250076054c0424031866a004200ec0070012017402183d500060072015c01300ba107402180a50d590046003806f00ba010c1ea80030061002601e82a300b200ac199800700d6017402183d50026036c02d806f181e398c6d3823f001231fc01a83b900221b4434a4059869200aa01ec03d00d6001c02182951b6500f614b804280570174003806b0056010a003c0dd0086004c11d817f03b2010c003806f00ba048402c803d0532371a02cc00700de0014021805d0242009403182991d95010e0008059008601ac72640598026017403580610666291c02c406180ba0f54000800300c1010e02e812100ce383c02e806d000201ac72484e7060e00947278c7b1ca206fc02f804280d701ac02e4067800201741ea800300de392402e83d50002000c030851901363c8c2738e4f066a019a037c05d00db291c009405d817a01b40018bdb00da0a54003806d0026372402e8d9680db000c0008e4a802702ec009402d8c3600b2009c06d002601bc30080cd00423552037c0031aaa0a54566406d800e004e009806d1a6d004e009806d852a2a340908d6500d6355c00282991aed01ae1ea800280d30a5472340679816409c72640619c96048472340598002392202acdaf052a394a028c0b50019013e0de804e809b395c022c29b1b45010e06b8580808308a4087403f852a000400a822d00e633da019c017006500f60028eb680730a5c0004031852a369a015c121004d00a614a8da8804f0a546d24023852a36b200ec2951b550006011801d00020484024802702f6059c00e4027803a049c000402382a205ea000c17b003a006c000802b004a3a4c0ad8c8f0092009c08490f519f90006000801f800a033a000c01d02f60004011801f00360c54084806a8047008c022806d00ca006c18a80b102de01e2011c04302a2051c6474001803a05ec00080311739000600e817b007200a4032809500362e7405880ed000206246dd8bf314aa11ac1a581ff004500e600e817b00ca006c0a880b118b500c601d803d1991008e38f8747064e0c940fb8411071a0fbc065401f803604240a88c46803b001c00282de8033438c3da8f2a802704845454007800a001c05a80070112001c0098019003a0dc478e401d81d61a6420280bd003a128406a83eb06062844020837b21450076015804c8033001c009800d005600640c080931e1a096c02a807e80330d0c050834703fd004e0038163020e0d04202834906420d1405e80eb060e07fc1f583e71eda283417d80231e41001e00f800700720de41908fbf209a004c00383791f7e01440e081cb006201d400f80830692006401f829700c1006600c829700b21a4200cc01914e200740ab40619d26039460f403f9df2056c65a40199dc2039461840138026006481182fd0ca9004e39f8379064200e4034846f07de070403a8f2b00de06ec10c80f31955001e157807d00ce007c003803f00260504775401380ca1c040a581bd022e01c44ca821f19fa004c647403f803e019c03e8007007e103479b809680ab0194380814b037a023c08b8071132a087c623403f829600fc02a8151002604c202ac0650e02052c0de8055011e045c4ca8c4f0452311a02ac00b148e024201fc08b0102004e060837b018e00fa003c07b000e01840a1801300aa02e41368c36806f00ec01b407d855e019c00f834900f9025e0a881308123330414b8cc2810305443b9407d812201ee0de814b00ca1c047fb8081148e01f4021807b10122f92048c1bd00ca1c047fb8c3b05362fda047cd29052e33fa045ccfb052e3472040cc1d052e30c203fce85052e3b72033c01f06660c1c02f833500cd01f65ee829717a901be04d81151e460522033c06700de286c07b8c4c80df0454079813a80cf026c79181bd02963fdc03e40618296050c0098bd8806f0074042401f80c20b84006804300f600dc00f811d08de28b40514061801a017e1d280c1066a0c1c02f81c509aa1d7a02fc04300f60cbc0b2405984ce016202ac08101dd00fe01f8b58809703640ae402d865e)) (q (ReplayFast.packedGroup 2 0x393a000c00f0002004c723801b00160094728801500aa3ce41fa846f003215ec0048c7a802b085c1f78f2b08de1e12009c295001e00046d28095005e0fbc1fa821700a90006001822b00aa00046d18dad00ea019462c8701008100060018001052a393a000c29500ea31ec00581bb004a0002004c0e30b01) (ReplayFast.packedGroup 0 0x22001c006808d000a0084006801d0052009c00180010046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28794 : (runProg 6 (evenMask 217) (s28794,get4 s28794 0) p28794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h50 h51 h53 h57 h66 h67 h74 h77 h82 h85 h89 h100 h101 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u93 := (R u29 Z1466 29)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s28794 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3995,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1215 32),Z5060,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2167,(R (R Z6795 u82 82) u89 89),Z2167,Z2167⟩,⟨Z3078,(R Z7494 u82 82),Z3078,Z3078⟩⟩,⟨⟨Z334,Z4222,Z334,Z334⟩,⟨(R u96 Z1456 96),Z5304,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2333,Z6964,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7696 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z586 u10 10),Z4415,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1651 96),(R Z6126 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),(R Z7123 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3496⟩,⟨⟨Z967,Z4734,Z967,Z967⟩,⟨(R u101 Z1960 101),(R Z6500 u89 89),(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨Z2870,Z7377,Z2870,Z2870⟩,Z3762⟩⟩,⟨⟨⟨Z158,Z4043,Z158,Z158⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5122,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2211,(R Z6833 u89 89),Z2211,Z2211⟩,⟨(R u29 Z3109 29),(R Z7524 u82 82),(R u29 Z3109 29),(R u29 Z3109 29)⟩⟩,⟨⟨Z377,Z4258,Z377,Z377⟩,⟨(R u32 (R u29 Z1521 29) 32),Z5437,(R u32 (R u29 Z1521 29) 32),(R u32 (R u29 Z1521 29) 32)⟩,⟨(R u112 Z2377 112),Z6997,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3327,(R Z7725 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R u29 Z638 29),Z4502,(R u29 Z638 29),(R u29 Z638 29)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6272,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u100 Z2671 100),Z7154,(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3528⟩,⟨⟨(R Z1037 u82 82),Z4775,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z2014 101),Z6586,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u113 Z2936 113),(R (R Z7410 u77 77) u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4107,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1380,Z5216,Z1380,Z1380⟩,⟨Z2236,Z6878,Z2236,Z2236⟩,⟨Z3181,(R Z7563 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z486 74),Z4318,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 (R u29 Z1573 29) 32),Z5697,(R u32 (R u29 Z1573 29) 32),(R u32 (R u29 Z1573 29) 32)⟩,⟨(R u48 Z2408 48),(R Z7057 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3390,Z7752,Z3390,Z3390⟩⟩,⟨⟨Z748,Z4646,Z748,Z748⟩,⟨(R u100 Z1856 100),(R Z6322 u77 77),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2776,(R Z7304 u77 77),Z2776,Z2776⟩,Z3620⟩,⟨⟨Z1114,Z4904,Z1114,Z1114⟩,⟨(R u48 Z2050 48),(R Z6716 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u114 114),(R (R Z7441 u77 77) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3861⟩⟩,⟨⟨⟨Z293,Z4166,Z293,Z293⟩,⟨(R u32 Z1418 32),Z5254,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2275 112),(R Z6939 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3233,Z7598,Z3233,Z3233⟩⟩,⟨⟨Z522,Z4366,Z522,Z522⟩,⟨(R u32 Z1630 32),Z6005,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2458 48),(R Z7088 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3445,Z7793,Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4698,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u101 (R Z1919 u97 97) 101),(R (R Z6358 u82 82) u89 89),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2823,Z7329,Z2823,Z2823⟩,Z3703⟩,⟨⟨Z1181,Z4936,Z1181,Z1181⟩,⟨Z2116,(R Z6765 u82 82),Z2116,Z2116⟩,⟨Z3029,(R Z7470 u77 77),Z3029,Z3029⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1221 32),Z5066,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u74 Z2177 74),(R Z6805 u82 82),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3087,(R Z7498 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z346,Z4234,Z346,Z346⟩,⟨(R u29 (R u21 Z1474 21) 29),Z5308,(R u29 (R u21 Z1474 21) 29),(R u29 (R u21 Z1474 21) 29)⟩,⟨Z2348,Z6970,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7702 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 Z593 74),Z4438,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1655 96),Z6154,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),(R Z7127 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3503⟩,⟨⟨Z989,Z4738,Z989,Z989⟩,⟨Z1970,(R Z6512 u89 89),Z1970,Z1970⟩,⟨Z2878,Z7393,Z2878,Z2878⟩,Z3767⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4054,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1316,Z5167,Z1316,Z1316⟩,⟨Z2219,(R Z6838 u89 89),Z2219,Z2219⟩,⟨Z3134,(R Z7534 u82 82),Z3134,Z3134⟩⟩,⟨⟨Z383,Z4279,Z383,Z383⟩,⟨(R u32 Z1531 32),Z5442,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2387 112),Z7008,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,(R Z7729 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R Z692 u10 10),Z4598,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6286,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7162,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3560⟩,⟨⟨(R Z1041 u82 82),Z4779,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z2018 101),Z6658,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2959,(R Z7416 u77 77),Z2959,Z2959⟩,Z3828⟩⟩,⟨⟨⟨Z261,Z4118,Z261,Z261⟩,⟨Z1403,Z5229,Z1403,Z1403⟩,⟨Z2240,Z6891,Z2240,Z2240⟩,⟨Z3190,(R Z7579 u89 89),Z3190,Z3190⟩⟩,⟨⟨(R u74 Z497 74),Z4338,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1578 32),Z5869,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,Z7762,Z3395,Z3395⟩⟩,⟨⟨(R Z771 u77 77),Z4659,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u100 Z1860 100),(R Z6330 u77 77),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7309 u82 82) u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3641⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4916,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u112 (R u100 Z2067 100) 112),Z6724,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨(R Z2998 u114 114),(R Z7446 u77 77),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3868⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4182,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1425 32),Z5279,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z6945 u77 77),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3248,Z7617,Z3248,Z3248⟩⟩,⟨⟨Z544,Z4386,Z544,Z544⟩,⟨(R u32 Z1636 32),(R Z6045 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),(R Z7094 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3455,Z7821,Z3455,Z3455⟩⟩,⟨⟨Z895,Z4711,Z895,Z895⟩,⟨Z1924,(R Z6388 u82 82),Z1924,Z1924⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7346 u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3715⟩,⟨⟨Z1194,Z4973,Z1194,Z1194⟩,⟨(R Z2133 u97 97),Z6773,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3037,(R Z7478 u77 77),Z3037,Z3037⟩,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4027,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1236 96),Z5070,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,Z6811,Z2189,Z2189⟩,⟨Z3094,(R (R Z7513 u82 82) u89 89),Z3094,Z3094⟩⟩,⟨⟨(R Z351 u67 67),Z4242,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u29 (R u21 Z1481 21) 29),Z5357,(R u29 (R u21 Z1481 21) 29),(R u29 (R u21 Z1481 21) 29)⟩,⟨(R u48 Z2352 48),(R Z6986 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,(R Z7713 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z601,Z4466,Z601,Z601⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6237 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2487 112),Z7134,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3510⟩,⟨⟨Z999,Z4753,Z999,Z999⟩,⟨Z1997,(R Z6524 u89 89),Z1997,Z1997⟩,⟨Z2890,(R (R (R Z7400 u77 77) u82 82) u89 89),Z2890,Z2890⟩,Z3774⟩⟩,⟨⟨⟨Z194,Z4067,Z194,Z194⟩,⟨(R (R Z1355 u82 82) u89 89),Z5184,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2226,Z6855,Z2226,Z2226⟩,⟨(R (R Z3153 u93 93) u117 117),(R Z7548 u82 82),(R (R Z3153 u93 93) u117 117),(R (R Z3153 u93 93) u117 117)⟩⟩,⟨⟨Z398,Z4298,Z398,Z398⟩,⟨(R u32 Z1535 32),Z5503,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2399,Z7019,Z2399,Z2399⟩,⟨Z3357,Z7737,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z715 74),Z4615,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u100 Z1846 100),(R (R Z6296 u77 77) u82 82),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2750,(R (R Z7293 u77 77) u82 82),Z2750,Z2750⟩,Z3572⟩,⟨⟨(R u29 (R u21 Z1056 21) 29),Z4784,(R u29 (R u21 Z1056 21) 29),(R u29 (R u21 Z1056 21) 29)⟩,⟨Z2022,Z6682,Z2022,Z2022⟩,⟨Z2973,(R Z7421 u77 77),Z2973,Z2973⟩,Z3832⟩⟩,⟨⟨⟨Z270,Z4126,Z270,Z270⟩,⟨(R Z1407 u89 89),Z5233,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2248 48),Z6900,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3203,(R Z7584 u89 89),Z3203,Z3203⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4350,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1582 32),Z5951,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R Z7077 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3427,Z7776,Z3427,Z3427⟩⟩,⟨⟨Z775,Z4678,Z775,Z775⟩,⟨(R u100 Z1866 100),(R Z6340 u77 77),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2796,(R Z7318 u82 82),Z2796,Z2796⟩,Z3649⟩,⟨⟨Z1148,Z4922,Z1148,Z1148⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z6734 u82 82),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3009,(R Z7452 u77 77),Z3009,Z3009⟩,Z3876⟩⟩,⟨⟨⟨Z309,Z4194,Z309,Z309⟩,⟨(R u32 Z1432 32),Z5288,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2314,(R Z6950 u82 82),Z2314,Z2314⟩,⟨Z3252,Z7628,Z3252,Z3252⟩⟩,⟨⟨Z551,Z4398,Z551,Z551⟩,⟨(R u32 Z1642 32),Z6084,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2468 48),Z7101,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3462,Z7825,Z3462,Z3462⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4719,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u101 Z1951 101),Z6414,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2852,(R Z7352 u89 89),Z2852,Z2852⟩,Z3733⟩,⟨⟨(R Z1198 u85 85),Z4998,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2139,(R (R Z6779 u77 77) u82 82),Z2139,Z2139⟩,⟨(R Z3049 u115 115),(R Z7484 u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4035,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1244 96),Z5089,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2203,Z6817,Z2203,Z2203⟩,⟨Z3103,(R (R Z7518 u82 82) u89 89),Z3103,Z3103⟩⟩,⟨⟨Z357,Z4250,Z357,Z357⟩,⟨(R u29 Z1485 29),Z5431,(R u29 Z1485 29),(R u29 Z1485 29)⟩,⟨(R u48 Z2363 48),(R Z6990 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3323,(R Z7719 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R u29 Z626 29),Z4486,(R u29 Z626 29),(R u29 Z626 29)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6254,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2628,Z7139,Z2628,Z2628⟩,Z3521⟩,⟨⟨Z1014,Z4768,Z1014,Z1014⟩,⟨(R u101 Z2006 101),(R Z6532 u89 89),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R u113 Z2924 113),(R (R Z7406 u77 77) u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4094,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1371,Z5203,Z1371,Z1371⟩,⟨Z2230,Z6867,Z2230,Z2230⟩,⟨Z3158,(R Z7556 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z405,Z4310,Z405,Z405⟩,⟨(R u96 Z1559 96),Z5647,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),Z7030,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3382,Z7748,Z3382,Z3382⟩⟩,⟨⟨Z735,Z4634,Z735,Z735⟩,⟨(R u100 Z1851 100),(R Z6310 u77 77),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7298 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3616⟩,⟨⟨(R u21 Z1100 21),Z4808,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2032 48),Z6696,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2984,(R (R Z7437 u77 77) u89 89),Z2984,Z2984⟩,Z3855⟩⟩,⟨⟨⟨Z282,Z4142,Z282,Z282⟩,⟨Z1411,Z5241,Z1411,Z1411⟩,⟨(R u48 Z2261 48),(R Z6933 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3210,Z7592,Z3210,Z3210⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4358,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1606 96),Z5977,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),(R Z7081 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3434,Z7781,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4690,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u101 Z1901 101),(R Z6348 u77 77),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7323,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3684⟩,⟨⟨(R u21 Z1161 21),Z4932,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6741,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7459 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3880⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4202,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1446 96),Z5298,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u101 Z2326 101),(R Z6958 u82 82),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3261,(R Z7691 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R Z562 u67 67),Z4406,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1646 96),(R Z6110 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),(R Z7118 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3488,Z7829,Z3488,Z3488⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4727,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u101 Z1956 101),Z6434,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨Z2864,Z7363,Z2864,Z2864⟩,Z3758⟩,⟨⟨(R u32 Z1206 32),Z5046,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2160 u10 10),(R Z6788 u77 77),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3054,(R Z7488 u77 77),Z3054,Z3054⟩,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3998,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z1216 32),Z5061,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2170,(R Z6796 u82 82),Z2170,Z2170⟩,⟨Z3080,(R Z7495 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z335,Z4226,Z335,Z335⟩,⟨(R u96 Z1457 96),Z5305,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u101 Z2335 101),Z6966,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7698 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z588 u10 10),Z4418,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1652 96),Z6134,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),(R Z7124 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3498⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4735,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1966,(R Z6505 u89 89),Z1966,Z1966⟩,⟨Z2872,Z7379,Z2872,Z2872⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4046,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1307,Z5132,Z1307,Z1307⟩,⟨Z2212,(R Z6835 u89 89),Z2212,Z2212⟩,⟨(R u29 Z3115 29),(R Z7526 u82 82),(R u29 Z3115 29),(R u29 Z3115 29)⟩⟩,⟨⟨Z378,Z4259,Z378,Z378⟩,⟨(R u32 (R u29 Z1522 29) 32),Z5438,(R u32 (R u29 Z1522 29) 32),(R u32 (R u29 Z1522 29) 32)⟩,⟨(R u112 Z2378 112),Z7000,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3328,(R Z7726 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R Z640 u9 9),Z4506,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1765,Z6274,Z1765,Z1765⟩,⟨Z2672,Z7155,Z2672,Z2672⟩,Z3536⟩,⟨⟨(R Z1038 u82 82),Z4776,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z2015 101),Z6594,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨(R Z2942 u89 89),(R (R Z7412 u77 77) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3823⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4110,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1383,Z5217,Z1383,Z1383⟩,⟨Z2237,(R Z6886 u77 77),Z2237,Z2237⟩,⟨Z3182,(R Z7565 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u74 Z489 74),Z4322,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 (R u29 Z1574 29) 32),Z5811,(R u32 (R u29 Z1574 29) 32),(R u32 (R u29 Z1574 29) 32)⟩,⟨(R u48 Z2409 48),Z7067,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3392,Z7753,Z3392,Z3392⟩⟩,⟨⟨Z749,Z4647,Z749,Z749⟩,⟨(R u100 Z1857 100),(R Z6324 u77 77),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2780,(R Z7305 u77 77),Z2780,Z2780⟩,Z3632⟩,⟨⟨Z1121,Z4906,Z1121,Z1121⟩,⟨(R u112 Z2058 112),(R Z6717 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u114 114),(R (R Z7442 u77 77) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3863⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4170,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1419 32),Z5255,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z6941 u77 77),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3234,Z7603,Z3234,Z3234⟩⟩,⟨⟨Z531,Z4367,Z531,Z531⟩,⟨(R u32 Z1632 32),Z6026,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2459 48),(R Z7089 u82 82),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3451,Z7818,Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4702,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R Z6360 u82 82) u89 89),(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,⟨Z2833,Z7330,Z2833,Z2833⟩,Z3704⟩,⟨⟨Z1184,Z4940,Z1184,Z1184⟩,⟨Z2125,Z6766,Z2125,Z2125⟩,⟨Z3031,(R Z7471 u77 77),Z3031,Z3031⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4018,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1229 96),Z5067,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2180 74),(R Z6807 u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3088,(R Z7499 u82 82),Z3088,Z3088⟩⟩,⟨⟨(R Z347 u67 67),Z4235,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u29 Z1476 29),Z5310,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u48 Z2349 48),(R Z6982 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7703 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u74 Z594 74),Z4446,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1656 96),Z6155,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),Z7130,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3505⟩,⟨⟨Z990,Z4746,Z990,Z990⟩,⟨Z1976,(R Z6516 u89 89),Z1976,Z1976⟩,⟨Z2882,Z7394,Z2882,Z2882⟩,Z3769⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4058,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1330 u10 10),Z5173,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2223,Z6841,Z2223,Z2223⟩,⟨Z3137,(R Z7535 u82 82),Z3137,Z3137⟩⟩,⟨⟨Z385,Z4282,Z385,Z385⟩,⟨(R u32 Z1532 32),Z5448,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2388 112),Z7016,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,(R Z7730 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z694 u10 10),Z4607,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u100 Z1796 100),Z6290,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2734,Z7167,Z2734,Z2734⟩,Z3561⟩,⟨⟨(R u29 (R u21 Z1044 21) 29),Z4780,(R u29 (R u21 Z1044 21) 29),(R u29 (R u21 Z1044 21) 29)⟩,⟨(R u101 Z2019 101),Z6666,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2962,(R Z7417 u77 77),Z2962,Z2962⟩,Z3829⟩⟩,⟨⟨⟨Z262,Z4119,Z262,Z262⟩,⟨Z1404,Z5230,Z1404,Z1404⟩,⟨Z2241,Z6894,Z2241,Z2241⟩,⟨Z3191,(R Z7581 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u74 Z498 74),Z4339,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1579 32),Z5879,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),(R Z7072 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,Z7765,Z3397,Z3397⟩⟩,⟨⟨(R Z772 u77 77),Z4662,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u100 Z1863 100),(R Z6332 u77 77),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7313 u82 82),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3642⟩,⟨⟨(R Z1145 u85 85),Z4919,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2070 112),Z6725,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,(R Z7448 u77 77),Z2999,Z2999⟩,Z3873⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4186,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1426 32),Z5280,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z6946 u82 82),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3249,Z7619,Z3249,Z3249⟩⟩,⟨⟨Z545,Z4387,Z545,Z545⟩,⟨(R u32 Z1637 32),(R Z6046 u82 82),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2464 48),(R Z7096 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3456,Z7822,Z3456,Z3456⟩⟩,⟨⟨Z897,Z4714,Z897,Z897⟩,⟨Z1937,(R Z6393 u82 82),Z1937,Z1937⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7349 u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3716⟩,⟨⟨(R Z1195 u85 85),Z4979,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2134 u97 97),Z6776,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3038,(R Z7480 u77 77),Z3038,Z3038⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1238 96),Z5071,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2191,Z6812,Z2191,Z2191⟩,⟨Z3098,(R (R Z7515 u82 82) u89 89),Z3098,Z3098⟩⟩,⟨⟨(R Z352 u67 67),Z4243,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u29 Z1482 29),Z5393,(R u29 Z1482 29),(R u29 Z1482 29)⟩,⟨(R u48 Z2360 48),(R Z6987 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3320,(R Z7714 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z616,Z4467,Z616,Z616⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6238 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z7135,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3515⟩,⟨⟨Z1005,Z4761,Z1005,Z1005⟩,⟨(R Z1999 u37 37),(R Z6525 u89 89),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2891,(R (R Z7401 u77 77) u82 82),Z2891,Z2891⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4070,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5185,Z1360,Z1360⟩,⟨Z2227,Z6863,Z2227,Z2227⟩,⟨(R (R Z3155 u93 93) u117 117),(R Z7550 u82 82),(R (R Z3155 u93 93) u117 117),(R (R Z3155 u93 93) u117 117)⟩⟩,⟨⟨Z401,Z4299,Z401,Z401⟩,⟨(R u96 Z1556 96),Z5524,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,Z7020,Z2401,Z2401⟩,⟨Z3372,Z7738,Z3372,Z3372⟩⟩,⟨⟨(R u74 Z716 74),Z4618,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u100 Z1847 100),(R Z6298 u77 77),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2754,(R Z7294 u77 77),Z2754,Z2754⟩,Z3613⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4785,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2023,Z6684,Z2023,Z2023⟩,⟨Z2978,(R Z7422 u77 77),Z2978,Z2978⟩,Z3842⟩⟩,⟨⟨⟨Z272,Z4130,Z272,Z272⟩,⟨(R Z1408 u89 89),Z5235,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2249 48),(R Z6917 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3205,(R Z7585 u89 89),Z3205,Z3205⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4351,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1603 96),Z5966,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),(R Z7078 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3430,Z7777,Z3430,Z3430⟩⟩,⟨⟨Z777,Z4682,Z777,Z777⟩,⟨(R u100 Z1869 100),(R Z6342 u77 77),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2797,(R Z7319 u82 82),Z2797,Z2797⟩,Z3651⟩,⟨⟨(R u21 Z1149 21),Z4923,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2076 112),Z6735,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,(R Z7454 u77 77),Z3018,Z3018⟩,Z3877⟩⟩,⟨⟨⟨Z310,Z4195,Z310,Z310⟩,⟨(R u96 Z1440 96),Z5289,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2316 u37 37),(R Z6952 u82 82),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3254,Z7630,Z3254,Z3254⟩⟩,⟨⟨Z557,Z4399,Z557,Z557⟩,⟨(R u96 Z1643 96),Z6086,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2469 48),Z7103,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3463,Z7826,Z3463,Z3463⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4722,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u101 Z1953 101),Z6425,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨Z2853,Z7355,Z2853,Z2853⟩,Z3735⟩,⟨⟨Z1199,Z4999,Z1199,Z1199⟩,⟨Z2141,(R (R Z6782 u77 77) u89 89),Z2141,Z2141⟩,⟨(R Z3050 u115 115),(R Z7485 u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1245 96),Z5097,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2204,(R Z6829 u89 89),Z2204,Z2204⟩,⟨Z3104,(R (R Z7519 u82 82) u89 89),Z3104,Z3104⟩⟩,⟨⟨Z365,Z4251,Z365,Z365⟩,⟨(R u29 (R u21 Z1486 21) 29),Z5434,(R u29 (R u21 Z1486 21) 29),(R u29 (R u21 Z1486 21) 29)⟩,⟨(R u48 Z2364 48),(R Z6991 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3324,(R Z7721 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R u29 Z628 29),Z4490,(R u29 Z628 29),(R u29 Z628 29)⟩,⟨(R (R Z1736 u36 36) u50 50),Z6258,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨Z2646,Z7141,Z2646,Z2646⟩,Z3522⟩,⟨⟨Z1015,Z4769,Z1015,Z1015⟩,⟨(R u101 Z2007 101),Z6542,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u113 Z2927 113),(R (R Z7407 u77 77) u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4098,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1374,Z5208,Z1374,Z1374⟩,⟨Z2232,Z6868,Z2232,Z2232⟩,⟨Z3163,(R Z7557 u82 82),Z3163,Z3163⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4311,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1560 96),Z5674,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),Z7035,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3384,Z7749,Z3384,Z3384⟩⟩,⟨⟨Z737,Z4635,Z737,Z737⟩,⟨(R u100 Z1852 100),(R Z6314 u77 77),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7300 u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3617⟩,⟨⟨(R u21 Z1101 21),Z4811,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2038 48),Z6697,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2985,(R (R Z7438 u77 77) u89 89),Z2985,Z2985⟩,Z3858⟩⟩,⟨⟨⟨Z287,Z4154,Z287,Z287⟩,⟨(R Z1412 u89 89),Z5242,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z6935 u77 77) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,Z7593,Z3211,Z3211⟩⟩,⟨⟨Z512,Z4359,Z512,Z512⟩,⟨(R u96 Z1607 96),Z5978,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),(R Z7082 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3436,Z7787,Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4691,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u101 Z1906 101),(R Z6349 u82 82),(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7325,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3688⟩,⟨⟨(R u21 Z1164 21),Z4933,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6742,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7460 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3881⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4203,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1450 96),Z5299,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2327,(R Z6960 u89 89),Z2327,Z2327⟩,⟨Z3262,(R Z7692 u89 89),Z3262,Z3262⟩⟩,⟨⟨(R Z563 u67 67),Z4407,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1648 96),(R Z6113 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),(R Z7119 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3489,Z7837,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4730,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1957 101),(R Z6494 u89 89),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2865,Z7364,Z2865,Z2865⟩,Z3759⟩,⟨⟨(R u32 Z1209 32),Z5057,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2162 u10 10),(R Z6790 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3074,(R (R Z7490 u82 82) u89 89),Z3074,Z3074⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3999,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1218 32),Z5064,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2171 74),(R Z6799 u82 82),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3081,(R Z7496 u82 82),Z3081,Z3081⟩⟩,⟨⟨Z336,Z4227,Z336,Z336⟩,⟨(R u96 Z1458 96),Z5306,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u101 Z2338 101),Z6967,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7700 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z590,Z4419,Z590,Z590⟩,⟨(R u96 Z1653 96),Z6142,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),(R Z7125 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3500⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4736,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1967,(R Z6506 u89 89),Z1967,Z1967⟩,⟨Z2873,Z7381,Z2873,Z2873⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z4047,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨Z1309,Z5133,Z1309,Z1309⟩,⟨Z2214,(R Z6836 u89 89),Z2214,Z2214⟩,⟨(R u29 Z3121 29),(R Z7530 u82 82),(R u29 Z3121 29),(R u29 Z3121 29)⟩⟩,⟨⟨Z379,Z4262,Z379,Z379⟩,⟨(R u32 (R u29 Z1523 29) 32),Z5439,(R u32 (R u29 Z1523 29) 32),(R u32 (R u29 Z1523 29) 32)⟩,⟨(R u112 Z2385 112),Z7002,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R Z7727 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z671,Z4507,Z671,Z671⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z6278,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨(R u100 Z2673 100),Z7156,(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3553⟩,⟨⟨(R Z1039 u82 82),Z4777,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z2016 101),Z6638,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2946,(R Z7413 u77 77),Z2946,Z2946⟩,Z3825⟩⟩,⟨⟨⟨Z247,Z4111,Z247,Z247⟩,⟨Z1394,Z5223,Z1394,Z1394⟩,⟨Z2238,(R Z6887 u82 82),Z2238,Z2238⟩,⟨Z3184,(R Z7566 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z491 74),Z4334,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 (R u29 Z1575 29) 32),Z5814,(R u32 (R u29 Z1575 29) 32),(R u32 (R u29 Z1575 29) 32)⟩,⟨(R u48 Z2410 48),(R (R Z7068 u77 77) u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,Z7758,Z3393,Z3393⟩⟩,⟨⟨Z768,Z4650,Z768,Z768⟩,⟨(R u100 Z1858 100),(R Z6326 u77 77),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7306 u77 77),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3635⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4907,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z6720 u89 89),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R Z2996 u114 114),(R (R Z7443 u77 77) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3864⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4171,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1420 32),Z5256,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2280 112),(R Z6943 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3235,Z7614,Z3235,Z3235⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4370,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1633 32),Z6038,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2460 48),(R Z7090 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3452,Z7819,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4706,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),(R Z6378 u82 82),(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7343 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3706⟩,⟨⟨Z1192,Z4946,Z1192,Z1192⟩,⟨(R Z2130 u97 97),(R Z6768 u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3032,(R Z7472 u77 77),Z3032,Z3032⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4023,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1232 96),Z5068,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2182 74),Z6808,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3092,(R Z7500 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R Z348 u67 67),Z4238,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u29 (R u21 Z1477 21) 29),Z5312,(R u29 (R u21 Z1477 21) 29),(R u29 (R u21 Z1477 21) 29)⟩,⟨(R u48 Z2350 48),(R Z6983 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,(R Z7704 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z595 74),Z4454,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1658 96),Z6162,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),Z7131,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3506⟩,⟨⟨Z992,Z4749,Z992,Z992⟩,⟨Z1977,(R Z6518 u89 89),Z1977,Z1977⟩,⟨Z2885,Z7395,Z2885,Z2885⟩,Z3771⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4062,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1333 u10 10),Z5178,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2224,Z6845,Z2224,Z2224⟩,⟨Z3143,(R Z7538 u82 82),Z3143,Z3143⟩⟩,⟨⟨Z386,Z4290,Z386,Z386⟩,⟨(R u32 Z1533 32),Z5450,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2389 112),Z7017,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,Z7734,Z3341,Z3341⟩⟩,⟨⟨Z695,Z4611,Z695,Z695⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6293 u77 77) u82 82),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2748,Z7168,Z2748,Z2748⟩,Z3564⟩,⟨⟨(R u21 Z1045 21),Z4781,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2020,Z6668,Z2020,Z2020⟩,⟨Z2965,(R Z7418 u77 77),Z2965,Z2965⟩,Z3830⟩⟩,⟨⟨⟨Z263,Z4122,Z263,Z263⟩,⟨Z1405,Z5231,Z1405,Z1405⟩,⟨Z2242,Z6896,Z2242,Z2242⟩,⟨Z3192,(R Z7582 u89 89),Z3192,Z3192⟩⟩,⟨⟨(R u74 Z501 74),Z4342,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1580 32),Z5883,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R Z7073 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3424,Z7767,Z3424,Z3424⟩⟩,⟨⟨(R Z773 u77 77),Z4666,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u100 Z1864 100),(R Z6334 u77 77),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2787,(R Z7314 u82 82),Z2787,Z2787⟩,Z3644⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4920,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u112 Z2071 112),Z6730,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,(R Z7449 u77 77),Z3005,Z3005⟩,Z3874⟩⟩,⟨⟨⟨Z300,Z4187,Z300,Z300⟩,⟨(R u32 Z1430 32),Z5286,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3250,Z7625,Z3250,Z3250⟩⟩,⟨⟨Z548,Z4390,Z548,Z548⟩,⟨(R u32 Z1639 32),(R Z6048 u82 82),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2466 48),Z7097,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3458,Z7823,Z3458,Z3458⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4715,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1943,(R Z6396 u82 82),Z1943,Z1943⟩,⟨Z2840,(R Z7350 u89 89),Z2840,Z2840⟩,Z3718⟩,⟨⟨(R Z1196 u85 85),Z4985,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2135 u97 97),Z6777,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3044,(R Z7482 u77 77),Z3044,Z3044⟩,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4031,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1241 96),Z5072,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2192,Z6815,Z2192,Z2192⟩,⟨Z3099,(R (R Z7516 u82 82) u89 89),Z3099,Z3099⟩⟩,⟨⟨Z353,Z4246,Z353,Z353⟩,⟨(R u29 (R u21 Z1483 21) 29),Z5414,(R u29 (R u21 Z1483 21) 29),(R u29 (R u21 Z1483 21) 29)⟩,⟨(R u48 Z2361 48),(R Z6988 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3321,(R Z7716 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R u29 Z621 29),Z4478,(R u29 Z621 29),(R u29 Z621 29)⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z7136,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3517⟩,⟨⟨Z1010,Z4762,Z1010,Z1010⟩,⟨(R Z2001 u37 37),(R Z6528 u89 89),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2892,(R (R Z7402 u77 77) u82 82),Z2892,Z2892⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4074,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1362,Z5186,Z1362,Z1362⟩,⟨Z2228,Z6864,Z2228,Z2228⟩,⟨(R (R Z3156 u93 93) u117 117),(R Z7551 u82 82),(R (R Z3156 u93 93) u117 117),(R (R Z3156 u93 93) u117 117)⟩⟩,⟨⟨Z403,Z4302,Z403,Z403⟩,⟨(R u96 Z1557 96),Z5526,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),Z7021,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3375,Z7739,Z3375,Z3375⟩⟩,⟨⟨(R Z721 u77 77),Z4626,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u100 Z1848 100),(R (R Z6306 u77 77) u89 89),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7296 u77 77) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3614⟩,⟨⟨Z1095,Z4799,Z1095,Z1095⟩,⟨Z2028,Z6686,Z2028,Z2028⟩,⟨Z2979,(R (R Z7434 u77 77) u89 89),Z2979,Z2979⟩,Z3852⟩⟩,⟨⟨⟨Z276,Z4134,Z276,Z276⟩,⟨(R Z1409 u89 89),Z5238,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2254 48),(R Z6921 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3207,(R Z7586 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4354,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1604 96),(R Z5970 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),(R Z7079 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3432,Z7778,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4686,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 Z1870 100),(R Z6344 u77 77),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2807,(R Z7321 u89 89),Z2807,Z2807⟩,Z3675⟩,⟨⟨(R u21 Z1151 21),Z4924,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2083,(R Z6737 u89 89),Z2083,Z2083⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7457 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3878⟩⟩,⟨⟨⟨Z320,Z4198,Z320,Z320⟩,⟨(R u96 Z1444 96),Z5290,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2318,(R Z6953 u82 82),Z2318,Z2318⟩,⟨Z3258,(R Z7688 u89 89),Z3258,Z3258⟩⟩,⟨⟨(R Z559 u67 67),Z4402,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1644 96),Z6094,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z7104,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3465,Z7827,Z3465,Z3465⟩⟩,⟨⟨Z936,Z4723,Z936,Z936⟩,⟨(R u101 Z1954 101),Z6426,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2861,Z7360,Z2861,Z2861⟩,Z3741⟩,⟨⟨(R Z1200 u85 85),Z5001,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2144,(R Z6783 u77 77),Z2144,Z2144⟩,⟨(R Z3051 u115 115),(R Z7486 u77 77),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨Z141,Z4039,Z141,Z141⟩,⟨(R u96 Z1247 96),Z5100,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2205,(R Z6830 u89 89),Z2205,Z2205⟩,⟨Z3105,(R (R Z7520 u82 82) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z366,Z4254,Z366,Z366⟩,⟨Z1519,Z5435,Z1519,Z1519⟩,⟨(R u112 Z2375 112),Z6994,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3325,(R Z7722 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R u29 Z632 29),Z4494,(R u29 Z632 29),(R u29 Z632 29)⟩,⟨(R Z1737 u50 50),Z6266,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),Z7144,(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,Z3524⟩,⟨⟨Z1035,Z4770,Z1035,Z1035⟩,⟨Z2010,Z6566,Z2010,Z2010⟩,⟨(R u113 Z2930 113),(R (R Z7408 u77 77) u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4102,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1375,Z5209,Z1375,Z1375⟩,⟨Z2233,Z6870,Z2233,Z2233⟩,⟨Z3175,(R Z7560 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4314,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1561 96),Z5694,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2406 48),(R Z7053 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,Z7750,Z3385,Z3385⟩⟩,⟨⟨Z739,Z4639,Z739,Z739⟩,⟨(R u100 Z1853 100),(R Z6316 u77 77),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2774,(R Z7302 u77 77),Z2774,Z2774⟩,Z3618⟩,⟨⟨(R u21 Z1102 21),Z4814,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2039 48),Z6710,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,(R (R Z7439 u77 77) u89 89),Z2988,Z2988⟩,Z3859⟩⟩,⟨⟨⟨Z288,Z4158,Z288,Z288⟩,⟨Z1413,Z5250,Z1413,Z1413⟩,⟨(R u112 (R u100 Z2273 100) 112),(R Z6936 u77 77),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3222,Z7595,Z3222,Z3222⟩⟩,⟨⟨Z518,Z4362,Z518,Z518⟩,⟨(R u96 Z1608 96),(R Z5986 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3437,Z7790,Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4694,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u101 Z1912 101),(R Z6350 u82 82),(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2821,Z7326,Z2821,Z2821⟩,Z3697⟩,⟨⟨Z1167,Z4934,Z1167,Z1167⟩,⟨(R (R Z2109 u9 9) u57 57),Z6747,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3026,(R Z7468 u77 77),Z3026,Z3026⟩,Z3882⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4206,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1451 96),Z5302,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u101 Z2329 101),Z6961,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7693 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z564 u67 67),Z4410,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1649 96),(R Z6115 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),(R Z7121 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3491,Z7847,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4731,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1958 101),(R Z6496 u89 89),(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2866,Z7366,Z2866,Z2866⟩,Z3760⟩,⟨⟨(R u32 Z1210 32),Z5058,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2164,(R Z6792 u77 77),Z2164,Z2164⟩,⟨Z3075,(R Z7491 u82 82),Z3075,Z3075⟩,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z4002,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1219 32),Z5065,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u74 Z2172 74),(R Z6802 u82 82),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3086,(R Z7497 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z340,Z4230,Z340,Z340⟩,⟨(R u29 (R u21 Z1471 21) 29),Z5307,(R u29 (R u21 Z1471 21) 29),(R u29 (R u21 Z1471 21) 29)⟩,⟨(R Z2344 u77 77),Z6969,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7701 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z591 u10 10),Z4422,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1654 96),Z6153,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),(R Z7126 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3501⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4737,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1968,(R Z6508 u89 89),Z1968,Z1968⟩,⟨Z2876,Z7386,Z2876,Z2876⟩,Z3765⟩⟩,⟨⟨⟨Z184,Z4050,Z184,Z184⟩,⟨Z1312,Z5160,Z1312,Z1312⟩,⟨Z2217,(R Z6837 u89 89),Z2217,Z2217⟩,⟨Z3132,(R Z7532 u82 82),Z3132,Z3132⟩⟩,⟨⟨Z380,Z4266,Z380,Z380⟩,⟨(R u32 Z1530 32),Z5440,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2386 112),Z7004,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,(R Z7728 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z680,Z4510,Z680,Z680⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z6282,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨(R u100 Z2674 100),Z7157,(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3559⟩,⟨⟨Z1040,Z4778,Z1040,Z1040⟩,⟨(R u101 Z2017 101),Z6646,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2958,(R Z7414 u77 77),Z2958,Z2958⟩,Z3826⟩⟩,⟨⟨⟨Z258,Z4114,Z258,Z258⟩,⟨Z1395,Z5227,Z1395,Z1395⟩,⟨Z2239,(R Z6890 u89 89),Z2239,Z2239⟩,⟨Z3189,(R Z7578 u89 89),Z3189,Z3189⟩⟩,⟨⟨(R u74 Z492 74),Z4335,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 (R u29 Z1576 29) 32),Z5847,(R u32 (R u29 Z1576 29) 32),(R u32 (R u29 Z1576 29) 32)⟩,⟨(R u48 Z2411 48),(R Z7069 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,Z7761,Z3394,Z3394⟩⟩,⟨⟨Z770,Z4654,Z770,Z770⟩,⟨(R u100 Z1859 100),(R Z6328 u77 77),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7307 u82 82),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3639⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4913,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u112 Z2064 112),Z6721,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u114 114),(R Z7444 u77 77),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3866⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4178,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1424 32),Z5257,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2281 112),(R Z6944 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3236,Z7616,Z3236,Z3236⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4374,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1634 32),(R Z6042 u77 77),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2461 48),(R Z7091 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3454,Z7820,Z3454,Z3454⟩⟩,⟨⟨Z894,Z4707,Z894,Z894⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),(R Z6384 u82 82),(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7344 u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3708⟩,⟨⟨Z1193,Z4953,Z1193,Z1193⟩,⟨(R Z2131 u97 97),Z6772,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3035,(R Z7473 u77 77),Z3035,Z3035⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4026,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R u96 Z1235 96),Z5069,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2183,Z6809,Z2183,Z2183⟩,⟨Z3093,(R (R Z7512 u82 82) u89 89),Z3093,Z3093⟩⟩,⟨⟨(R Z349 u67 67),Z4239,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u29 (R u21 Z1480 21) 29),Z5314,(R u29 (R u21 Z1480 21) 29),(R u29 (R u21 Z1480 21) 29)⟩,⟨(R u48 Z2351 48),(R Z6985 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R Z7712 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z600,Z4458,Z600,Z600⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6234 u77 77),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2485 112),Z7133,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3509⟩,⟨⟨Z993,Z4751,Z993,Z993⟩,⟨Z1996,(R Z6520 u89 89),Z1996,Z1996⟩,⟨Z2887,(R (R Z7398 u77 77) u82 82),Z2887,Z2887⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4066,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1352 74),Z5183,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2225,Z6849,Z2225,Z2225⟩,⟨(R Z3152 u117 117),(R Z7547 u82 82),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z389,Z4294,Z389,Z389⟩,⟨(R u32 Z1534 32),Z5478,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2390 112),Z7018,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3351,Z7736,Z3351,Z3351⟩⟩,⟨⟨(R Z697 u10 10),Z4614,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u100 Z1845 100),(R (R Z6294 u77 77) u82 82),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2749,Z7169,Z2749,Z2749⟩,Z3566⟩,⟨⟨(R u29 (R u21 Z1050 21) 29),Z4782,(R u29 (R u21 Z1050 21) 29),(R u29 (R u21 Z1050 21) 29)⟩,⟨Z2021,Z6670,Z2021,Z2021⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7420 u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3831⟩⟩,⟨⟨⟨Z267,Z4123,Z267,Z267⟩,⟨Z1406,Z5232,Z1406,Z1406⟩,⟨(R u48 Z2243 48),Z6898,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3201,(R Z7583 u89 89),Z3201,Z3201⟩⟩,⟨⟨(R u74 Z504 74),Z4346,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1581 32),(R Z5895 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R Z7075 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3425,Z7768,Z3425,Z3425⟩⟩,⟨⟨(R Z774 u77 77),Z4674,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u100 Z1865 100),(R Z6338 u77 77),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2795,(R Z7316 u82 82),Z2795,Z2795⟩,Z3645⟩,⟨⟨(R Z1147 u82 82),Z4921,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z6732,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3006,(R Z7451 u77 77),Z3006,Z3006⟩,Z3875⟩⟩,⟨⟨⟨Z308,Z4190,Z308,Z308⟩,⟨(R u32 Z1431 32),Z5287,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,(R Z6949 u82 82),Z2295,Z2295⟩,⟨Z3251,Z7627,Z3251,Z3251⟩⟩,⟨⟨Z550,Z4391,Z550,Z550⟩,⟨(R u32 Z1640 32),(R Z6058 u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2467 48),Z7100,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3460,Z7824,Z3460,Z3460⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4718,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1948 u37 37),(R Z6406 u89 89),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2841,(R Z7351 u89 89),Z2841,Z2841⟩,Z3719⟩,⟨⟨(R Z1197 u85 85),Z4996,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2136,Z6778,Z2136,Z2136⟩,⟨(R Z3046 u115 115),(R Z7483 u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4034,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1242 96),Z5083,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2200,Z6816,Z2200,Z2200⟩,⟨Z3101,(R (R Z7517 u82 82) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z354,Z4247,Z354,Z354⟩,⟨(R u29 (R u21 Z1484 21) 29),Z5418,(R u29 (R u21 Z1484 21) 29),(R u29 (R u21 Z1484 21) 29)⟩,⟨(R u48 Z2362 48),(R Z6989 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3322,(R Z7717 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z622,Z4482,Z622,Z622⟩,⟨(R Z1734 u36 36),(R Z6250 u89 89),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),Z7138,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,Z3519⟩,⟨⟨Z1011,Z4763,Z1011,Z1011⟩,⟨(R u101 Z2004 101),(R Z6530 u89 89),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u113 Z2921 113),(R (R Z7404 u77 77) u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4090,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1369,Z5202,Z1369,Z1369⟩,⟨Z2229,Z6865,Z2229,Z2229⟩,⟨(R (R Z3157 u93 93) u117 117),(R Z7555 u82 82),(R (R Z3157 u93 93) u117 117),(R (R Z3157 u93 93) u117 117)⟩⟩,⟨⟨Z404,Z4306,Z404,Z404⟩,⟨(R u96 Z1558 96),Z5592,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),Z7022,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3378,Z7740,Z3378,Z3378⟩⟩,⟨⟨Z724,Z4631,Z724,Z724⟩,⟨(R u100 Z1850 100),(R (R Z6308 u77 77) u89 89),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7297 u77 77),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3615⟩,⟨⟨(R u21 Z1096 21),Z4800,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2030,Z6694,Z2030,Z2030⟩,⟨Z2982,(R (R Z7435 u77 77) u89 89),Z2982,Z2982⟩,Z3854⟩⟩,⟨⟨⟨Z281,Z4135,Z281,Z281⟩,⟨(R Z1410 u89 89),Z5240,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2255 48),(R (R Z6932 u77 77) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3208,(R Z7587 u89 89),Z3208,Z3208⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4355,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1605 96),(R Z5973 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),(R Z7080 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3433,Z7779,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4687,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u101 Z1899 101),(R Z6346 u77 77),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7322,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3680⟩,⟨⟨(R u21 Z1160 21),Z4929,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2084,Z6739,Z2084,Z2084⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7458 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3879⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4199,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1445 96),Z5293,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2319 u37 37),(R Z6957 u82 82),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3260,(R Z7690 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R Z560 u67 67),Z4403,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1645 96),Z6106,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),Z7106,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3467,Z7828,Z3467,Z3467⟩⟩,⟨⟨Z941,Z4726,Z941,Z941⟩,⟨(R u101 Z1955 101),Z6433,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2862,Z7361,Z2862,Z2862⟩,Z3756⟩,⟨⟨Z1201,Z5043,Z1201,Z1201⟩,⟨(R Z2159 u10 10),(R Z6786 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3052,(R Z7487 u77 77),Z3052,Z3052⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨Z152,Z4042,Z152,Z152⟩,⟨(R u29 Z1255 29),Z5110,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R Z6832 u89 89),Z2209,Z2209⟩,⟨Z3108,(R (R Z7521 u82 82) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z374,Z4255,Z374,Z374⟩,⟨(R u32 (R u29 Z1520 29) 32),Z5436,(R u32 (R u29 Z1520 29) 32),(R u32 (R u29 Z1520 29) 32)⟩,⟨(R u112 Z2376 112),Z6995,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3326,(R Z7723 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u29 Z634 29),Z4498,(R u29 Z634 29),(R u29 Z634 29)⟩,⟨(R u100 Z1749 100),Z6270,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),Z7152,(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3525⟩,⟨⟨(R Z1036 u82 82),Z4771,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2013,Z6574,Z2013,Z2013⟩,⟨(R u113 Z2933 113),(R (R Z7409 u77 77) u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,Z5213,Z1376,Z1376⟩,⟨Z2235,Z6872,Z2235,Z2235⟩,⟨Z3180,(R Z7562 u82 82),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z447 65),Z4315,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1572,Z5695,Z1572,Z1572⟩,⟨(R u48 Z2407 48),(R Z7054 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3388,Z7751,Z3388,Z3388⟩⟩,⟨⟨Z747,Z4643,Z747,Z747⟩,⟨(R u100 Z1854 100),(R Z6321 u77 77),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2775,(R Z7303 u77 77),Z2775,Z2775⟩,Z3619⟩,⟨⟨(R u21 Z1105 21),Z4843,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2045 48),Z6713,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2991,(R (R Z7440 u77 77) u89 89),Z2991,Z2991⟩,Z3860⟩⟩,⟨⟨⟨Z289,Z4162,Z289,Z289⟩,⟨(R u32 Z1414 32),Z5253,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2274 112),(R Z6937 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3228,Z7596,Z3228,Z3228⟩⟩,⟨⟨Z519,Z4363,Z519,Z519⟩,⟨(R u32 Z1628 32),(R Z5988 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),(R Z7085 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3439,Z7791,Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4695,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R Z6357 u82 82) u89 89),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2822,Z7328,Z2822,Z2822⟩,Z3699⟩,⟨⟨Z1173,Z4935,Z1173,Z1173⟩,⟨Z2110,(R Z6764 u77 77),Z2110,Z2110⟩,⟨Z3028,(R Z7469 u77 77),Z3028,Z3028⟩,Z3883⟩⟩,⟨⟨⟨Z328,Z4218,Z328,Z328⟩,⟨(R u96 Z1452 96),Z5303,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u101 Z2332 101),Z6962,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7695 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z565,Z4414,Z565,Z565⟩,⟨(R u96 Z1650 96),Z6119,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),(R Z7122 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3495⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4733,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1959 101),(R Z6498 u89 89),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2867,Z7368,Z2867,Z2867⟩,Z3761⟩,⟨⟨(R u32 Z1212 32),Z5059,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u74 Z2166 74),(R Z6793 u82 82),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3077,(R Z7492 u82 82),Z3077,Z3077⟩,Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28794 ok28794)
