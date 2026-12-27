import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s16595 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9076843009546522525732) (lf 1106053) (lf 1106053)) (lf 1126004373065261210) (lf 1990851) (lf 9298140897932261146678)) (node (lf 1187857) (lf 127008023060679) (lf 136905775440087) (lf 1125988426656464904)) (node (lf 125905692598437) (lf 16174948553) (lf 3547567) (lf 1157552660871446598)) (node (lf 3288719405) (lf 14564384969) (lf 9372026940224896368670) (lf 14094008402))) (node (node (node (lf 13355786375) (lf 115459861659686) (lf 13355786375) (lf 13355786375)) (lf 4228243487) (lf 66528037642313) (lf 9298239987019668127816)) (node (lf 5704687645) (lf 119310502125765) (lf 136905775554793) (lf 141300532887622)) (node (lf 819750800968704134) (lf 8929206032956583854226) (lf 3416479) (lf 1157562558757945448)) (node (lf 442420) (lf 999920078253867162) (lf 9150512894450206359592) (lf 1107976777328672806))) (node (node (node (lf 110511187435657) (lf 134153707094086) (lf 110511187435657) (lf 110511187435657)) (lf 1548449) (lf 8523751471) (lf 9372062995410194464846)) (node (lf 120407060603027) (lf 745549) (lf 14020102025498824769596) (lf 135250736005238)) (node (lf 128104984289447) (lf 1098999269854716114) (lf 6198817661073102192664) (lf 7231862342004387381256)) (node (lf 466999) (lf 6376087583) (lf 9150512897748741242926) (lf 11007115300))) (node (node (lf 918828891648401540) (lf 125908377215173) (lf 134705544077493) (lf 9372081028500401651824)) (node (lf 999903581619609742) (lf 999913480378695822) (lf 3514795) (lf 1157552658723962918)) (node (lf 1417261) (lf 135804250415303) (lf 9371864807339775852568) (lf 747687707492532260)) (node (lf 8120639513) (lf 1826977) (lf 8043618185729653817398) (lf 91270471270436)))) (node (node (node (node (lf 1597575) (lf 137449960325156) (lf 1597575) (lf 1597575)) (lf 12685107381) (lf 15638241445) (lf 9372080996614564446262)) (node (lf 10035389090458612408328) (lf 7896134315035445444742) (lf 9372063017957968363734) (lf 91270270779430)) (node (lf 1026915284316102788) (lf 5772050515) (lf 3391821) (lf 1107994370789785670)) (node (lf 3288670225) (lf 16711885013) (lf 9150368779262130241576) (lf 108861987078214))) (node (node (node (lf 891803995215036551) (lf 135251071254566) (lf 891803995215036551) (lf 891803995215036551)) (lf 12819292335) (lf 65977744687144) (lf 9372026965513663807564)) (node (lf 5838725145) (lf 128107668906183) (lf 9445854497302006923448) (lf 2105486)) (node (lf 1035927981531652230) (lf 5704933445) (lf 1144046259834699888) (lf 1157560360539963508)) (node (lf 434213) (lf 8389369933) (lf 9372080988917983051816) (lf 13154500676))) (node (node (node (lf 7379382255801213173892) (lf 9076843034835289964626) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 2105529) (lf 13577380161131920359472) (lf 9372026969911710318676)) (node (lf 837756402579759250) (lf 1495245659191222340) (lf 8523833463) (lf 747687708901818404)) (node (lf 101716168319113) (lf 1761367) (lf 6641584554839210524696) (lf 9224110701968642834440)) (node (lf 974903) (lf 17114587355) (lf 9372026949020989390894) (lf 1125991176643493926))) (node (node (lf 87420906365063) (lf 7822338331541218279556) (lf 9150688575524852891828) (lf 738678858701897736)) (node (lf 1319071) (lf 5436465169) (lf 3408145) (lf 1107976778603741222)) (node (lf 11879686309) (lf 135804653068487) (lf 8043492070646436053020) (lf 11007000612)) (node (lf 16711622839) (lf 1810593) (lf 9150485880549023481910) (lf 7305793448880598712356)))) (node (node (node (node (lf 11074084997) (lf 107763280150566) (lf 11074084997) (lf 11074084997)) (lf 12685058221) (lf 1099005867796758692) (lf 9371873833230728282170)) (node (lf 7674638256168252850316) (lf 1646665) (lf 9372063017957162926262) (lf 1319052)) (node (lf 29689901285415) (lf 118211795902611) (lf 3408241) (lf 14094180434)) (node (lf 11879702697) (lf 1794139) (lf 9150404808059149271080) (lf 882795696448110628))) (node (node (node (lf 40134926016521) (lf 115461874925636) (lf 40134926016521) (lf 40134926016521)) (lf 17114325167) (lf 136904835670185) (lf 8855401038958056620110)) (node (lf 204809) (lf 128107668906181) (lf 69827377979451) (lf 91270270894118)) (node (lf 57727112241161) (lf 134704738771155) (lf 7895891089861657165840) (lf 738667313829806088)) (node (lf 134702591025317) (lf 14832853197) (lf 9371927868729675431980) (lf 15570419816))) (node (node (lf 7379454317793767399556) (lf 9445588753034933305504) (lf 16443662547) (lf 9372026971011221946454)) (node (lf 981886983952621714) (lf 120960239378572) (lf 1056889) (lf 11007172644)) (node (lf 8560118009301034123428) (lf 65426781003847) (lf 7822230218754297856024) (lf 9076545756577952743432)) (node (lf 104465954168998) (lf 14967038111) (lf 7896026217641687826484) (lf 1044943975536721990))) (node (node (lf 113810124955783) (lf 1630279) (lf 69827109511255) (lf 891801246032773128)) (node (lf 1351717) (lf 7583965201) (lf 3391773) (lf 1157533969039278148)) (node (lf 846773498580074636) (lf 1108004270019068102) (lf 9372026939125384740892) (lf 882796795825520678)) (node (lf 12416524441) (lf 2105553) (lf 8855364996966898057270) (lf 9002893903664964468772)))) (node (node (node (node (lf 13221798021) (lf 7748524314949199642662) (lf 13221798021) (lf 13221798021)) (lf 16980091053) (lf 16577781959) (lf 9150512912042392404040)) (node (lf 14094123155) (lf 57729259970569) (lf 113643749955258445950943288) (lf 17248239758)) (node (lf 100617059377319) (lf 133605361377491) (lf 3408249) (lf 1157562557281550418)) (node (lf 11879686289) (lf 138003676356819) (lf 9371846801737359360040) (lf 1107975677817045028))) (node (node (node (lf 110512261111943) (lf 9076897070334237114436) (lf 110512261111943) (lf 110512261111943)) (lf 1564849) (lf 9150634525732254580904) (lf 9298140911126400680014)) (node (lf 972878685320454280) (lf 7969930299079227113608) (lf 1144052860663513306) (lf 141302814687336)) (node (lf 97318121824421) (lf 134704738771141) (lf 9371765723749927010320) (lf 1044919785072951304)) (node (lf 134152768102564) (lf 14832803997) (lf 9150404811357684154414) (lf 1108019658282156148))) (node (node (lf 95118293049477) (lf 1613893) (lf 2007157) (lf 9372063002007264231514)) (node (lf 990895282853224602) (lf 778319) (lf 2105585) (lf 882796797234806822)) (node (lf 12483674284) (lf 7986733143) (lf 7896026202248525037592) (lf 90169484083236)) (node (lf 1107989974287311014) (lf 1827037) (lf 9298140896832749518900) (lf 16375824500))) (node (node (lf 927828394321764486) (lf 5772001351) (lf 69277286588502) (lf 1044923633363648520)) (node (lf 3489988645) (lf 14027448465) (lf 3391789) (lf 17248583748)) (node (lf 11745419407) (lf 8120901717) (lf 6715425577628246376478) (lf 1107976777194455078)) (node (lf 16845873339) (lf 1990885) (lf 8855401025763917086774) (lf 9076689887159191650340))))) (node (node (node (node (node (lf 1204357) (lf 9224416962136467374116) (lf 1204357) (lf 1204357)) (lf 4094124061) (lf 133056343867586) (lf 9150666024534118629430)) (node (lf 1225005489071464456) (lf 118210990497927) (lf 136905775308983) (lf 10805690508)) (node (lf 125906229502117) (lf 14027399313) (lf 3424585) (lf 13288874054)) (node (lf 3288719377) (lf 16711885015) (lf 9372080983420424912926) (lf 15570403432))) (node (node (node (lf 11208351879) (lf 9076743931454231822374) (lf 11208351879) (lf 11208351879)) (lf 12819325111) (lf 66528037642281) (lf 9372026963314640552008)) (node (lf 3489890328) (lf 128106595147973) (lf 136905775456473) (lf 115459526606930)) (node (lf 1035927981531660455) (lf 8929206034056095482002) (lf 3506557) (lf 17248977012)) (node (lf 475188) (lf 1126021967399051418) (lf 9150566937645734903848) (lf 1125991175838187558))) (node (node (node (lf 110512261177481) (lf 135253218738246) (lf 110512261177481) (lf 110512261177481)) (lf 2105533) (lf 7583948847) (lf 9372081009808703979598)) (node (lf 120409073885339) (lf 6040436812) (lf 139105067245789) (lf 135250266038390)) (node (lf 128105521160359) (lf 1098997070630109380) (lf 6641539518842936737816) (lf 8560027915313891016712)) (node (lf 516151) (lf 6375989279) (lf 9150548926545760272430) (lf 882796796765044774))) (node (node (lf 918828892453732493) (lf 117111478853765) (lf 9298276040563618513108) (lf 9372081032898448162936)) (node (lf 270365) (lf 122059751022734) (lf 3547567) (lf 11141390374)) (node (lf 1351112876781576228) (lf 122609976631495) (lf 8043744270026546003992) (lf 882795696313892900)) (node (lf 12416639157) (lf 1810649) (lf 9297996782744185028662) (lf 9002758795676143108132)))) (node (node (node (node (lf 1597587) (lf 9076897052742051069988) (lf 1597587) (lf 1597587)) (lf 12685107373) (lf 16443547845) (lf 7896134307331279798330)) (node (lf 79724190736521) (lf 8486430125394151096454) (lf 9372063017957968363702) (lf 115459526590546)) (node (lf 1026919682362613892) (lf 6040485971) (lf 3440993) (lf 1157560357452955718)) (node (lf 7583703081) (lf 14564368537) (lf 7379517376979811090472) (lf 127553684750440))) (node (node (node (lf 1122313) (lf 137450094542886) (lf 1122313) (lf 1122313)) (lf 12819292319) (lf 128108608430249) (lf 9372062994310682837068)) (node (lf 5838921753) (lf 128106595147913) (lf 9445854496202495295672) (lf 141303619895412)) (node (lf 1384489) (lf 7852433491) (lf 1144052856904466556) (lf 1157562559563251828)) (node (lf 7852171301) (lf 6241755165) (lf 9371765739143089799212) (lf 1098986070748332100))) (node (node (node (lf 7379454313395251101828) (lf 134154512400466) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450145) (lf 140753663295664) (lf 9372081013107238862932)) (node (lf 981871590655615122) (lf 114912724033677) (lf 1153061709118423230) (lf 882795697723179044)) (node (lf 128105521160357) (lf 5973401683) (lf 6715371531134182948888) (lf 7231871349203642138632)) (node (lf 7986405415) (lf 14967070879) (lf 9372062977818008420398) (lf 1044942876025094212))) (node (node (lf 96216999387271) (lf 8412634141899923931268) (lf 9298262528114529304756) (lf 747686057956655112)) (node (lf 1319069) (lf 7583965261) (lf 3440913) (lf 1157560355305472038)) (node (lf 12684992677) (lf 9076798002144061571270) (lf 6715425576528734748700) (lf 1098968478428069924)) (node (lf 12416622761) (lf 1777873) (lf 9371846809433940754486) (lf 7748515306650433257508)))) (node (node (node (node (lf 13221568645) (lf 9002893904764476096550) (lf 13221568645) (lf 13221568645)) (lf 12685058205) (lf 16577798375) (lf 9372080998813587701818)) (node (lf 7674638256168252850312) (lf 57729259987013) (lf 9372058511608756486326) (lf 2105484)) (node (lf 3087335463) (lf 133605361361107) (lf 3441009) (lf 17248698450)) (node (lf 11879702673) (lf 8255135827) (lf 9371765736944066543656) (lf 1044925283033743396))) (node (node (node (lf 40134926082057) (lf 127556503011396) (lf 40134926082057) (lf 40134926082057)) (lf 516145) (lf 9150666052579048063176) (lf 9150548944137946316878)) (node (lf 101165808427144) (lf 119310502109321) (lf 68727731871803) (lf 141298385502246)) (node (lf 57727112224777) (lf 121510330785989) (lf 7895918111459421437968) (lf 9396355080)) (node (lf 103366442524836) (lf 16980353243) (lf 9372026947921477763116) (lf 16375726196))) (node (node (lf 112709673787525) (lf 1614019) (lf 16846348531) (lf 9372081014206750490710)) (node (lf 1279072875734892573) (lf 990906280989720716) (lf 2105599) (lf 17248321572)) (node (lf 8560118009301034123400) (lf 5839151175) (lf 7896017195049270280216) (lf 115457848393736)) (node (lf 1107989974287311014) (lf 17114587343) (lf 9371765743541136310324) (lf 13288816710))) (node (node (lf 113811198697607) (lf 47834058006599) (lf 69827109511223) (lf 1157533965012746248)) (node (lf 29140078370853) (lf 14027448525) (lf 3490077) (lf 1044942876494856260)) (node (lf 1433647) (lf 1108007568621101254) (lf 9372080982320913285148) (lf 945847190608822310)) (node (lf 16711622825) (lf 1712289) (lf 9150512902146787754038) (lf 9076680879959936892964)))) (node (node (node (node (lf 882795696314450053) (lf 8560181054193896308774) (lf 882795696314450053) (lf 882795696314450053)) (lf 4228341791) (lf 16577781927) (lf 9371873840927309676616)) (node (lf 3557007385) (lf 99135754527527676485877768) (lf 113643749955258445950812216) (lf 90170759168036)) (node (lf 96218610196615) (lf 8929206034056162730178) (lf 3424633) (lf 17248878696)) (node (lf 16174686381) (lf 122610245066907) (lf 9371864816135868874792) (lf 1125990076326559780))) (node (node (node (lf 92918464454789) (lf 9076743949046417866822) (lf 92918464454789) (lf 92918464454789)) (lf 1564833) (lf 9150666052579047833768) (lf 9371927887421373104206)) (node (lf 972878685320454280) (lf 8560262142083443769480) (lf 1144052860663513274) (lf 1319066)) (node (lf 101716168335525) (lf 134705007206597) (lf 9371864802941729341456) (lf 1098962980601495560)) (node (lf 134153036538020) (lf 16980353229) (lf 8855337970971087274030) (lf 1126034056791670900))) (node (node (lf 112711552966797) (lf 5637734469) (lf 68727597867093) (lf 9372081016405773746266)) (node (lf 990895282853224588) (lf 114912858267791) (lf 3416479) (lf 891803996489564198)) (node (lf 1425580) (lf 7986667591) (lf 8043600154838469885976) (lf 108861181755462)) (node (lf 135252682399910) (lf 1827033) (lf 9371927873127721943092) (lf 7231871364596804927524))) (node (node (lf 927837190414786694) (lf 118211393167559) (lf 69277286588470) (lf 1157552656710696968)) (node (lf 3490021413) (lf 14027432137) (lf 3440961) (lf 1098986072023400516)) (node (lf 12819226767) (lf 8120901705) (lf 7896017198347805163550) (lf 1125991175703969830)) (node (lf 12819325083) (lf 1876163) (lf 9298122883533751631926) (lf 115459727441956))))) (node (node (node (node (node (lf 1597573) (lf 134151425392676) (lf 1597573) (lf 1597573)) (lf 8389107757) (lf 16443580645) (lf 9372026953419035902006)) (node (lf 1225023082331373585) (lf 118211393151111) (lf 135805995245751) (lf 17248141452)) (node (lf 810742502202318980) (lf 1728595) (lf 3457353) (lf 17248600134)) (node (lf 3288702993) (lf 14564384921) (lf 7379481348182792060968) (lf 16375709812))) (node (node (node (lf 13355835527) (lf 127554489745446) (lf 13355835527) (lf 13355835527)) (lf 12819325103) (lf 62129453998121) (lf 9372081006510169096264)) (node (lf 5637570584) (lf 110514274869385) (lf 136905641238745) (lf 141302814589032)) (node (lf 1035923583082487942) (lf 1744981) (lf 3383707) (lf 17248993398)) (node (lf 475190) (lf 6241869901) (lf 9298239969427482083368) (lf 945863683417456708))) (node (node (node (lf 110512261243017) (lf 137452242026566) (lf 110512261243017) (lf 110512261243017)) (lf 1515697) (lf 8523472943) (lf 8855419056655101018196)) (node (lf 102815008776339) (lf 1679437) (lf 1153060609606779068) (lf 141303754211446)) (node (lf 128104447402121) (lf 1098999269653364932) (lf 7379409281792660979736) (lf 90169080578056)) (node (lf 450599) (lf 14967070935) (lf 9371909855430677545006) (lf 891803996019802150))) (node (node (lf 918828892453707908) (lf 117111747289221) (lf 9298276040563618513076) (lf 141296774742024)) (node (lf 270361) (lf 999913480378695822) (lf 3383707) (lf 17248337958)) (node (lf 164930771091501) (lf 135804653068499) (lf 9372026936926361485336) (lf 945846091097194532)) (node (lf 12416639145) (lf 1810641) (lf 7896107283534492270646) (lf 9076545771971115532324)))) (node (node (node (node (lf 106662426886276) (lf 7748515307749944885286) (lf 106662426886276) (lf 106662426886276)) (lf 12685107357) (lf 16443547813) (lf 8043708259921224646714)) (node (lf 97316511015053) (lf 8486466154191170060422) (lf 9372063017957968232630) (lf 141301338177618)) (node (lf 1026919682631049348) (lf 6040502355) (lf 3473761) (lf 1157562556476244038)) (node (lf 7583703057) (lf 16711885001) (lf 7896026211044618059816) (lf 1261710))) (node (node (node (lf 22541666230281) (lf 9076897053841562697766) (lf 22541666230281) (lf 22541666230281)) (lf 17114325175) (lf 136904835899593) (lf 9372081008709192351820)) (node (lf 5838921759) (lf 128107132035269) (lf 2056315) (lf 141303754113142)) (node (lf 22542605918217) (lf 7852433477) (lf 5829855753602429288464) (lf 1157562559697469558)) (node (lf 958517) (lf 8389369885) (lf 9371864818334892130348) (lf 13288718406))) (node (node (node (lf 7379454317793297612932) (lf 134155988795496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 2105521) (lf 16577896691) (lf 9150666042126304673878)) (node (lf 981886983952629915) (lf 121509793800333) (lf 2105473) (lf 1044925284308811812)) (node (lf 128104447385737) (lf 5973401671) (lf 7895963151853741735960) (lf 7305658325498614562824)) (node (lf 135802102669479) (lf 14967038159) (lf 9372080992216517935150) (lf 13154598980))) (node (node (lf 113810124972175) (lf 8412670170696942895236) (lf 9298276040562678857908) (lf 882794046778015752)) (node (lf 1319065) (lf 7583965257) (lf 3457297) (lf 1157562554328760358)) (node (lf 11611185293) (lf 999917878962176198) (lf 9371765730346996776988) (lf 1107975677682827300)) (node (lf 12416622745) (lf 2105561) (lf 9371864823832450269238) (lf 8560172045895129923620)))) (node (node (node (node (lf 11074117765) (lf 9076680881059448520742) (lf 11074117765) (lf 11074117765)) (lf 16980091061) (lf 15638257863) (lf 9371864833728054919240)) (node (lf 7674638256168252833928) (lf 40136939708425) (lf 2039929) (lf 137449759146106)) (node (lf 3624206375) (lf 120410819158163) (lf 3482023) (lf 1108000967859552338)) (node (lf 16174686383) (lf 138003542139091) (lf 7600959370658021179432) (lf 11007016996))) (node (node (node (lf 39584029343753) (lf 9003056050843736145988) (lf 39584029343753) (lf 39584029343753)) (lf 96718788214909369626001440) (lf 9150666052579048063144) (lf 9298122896727891165262)) (node (lf 118757994471560) (lf 128106595131529) (lf 69827243499579) (lf 108862456938566)) (node (lf 57727649128457) (lf 134705007206611) (lf 7895963147455695224848) (lf 738668413341433864)) (node (lf 1098981675520925860) (lf 14832853149) (lf 9372080991117006307372) (lf 16509943926))) (node (node (lf 95118293082253) (lf 1630403) (lf 16577880275) (lf 9150666044325327929434)) (node (lf 103914386186381) (lf 1695823) (lf 2105597) (lf 1157559255659610148)) (node (lf 8560118009301034107016) (lf 7986667603) (lf 8043591147639215128600) (lf 9076743914961557405704)) (node (lf 135252682408119) (lf 14966972575) (lf 9371864822732938641460) (lf 15570518120))) (node (node (lf 113811198828687) (lf 5235081287) (lf 66528440148023) (lf 945844441561317384)) (node (lf 28590255439909) (lf 14027448521) (lf 3359007) (lf 1157552660737228868)) (node (lf 11879702695) (lf 1108007568553951430) (lf 6715371534432717832222) (lf 11141218342)) (node (lf 1531963) (lf 9445732885817342951584) (lf 9371873831031705026614) (lf 9224254832549881741348)))) (node (node (node (node (lf 9597689991) (lf 108862791794726) (lf 9597689991) (lf 9597689991)) (lf 4228309039) (lf 15503777959) (lf 8855419050058031251528)) (node (lf 5704491033) (lf 99135754527527676485861384) (lf 113643749955258445145505848) (lf 141298385403942)) (node (lf 100617059360903) (lf 8043744303020015894674) (lf 3449251) (lf 1157559260223012968)) (node (lf 11879653521) (lf 138003407855771) (lf 7896134297435675148328) (lf 1044926382545371174))) (node (node (node (lf 110512261111941) (lf 9003056051943247773766) (lf 110512261111941) (lf 110512261111941)) (lf 2105535) (lf 9150666052578913616040) (lf 9150666037728258162766)) (node (lf 87421711769747) (lf 8560262142083443753096) (lf 1144052860663316666) (lf 2105498)) (node (lf 92919941079177) (lf 9003002018649834406084) (lf 9372026932528314974224) (lf 1107970179856252936)) (node (lf 1098981675520925860) (lf 14832738461) (lf 9150485876150976970798) (lf 1126035156303298678))) (node (node (lf 774704907479523460) (lf 5637767237) (lf 68727597867061) (lf 9298276037806919712880)) (node (lf 1288081174635479071) (lf 122609439662223) (lf 3449251) (lf 1157533967026012198)) (node (lf 1523884) (lf 119311441748167) (lf 9371765728147973521432) (lf 127552879427688)) (node (lf 8120639541) (lf 1827025) (lf 9372026952319524274228) (lf 7305658340891777351716))) (node (node (lf 927837191354318991) (lf 127007486189767) (lf 65978684325942) (lf 17248092168)) (node (lf 99517413531813) (lf 16174948557) (lf 3473729) (lf 1157559257807093828)) (node (lf 105015105872015) (lf 8120901657) (lf 7379517371482252951582) (lf 13154484292)) (node (lf 16845889723) (lf 1990887) (lf 9371909859828724056118) (lf 9002956954059747770404))))) (node (node (node (node (node (lf 1204359) (lf 135250937036836) (lf 1204359) (lf 1204359)) (lf 8389107741) (lf 15638241477) (lf 9372062982216054931510)) (node (lf 10035389090458612408328) (lf 8486466157489772093634) (lf 140204310323415) (lf 10805788812)) (node (lf 1026919682631073957) (lf 50033618231379) (lf 3539273) (lf 1157559257941311558)) (node (lf 7583703085) (lf 14564368585) (lf 8855220874082240544808) (lf 107762475450436))) (node (node (node (lf 13356032135) (lf 134151559610406) (lf 13356032135) (lf 13356032135)) (lf 12819325087) (lf 66527500509225) (lf 8043735291414593568844)) (node (lf 3691241497) (lf 128107132035271) (lf 9445854497302812229816) (lf 1319054)) (node (lf 1035927981128999046) (lf 64327135158341) (lf 1144026468625399884) (lf 17249026170)) (node (lf 1482805) (lf 6241820701) (lf 9372026945722454507560) (lf 1044942875219787844))) (node (node (node (lf 6198790635083801870468) (lf 127557442535506) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1515681) (lf 8456355886) (lf 9298140914424935563348)) (node (lf 120409073868947) (lf 5436448837) (lf 1153060609204125884) (lf 141304022646906)) (node (lf 97318121808009) (lf 1098999269854716100) (lf 8043492068447412797464) (lf 9076536749378697986056)) (node (lf 7986405415) (lf 14967070927) (lf 9150666020136072118318) (lf 11141333030))) (node (node (lf 7527046286980976582788) (lf 8412670172896167502018) (lf 9298276040563618382004) (lf 88521021915144)) (node (lf 270353) (lf 7583965263) (lf 3375377) (lf 1157559255793827878)) (node (lf 1351112876781576228) (lf 135804116164807) (lf 9372080980121890029592) (lf 1044925282899525668)) (node (lf 12416639129) (lf 2105565) (lf 8855337975369133785142) (lf 9224119724561060380708)))) (node (node (node (node (lf 9463472261) (lf 8560172046994641551398) (lf 9463472261) (lf 9463472261)) (lf 16980091067) (lf 15369543845) (lf 9298086856935755857978)) (node (lf 114908697059469) (lf 8486466157489704943750) (lf 9150697582724241866934) (lf 141302814572648)) (node (lf 1368103) (lf 120410953392339) (lf 3539297) (lf 1157552661676752978)) (node (lf 11879702701) (lf 14564270233) (lf 8855256902879259574312) (lf 747687707626749988))) (node (node (node (lf 40133852274697) (lf 108864805060676) (lf 40133852274697) (lf 40133852274697)) (lf 12819226783) (lf 128108474212521) (lf 8043744299713359953998)) (node (lf 5771804696) (lf 114912455598217) (lf 69827377979483) (lf 141304022548602)) (node (lf 57727112241189) (lf 119311307530437) (lf 6715299469142098378768) (lf 78074721927176)) (node (lf 7852171301) (lf 14832853205) (lf 8043735273822407524396) (lf 14094024786))) (node (node (lf 7379454317793767399558) (lf 2105505) (lf 16846332147) (lf 9298239994716249522262)) (node (lf 981886983818403986) (lf 120960239378628) (lf 1056893) (lf 1157552658589745188)) (node (lf 6789194545579406164104) (lf 6376054867) (lf 6715425574329711493144) (lf 91268592222216)) (node (lf 135802505322663) (lf 17114587351) (lf 7822239241346715402292) (lf 1107993270808395844))) (node (node (lf 96217938911367) (lf 8412670172895966150788) (lf 2023543) (lf 1157532865501102088)) (node (lf 1319057) (lf 5436416017) (lf 3522833) (lf 891820489163980868)) (node (lf 12684992653) (lf 1108007568621101266) (lf 8043744272225569259548) (lf 1125990076192342052)) (node (lf 16711622837) (lf 1777825) (lf 7896134305132256542774) (lf 107763145932836)))) (node (node (node (node (lf 13221601413) (lf 9224254833649393369126) (lf 13221601413) (lf 13221601413)) (lf 12684992669) (lf 15638257831) (lf 8855365006862502707272)) (node (lf 14161240211) (lf 57729259986953) (lf 66528440393833) (lf 10805788814)) (node (lf 3624255527) (lf 133604958691475) (lf 3375481) (lf 1157560358258262098)) (node (lf 11879686313) (lf 121510733439131) (lf 8043681228427855724584) (lf 1098968478562287652))) (node (node (node (lf 39585103151113) (lf 134153572876356) (lf 39585103151113) (lf 39585103151113)) (lf 1564857) (lf 8855486620552901755048) (lf 9371909873022863589454)) (node (lf 118759605141657) (lf 8560262142083443769540) (lf 139105067032763) (lf 127554154610792)) (node (lf 89464347826477860678582280) (lf 134704470319301) (lf 7896026197850478526480) (lf 882790198487318536)) (node (lf 134153036562613) (lf 14832804045) (lf 7896026214343152943150) (lf 16778379386))) (node (node (lf 112711552868493) (lf 1728707) (lf 16846315731) (lf 9298239996915272777818)) (node (lf 121506572230797) (lf 647239) (lf 2105593) (lf 1157560355171254308)) (node (lf 12550791341) (lf 6376054855) (lf 7379517368183718068248) (lf 10335928460)) (node (lf 135252279746726) (lf 106390194915959185433296928) (lf 9150566944242804670516) (lf 1108013062017695848))) (node (node (lf 783713206245908614) (lf 5771952199) (lf 69826975031351) (lf 1157540562082611208)) (node (lf 2953117733) (lf 16174948559) (lf 3424553) (lf 13154656324)) (node (lf 12819226791) (lf 8120901719) (lf 7895963155152276619294) (lf 1098969577939697702)) (node (lf 12685107355) (lf 1892581) (lf 9371900852629469298742) (lf 108862657576996)))) (node (node (node (node (lf 11208302727) (lf 9076689888258703278118) (lf 11208302727) (lf 11208302727)) (lf 4228309023) (lf 1908841) (lf 9150566955237920948296)) (node (lf 5704687641) (lf 114912455614661) (lf 113643749955257345633878072) (lf 107762945212484)) (node (lf 127005875364007) (lf 8929188018558074372242) (lf 3473785) (lf 1157560359734657128)) (node (lf 16174686377) (lf 1126021967399051474) (lf 8855364989270316662824) (lf 11141234726))) (node (node (node (lf 92919001391241) (lf 9076843028238220197958) (lf 92919001391241) (lf 92919001391241)) (lf 1548473) (lf 8523751503) (lf 9372026966613175435342)) (node (lf 102814874558611) (lf 6107553869) (lf 1144052310303523002) (lf 134151224377460)) (node (lf 128104447402149) (lf 990910679573217476) (lf 9372080975723843518480) (lf 6125057697579801018376)) (node (lf 1499191) (lf 6376087639) (lf 7896134300734210031662) (lf 882795697253416996))) (node (node (lf 918820095555379332) (lf 117111747322053) (lf 66528305913909) (lf 9372063014101892137072)) (node (lf 999903581619609754) (lf 122059751022790) (lf 3482023) (lf 1044926383820439590)) (node (lf 1523886) (lf 135804250415315) (lf 7896107267041817853976) (lf 1163404)) (node (lf 8120639529) (lf 2105567) (lf 9372080995515052818484) (lf 7748380198661611896868))) (node (node (lf 927837191354310790) (lf 113812943986823) (lf 69277219209270) (lf 1157559253780561928)) (node (lf 95119098552453) (lf 14027432081) (lf 3522881) (lf 1044943976006484038)) (node (lf 855780697969049742) (lf 14564384981) (lf 7896107270340352737310) (lf 13288702022)) (node (lf 16845856923) (lf 1892547) (lf 8855419040162426601526) (lf 127554355527716))))))
set_option maxRecDepth 524288 in
private def p16595 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x134c26b84d90cbe07841be84cd07e20fb427b851b0de20aec20f8137093a043c237862a8de30094332467d89a61364456856507be093c124823d003a19ce00f80e10b0219be05381d100b518ae26c84d307da0f7c124823d06e60764314c6510156016a30ac4d909a60fc4127824d00420a0c04986230a7a181e01786648c0b0fb41278249001e02ea2d5c67f052a1bf22c9c4250b251576011800c88b7157422d86f1052e1bd2169c6e7049208f40e882d28b3313642698599084216aa2ccc4d909a6166431145fd849a09244494449884611222fbc4f501b917d626b84d3089a12241a483088bdb092411e81d50e4a17ae0e4805a8bab135c26984190915174e126824300be05c22aec45b053215722d6c7050e260d4439245038e4a092411e85028b57109c2d3459b881a042a29cc5a9084214e22ccc4230b31164e018867a8adb135426984d70cc6136433083f107da0af43128421005e19ea2b0c24d0492090c11e801f1111157614a87008a77136426b843b09a6197c2b285a70c46109c29cc0330cf5149e26c84d707e20fb41268249029e0ae420b84328a3f092412181b28a230ad4135450589b2135c20b814508690b4e0e2805a8203134c12181010da609241694449805a19ea169c1b303521752080c4d309ae18ac26c86290d260054080859b08460b4c08484090e350b4e0b6869282031a4c00a80f109a6149c26b862b09aa18b426c8629099a0b4c30a82ed0842059c2d680fd02021754135845d030e1c742828432830f135c26a83ed07ce11941bc8451067d059e0c3820502ce112428884f885a7134c28f804305a614ea28fc24f09a60fb4124867d017602c42b042d381021a4c00a82d28a2b0fc41f6824d049200e4446451387e2093c12680430129143626a84d3038e1cb425d81ff10c1142620484d909ae105c09f84348a07140c3724505849208f420b84130dce1ca4281c1d309e3071c02d44db812e0d02236c00f02e1119e0338692887b136426b871d0daa053421dc43d07ee10ea22dc6730cde0a4c33d43a9893e0a7428f85150a090de623683f908cd0b9e00a800c85b3004c0aa42c9849a09240a8815302070044428405b89b2135c26984cd07da0f9c302860700b617ac176837b08420b6417381030b56061c224851309ba140c16483a90539040e26982e709b2181426b860700b617ac21084d50c120924121837908ba174c38d81bd09b2135c08180fd08790ea612c834686f30b9c3914377829a0422173c4d309b2181426b860700b617ac210837b05da13341f6824f0492116417385ab030e112428984dd0a36127c0f080b70ab90b9e173840509ae135426c805b08660ff4232843d0492090c44042d989aa134c30484d70c0e17dc22d805b05ce0b6439142e789a61364302805b0bd6135c30384210e350b6626c84d709aa101423183fd08650b4e0b6806080b7016c164c02b09a60fb41278249017602c42ae416588a2100a02dc67d09a6136430284d70c0e0b4c2118593083e135430484cd11620114021855d0a7203941be82f100b617b41d4808909d213b426d84df0a12143416483d704b20b642fa884f0bfa12341ac872480b7134c26c860509ae181c16984230b26010c29c80450aba22c434984d309b2181417880e509aa182404484e909b613c427c82e70ada016c2d5820502c90b9e26a84d30c120eb410380d285a7134c26b860709b2181426a8609099a19f438d82ab056a22c4169851309ba146c45982e70bee116c1bc849e85cf134c26b86070cfa22cc38d82ab0e0a0a44173837704ed22ce0ef81e10b2601142ae42e78cfa1c6c15582b509a6136430288b105a6144c26e851b09ae181c26683ed07ce127c22c834685a7134c26c8605099a0fc41f383df08920bac17382f10bda17d429c82d301160b92458c18b031a164c0218538915f06341788088910303f40d9451991021462456c3ed049e092405b48ab87ce093c12180da91530b5c38648a787e20fb400b800f057922960e281169147025c00644d1832e03f40a743bf89a20ddc1df83d691430954147489f87be0b9205fc0bf0019227607580d88427084c07580c101b1226e227840291330e1c1a042e184a60f1c1708897875e0ec413742e185ea0b841fa489584a609b2449c0fd02a900a624680290916100422a800d05060db2448c1c90ab1223e226848a85c30a84170448d891a0ff424844e389c6143a446c153004e0aea445c40704d92226076834f07da0942443c43108c522162298402816703b4059488381d203b42a0434f81da02e2014c3ff08361064014800c86970d3c1a583d6850f095414348818a4213c2288c5210a2121fe12982a3050d21f60b6805c90f71034201487986ce123a431c45510c521de00e807890e7004c006460389b2135c21284270c05218626a84d310e612f425c845303ea218439248758492090c0db487387ce0f7c43383a08be3111422085f090e311740d1486f836e177a436c4d909ae134c3038603087e17ca435c2a3086521a60b9811690cf13542698457097607d40e281a490cb005c006486389ae134c124823d03a2122a430c1c70349217e26b84d50492090c0d9846490bb06ac0d1485b8116007403d485988ee172a42bc4750c812156012800c90a7135c26983670911214600e800c909f0fc41f6827b056d) (q (ReplayFast.packedGroup 6 0x26c2d4803f0acd1386206840509aa134c26b866300d2010c11985a908c2108c2ef84df81e61b3a26ec4d509a6135c3318069049a09244538605001e18942b381550a7108ce1218249081a135426b823289a3103420584d509ae0fb41f3824904860cfc11944c18dea0ca4387449d88a2217a242c4d509a60fb41ef836d010610ae10f86088787113420283ad8826100a177c42b08050a3e26a84d309ae198c034824d04920a3c177801f003a05442d484230d490bbe03484d509a60fc41f6824d0492055415d85a90b261892147c4d509a6135c3318069049e0fb41268249004e00840a880b90b5211242b3426189aa134c1f683df049208f41b781d50ca602b402d423383660de2110c25500260a941354137881604da10fc4d509a602ac329421d861a1c5a103c25507e20fb41478289082a0af2102c4d909ae105421a4189854a01320b1c40b0805034e26a84d3089e12ea042c41d02fd01ce152804a80d3136426983e7049e090c034807301b615c2039c0e309aa134c26c8661075a081c06984d309b222b42b2807308b2026c43a85dc80e713cc270852300e5020e124823d03a2106c0ea407389aa134c26c807280eb103c13640738cc2081c1d684cd098101a626a84d309b2135c04285dd010601d42c08069115a15942948249047a02a4053865100b60754242809b0ae20624006809700e6058c205846483130f9c127824301b1021604280830492090c43a81b3081a05b408440858492090c0d981b701fa1164042418189ae134c447413789ae135419b845108c5021626a84d309b219842d9820500ea160404284d70cbe22b42b281e106fa03942668249047a04dc08c85c90442060411a84fb09ba146c24d846f03a904de26984d900ea16044568565014e016a041c4d309b222b42b2824d0492090c00a800f002e020c09b8155080a06cc0c3408389a613641f683e70492090c0414137802e003c45684d909ae0fc41f6853b114e0ae420a8405086901d6124823d00ea0754042806909a61364456856509aa198429484d70cbe0fc41f682490486106c09b800d10ca005400781b30bba11740b1845510a60ae4311853b08b6149c20281858b561c1a0b1c4d709aa0fb41f38073067e0de209bc4d309b208f41ef824f01be11bc26b865f115a15940f0837d01ca135433084cd017a025c2b88073075a081c22c80d30a32126a03ac08509a61364456856509ae01d420d848b089a1154039c4d309b20fb41f38249048606dc1a0807280eb016c042806909a6135c26c865f115a159426a86610a5209241218163001a00540078017026e06cc23a85dd0ca211741f683df049e0934124823d01c20dcc20e81270252055403a828b085e061c0c1c0b10cfd058e26984d9115a15941f683df0306025c1b7816283070f7c127823d01bd02f61f3824f048602f406c413789b2134c1248243002a06cc36b81a90bb90216042806909a6136445685650a520924121800d026e06140db84d909ae135426983ed07be092411e840d03060744231805b01561944188836d0baa0dba0c2c4d909ae135426985dd030a10340c18464830b135426984d90cc2135c32f845d05a504de26984d909aa198426b865f0a3e177422e82d3115a134c26c856500d214a4042800d0a3e04dc26b84d507da0f9c126824906f2060c23284050816054419f8047012e022c34c413789aa134c26c866109ae197c2ee845d0aca0fc41f6824d0492053c2d3853b026e0de40c18465080a098415e418389b2134c1f683df049208f4226845103b20dbc31441638156194209bc6e70daa04b433f408589a61364456856509ae0fc41f683e7049a09241218015001e005c0a7853b114e0ae420a8435080a020e1a381bd00e7192404f85dc80e3101c219406989a6136403888ad0aca01cc03485810046092411e866e80e7134c26c83f107be093c1268249047a19cc049407189a61364126823d0a7a04dc038802b003a008400f80390c460bbc039841f010605fc2e4408389a6136426b865f115a15940f0837d01ca13340c1808909d618ac26e846f0a361272039c4d309b214f409b80710072188c177801f00560934124815101e2134c26c88ad0aca039426a866102da16cc102818502c6022427c852109d101c609b84d309b214f44568565031201c4311802f0cca001c26c84d30a52135c126824900460b240a7862b0812104c2194071826e134c26c853d09ae197c456856503c20df407284d50cc213341248515083e185401180710c7e0ba404185c900de16041e18073046606142d984d10bba117424f851709ca17da039c4d309ae136432f88ad0aca07841be80e5099a092411e808509d6137c26e821f00e5020e26984d709b2197c456856503c20df407284cd049208f40c1808509d6137c26e821d00e7146c02d849d08de0762038c615004604dc28a841f09a6136445685650a7a039403880730b021724110818309be02c404144df89a6135c26c865f03c20df407284d50cc2133412484eb09da137426f851b09fa127c11a845d040a177426885b28c2b134c26c88ad0aca06241f8889f09a6136431f82d70d4113de126823d023605fa0c4c4d909a60f7c127823d004a03842c086150152194209bc4d309b214f4456856501ca169c01681890cfa14ec09b84dd09d6020a09bc189005a) (ReplayFast.packedGroup 6 0xa401e83ed07e20ae400b8041807e1354269852b049e0fb41f38249048602ec06c8567001a025c44c81b70c96027c2ef403d8052135426984d70cc614ac034824f07e20fb41f383df048608f4020841f0842108c31285a9056e0114021803d0ace03842c180a90ca60db4342806711460362033c03f09aa134c12482430ae6027404d864b0bbe097c0de80fd00cd077e2b9809b0bbd010602086a5056a06be01f87230317015437c4187837a06bc2ef418180d21354269818b031a16a4021853e808301043524055807e135426983ed07ce096419680548083135c26c843b028a0fc41ef824d047a0102079c03f09aa134c26b866307da0f9c1248243037a0d1c2ef845f0c9502e639181af0da501561a3864a80530f7c11e8029003e00841f8824d00830b940bf80408053135426980290c4a093c1f883ed049a0924049853f0172181c2b3404189aa134c321804100d100a607984d309aa190c003800109aa134c03484d707da0f7c126823d088617340bf8561023a007c01385670c1200a402a40f387e20f7c13f82e48083110c2e6403f8082107c01f845909aa134c26b866309b2133412783ed07ce0f7c1248243047a060428280f30556061c06d8573115a159c0f0837d093e146c28e84eb03be144c21a841306e6076421541df81c600ac03484d509a6077a0c3c4d509a6093c1f6824906b206040158041083e116426a84d309ae198c03484cd01ca07841be849f0a361474275818703bf22bc29f418789aa134c26b8181008203cc155803f09b2093c1f683df047a022c02180e1086a160c20980a906e6194a0c0c0f3008200fc10f82a3040a10540ef803f030e010426a84d30a560fb41ef8249048608f40d9813f03a206040b2836e83bf010410f841509a61354127824907da02ec2b384d703bd087e07984d509a6093c12483ed0176159c1f882b9026e087a119c4d709a6104c244421f87da0f7c1b684d709a612140efc1dd089a12220eec4d509a6092411e828e81e7135c020803f09b210cc20984170a0501561b9821e8083135426984d70cc601a412783ed049203cc05d85670466135426984d7049e0fb4079805504860f9c02080db01b200fc29583f1057a0aec4538137001a02f406085830cb60984226841908c6122412f827b0c5a0afc32140f380aa090c1f3824f0082036c06c803f08b2135426984d70cc614ac03484cd07da0f7c124802b001e003404b80bd0b0602dc1308567089a0784231833f04b203cc31280a9054a077202ac24f09aa134c1ef8249047a22b42b38055003e00740708583014e0744304405589a61354456856709ae198c034824f07e20fb4126834b0c4a145415d85a9004a1124049853e8083135426984d70cc601a412783f1049a0154456856700820d2c0ef8625012a145429f82ed889216a2020c4d509a6135c33180550ae601a4010801d0082189421086a480830fc41f68041056d077e26984d500aa22b42b380010ae6093c1f883ed049a0bb41a586250576077c012809300bd0d2e26984d5115a159c176825909ae198c0f0845900d2133405880f285db1354269824f07e20fb412682bd0ada189429f845b004a024a02ac4d309aa135c3318069049e0fc41f6824905da015405d82bd0ace08ce31284210465015626984d500aa177c26b866300d20d2c21084230c4a16a401e80430d260924121888100b90d2e26a84d305da14ac1a5868f001e003404b86b88757003c006434b89aa134c1f683e7067e130432542ed89a6135422c84d70cc601a4266824f07da092412c82ed0c4a0d2c01580f303c20d6605b8566869701a426a84d309ae198c210824f07da092405d867b0162159a176c4d309aa01542ef857309ae198c034824f07da092402080bb0ace1a4c00b81df00ca17f42d48423046702c433d41df89aa134c1d5404189aa134c26b86630082077c0f085a9008a159a020c2a5005604dc22c84d509a6135c3318069099a0fb41ef80410ace0df417684230b52010c29f818d05e208cc24d846f06d6194c1ac834a8757097c1d4c09d0c950d6607183ab011213bc280850f06b20f5a119c06905e20634071823286970274316825f0c950bb626a84d309ae198c020856706fa0a9409b80e308b201a426683ed07be1c3c24f809d0a36192c28e825f0a1618b417583ab069607761b6865280830a94015813701c6116426a84d309ae198c03484cd0082011429f85a9031a0bc4211870f0e02077424c82338a361474275808883bb135426983ed07be11bc1a8836b0ca5015626a84d30ae600fc22c84d70cc601a4266824f07da09240d381dd030e096404d8567017600ac07980550c4903ce176842106f60ea202ac03f030e093c12483ed0176004c26a84d706f2097c02080450b36174c233403f89aa134c206840509a21a4c11984610bbe00fc2da805501e615ca147c1d5085503ce26a84d3115a026c2b3405589ba1354269852b049e0f9c121805501b214fc04b828f001900fe26984d5046611842ef840d080a1a4c26e84d10816135c331852b049e0fc41f683e7049a092412184df007e036404b800d0042007c15b815101e5137e26a84d309ae198c1f883ed049a09240aa82bd01e716a42cc84de807f1a4c206840509ba058402e84d509a615cc11984610bbe135c331806909c2189421086cf01e6))) (q (q (ReplayFast.packedGroup 6 0x106428140dd810603741f383df07460bc604b839e81bb106411e824903a6090c1ac80970402039c36380dd01b60bc21acc419047a09240e980e700b60d2c37684c90dd50d2e11e824903a6039c393805b09b2132438b8393037a17fa178c4d500b60374258860081070ff426a84d301060afe25d81ff10c21b9214dc019021106f622081168307135426986350c6e12bc3174083857e06f404184d709a60fb41ef829a8107104c1ff82f1012e0b240c18083062f039c18b425f89b2135c12f431783c21b84176c2ed062307d40d243078dda1c840e281e085e30bc40e286b285e3090c11e82010d660bb6434815e837b08f412481d307e20f7c073805b05be0a7426481bc853b08f412481d301ce0a7437542eb893a0d1a15fc3f107be1a7417282be853b136414e42bf81060afa169c6410b82110431e418d89b2134c0c685be857f13640e2829d822e17c402d423384661aba14dc08306da1232147c5ef08e618ca136c4d909ae193423985f8830f136426b84d5030d098621184250b79097e2e38587084e16ea119c23d0492074c34e86ad043f132427841af835e1c7a10dc72d0e1a13641f683df06e60d6c0e485f8840b06fc0d241e189b2135c0f086030bce108c2f441e189b2135c2c785910842162a0efc59f0b4210842ca41dd8992111a0dec8a90e1a0fb41ef837306b607242f7408789ae134c04341af899217aa0c6c637088218c2043c087031a11cc23885b6831b134c26b808700b611d42e241878cba1694213862083070ffc1f883ed056e0aec0c0c01d10e5039e0e286e481bb135402d85e1095e178a06dc4b5096600a206cc0bd0c7612c431c40c187fe0fdc00b826a817b1354269860d0c2212bc30740bb87e20f7c20e82de80a311142218068809f0144000804e8143085c033409f83320242043c5b910b2170a042c2fb07620fd2040c3030121019e07580da80ab114c1d640458026101c288404387b20f74168403f87020f3417a83f48073091411b8084805b0e1405b402989a6135402181af00521354269852b00d2093c1f38243005a00ac00e808b001a14fc01c80e7031a0bc4043857309ce036405f80bd0182149430985830cb613d410d83c101b900b601f82490486134c26a83ed005a0f9c1a3864b09ae198c02a84d309aa093c12483ed0176159c01f8182808722ac01c85728083114c25d4039805a00fc26a84d307da0f9c1248243068e192c050886e805b00b401f84d509a6093c1f683e70492090c00980170032036c0de80bb03bd00b6014803f09aa134c2958249048600b40068023036e0204169402d800e00b426a84d3049e0fb41248039056a02ec2b380430c9602740208572808700fc1f683e706820c5c188823303b900e60168407007e1354269852b09b2135c12783ed07ce092413684330682104c18881dd06b100b601f84d509a6135c331806907e20fb41248243005a00e432580430842108c31285a9057601142b3809f10dd010e26984d50072192c26b8663007e019c38e403983c200b401f84d509a6135c331852b00d20fc41f683e70842108c31285a90576097c1318039008600ac0c0862d001a14fc17580e7010e13bc280850f06820c4418a86530cb60e941df418585a209a2016c06909aa134c26b8663005a18942108029004a00fc29583ed07ce061400c8075001a136c03484d509a6135c331862508421ae2079c17902bd00b6014802509aa134c29582a5005a0064006803f09aa134c12783ed07ce092412180f3012e02dc0db8341030d03ce01f84d509a6093c1f683e70492090c05d80d901e5077e0ef856683c300fc38e84d509a6092412181b7010306b42ef402d89aa134c26b866300d2093412481550b52108c0c2402989aa134c26b866300d20934124802d005202040c586a50842108c31285a9054a05520c5c4d909ae1054038c2a300e100f620c803c810300fc04041878bbe159c04f864a830b00fc38e86cf09aa134c1248243030d022622a8232805303c4016803f09aa134c26b86630a5601a412783f1049a092412180290a7e024c048801101121894210843d0316103c1358057036e0432044c03f09aa134c26b866300d20a941558043031616a4211871c805300a4015806905e20634073802d04e2135426984d70cc6022427785010a0e0614312842106f60a6a0c2c02d007e0a94040c18b0d55019e124824300a900a634980150051015622f886e807b1154429402989aa134c01e8625049e09241f680bb0ace02040168029007e135c331806907ce01042b9809d0c960d1c151806705d900f626984d5049e09241f680bb0ace00fc26b866300d200bc10280550cfd00b601f84d509a6093c1f683e70492090c01e802d0176036c079c5670ae6026c437402d89aa134c0f0857307e20934127803d012614fc26b866300d20fb412480bb0ace03cc0c28259040a189410f802d00ce16a210fc03d0cc908161be82f1031a039c210802f01120a7427785010a0d061626984d5049e09241f680bb0ace00fc1f38347075103ce01f84d509a60fc41f68017002a0ae407981850c49078601484d509a614ac0f0800d035f005c0d741e189aa134c0f0862507e20934127803d012614fc01f84d509a6093c1f683e707be092412180bb01b2159c04b80c1005e0d041b6865b0cee192c183865283c3) (ReplayFast.packedGroup 6 0x27a23bc409029a0aac21b447586120a441a4821c87af0ad41eb41bd897e12e410781bc83b707a407a41d783b608dc0eb447382620452237c407054609aa236c40b066e098a233c1f301e91126224820688c30e541cc83f488bf102c135445b866e112e13084498006098a223c45703c11116046805c88870bdc1344441874a12f221ec44f08571014201442783920b92212c027077d100614f821287fb1054151821287af004c13643c185e609aa1dfc415077d045e0e58116877f0a8c10e43ad858a0c9413143a9870603d21d2c39106190e16129840708050df6148832511290dee149827686d70a5c13b435983ca07521a8c1b10276166a1a5c1ad03410a76207829c86470bfc0494321859a098a18fc1a708d10c7619487f081ef04cc07b431b843206f2183c1a903410bae195830885cb06ac0d0416384a6113c0b142b7881e0064131429d80320432146c44f10f50a2e152802100910616129818482cf133c0b3418980260622039c01300e50286129886480b30164050409f81de027a040c0ef010100b6076802c80eb006403a428984a6225a137c01510f909b6129888a812b03bc04a409381de024a135c25304d50246077809081c303a407040df81d2037a134c4d90895099e129826884c7094c137426184ae0c7a127c257063908d612b831a843f094c133421d84aa0a3210dc2550511084e12a828a840f095c19041e184ae0c8a05ac0ed016902de07680b6837b1354263418d89ae12aa08cc4d7095103d626b84a681b3134c26540d389aa1312022c253008902f61da8212811308d41eb84e309fd016e045807880771c1405e803b00b6036404440bd8e0a0fc41ef82df07da092411e837303aa0b5c0de8724817713242f64087837a0144043405b8106135c26983ed07be02ec05e87050076016c28483ed07be0dac05d808309b2135c26a84d307e20f9c16f82d7031a0e840ff84bb01a6057c0ae83f902c210d40958119037a1ca407a86d6831b02ec16b83f107be0b7c26a84d3097a07fc127405b87da0f7c1b583f1049208f40e9818d0e161b740e3805b05be06f4436843f08e209b20c6c0bb095a00ec04184d909ae135426981e1043e07fc25d83f9086a04ac0738114817702ec382417182e2056a05dc3df017600ec04184d909ae134c1f6836d09120fe4219829103070b5c13a40bb81761abc1f383df073e0fb41b581828177086c1f683df06d61364124823d03a60634376872d0176071c130418d847a09240e983ed07be0dac26a80e70b5a016c2fd84c9095e087209bc1f502c2057201dc03b0e0901fe0bc802300fd00ee01d813708aa020c26b84d3091203661a480c585ae09e201dc1370106135c26983ed07be00ec05ec45306da122201dc3ed07be0db409b80c50076134c26b848d07be0fc417283e7073e0b5c10281f5017a1c641a982070319031601d80d90d3900ee09b808309ae134c1f883ed07be09341248243047a0b7c1318179004604940af815b00fe01ec10080c506da1224200800d01fe00ea131c263026f04dc06c83f107da0f7c16f81e104360b5c3568373049208f40ea81bc8503004c15d424f87be0fb41b58249047a07540de86c4840f0464103403b807605520f0c3f107be0b7c26a84d307da092411e86eb0dda0b5c0e981bd06d6115c25c839d0d6506f612784d709a6078209bc3df07da0dcc06c81bd07e20f7c16f813704360b5c140428f89921c92140c28109a618dc26486ac85030d6c392413789ae134c1f883ed0dc21bac26482d700d2190424b84210dce186c09b82b68437020c124823d03aa036a0dec3ed07be0dac25683e7073e060e2d683f107be0b7c16b818281b705e4011812881b3036c06c829d07f2043c124823d03a60a3c433850d00b606f410d426185020982164c1ff02bd087e43086c681b3043c04180d9043d010643081ff09aa134c020429d853a036e041810f01b3218c13140bd817a036c26a84d301b10a76087823d04920a3c04182570806074c228886709ae0fc41ef82df043e1cb4390872b1152071c24b85f2843f0fc41ef82df021e0a74087823d0492074c10f42bf899201a2130c10f04c10a3e087823d0492074c1f683df06d6136407385ad04c20a0602d84410bf1098e04184d709a60fb41ef8249047a07441b6849084c3039c08b40f5835603d212fc35b04f1093e26b84d3049e215c02d424f88e211dc2f94233892e11f20efc4d903be08cc21384230c2d08ce26c84d70c7a109430c420789b2135c26a84d30c1618c431b86330c6a167421184b10e4107861478636835f135c0d741df89b2135c0ef40bb8e1a02ec39641af84be09842c484210b0903762d184210b2d02ee1a8871881070ff426a84d301ba12ec0ff86990106008c0bc80dd09a60ff426a84bb03fe093c1ef823d0176037c03f40dd847a020c20d824903aa020c354817902b60ffc06e8023001a105c121824d0492048407f846d02a903760038083083a0fc41ef8243047a05e40af8201018a0b7c03f408387fa135426982bf0106106420a83ff07fa03741198025059200341a581e1063e081c11e824903a606ba103c3f707da0f9c13e8263040e004417541e1883208f412481d3082a0a040d7c0e7060e07840d7434b88320f9c1ef839f06b20d2c375435986b20f9c1ef839f083213241a586ec86b3)) (q (ReplayFast.packedGroup 6 0x135e00c840f09ad11960dd846501a5139601f83cd00ea0dfc05d43df878a0f7a26cc16702fd135600a816d051e132c26a810c89af05740ad8109021a134c10484d68337105400880210335135610484d489af089426ac1910171134e08681eb0211132e0b68015051e07ac086423d804e08f225fc011027a12c225ec3b7017512c60848211021512be09f8417021212760008126891b009c4504465841e0572230c10d08bb08240ae444187ee049a217c2f305c5108e20e84ca87eb0a5c01bc0b1006d082e0af820b02b50fc61e980d8842f07dc064821702b90fb60a281de87cf132423f43df8702021218dc1ff097a12fc0ae844f0635030e10680c311390cf620e802706790e960ad822303ca0b8219ec12503ca057c11182ef85de057a193c3d101c10c5e0b7815c85df056c170c197041602e2169c13f082e10e2163c1210507088c0af427f82d2056a124c0230491094607780ed003e004409e8046849b03bc074824982f201da121c0e901da09e408a80ab015a150211ec41d0425086624181da840b0e0c08c41bb8432034a0dcc42f05dd062e204810682cf056c112815c8223019402f8199012500a6014849c820300a423040858052021201fc029007d037601482e0817700a41fa40b980520942043c1bb047e06e2041c1f502bd01a600b82ce8083025c1ce80ca807b022c024403b83fe0572014c3a500521c9c01d803d040a1c4a01ec0290e4e1354269803d0d7a07fc220403d807a0d54392403d80521c9c088803a805300ec043808307e20f9c020818b059e00a408084c90e4a00f43898393047900a601d804103161be41d284d90106135c2198291086a04ac256808709aa0f9c1ef869300520e8c1cf849f002a1b4c12d80f9064a069c1bc80b880530b0401d804103161be41d284d90106135c2198291086a04ac124824300d2142436980290e4a00f438980dd04fe1c8a014c4d709aa134c26480290cb2117412d80f909621c8a034c03b0082062c34986f9058e0e9426c808309ae10cc1558435083e134c1268249029e03c405d8725099201a4014816702da16c205dc03b007a1c4c06e80ba84ff06d40d584e6817703c4389839307ce12b41ef839f007601040c586f907e20b3c26c841f09aa0fb4391833d064e189c3238645058e1a4c0b3816d0b5d010601d8041007a02ea020c0410e3508f611e82c281bb0e9404184d709aa1134169404184fe1c4c1d280410d260f9c25683df073e037401d808701060c2c186834911420b5416182c5064a0e9413184ae84ff0e4c389423d85aa119445040dd89b2135c1268249114e003c00a861f0c3a055421180dc835f003c24f40878076021c01380250d39021e1d2808309b2135c08781af086a10cc01d802504fe0a0c27b848d0e4a092411e810f091a076404341af8076043c1f683df049a092411e8021004a0d3c0708153035e0a0c24681d90d4a1994356813103960a162ba858d0152152a0d7c0250d4a043c18b848d050a0934124802102a606ba18bc24d0492043c0108153047a076418b44e1838a0682088c3a508a60442246c4d709a6092411e81d10919117622e80f889770fec00641af8106084c27081ae874b00ec1d2872509ca12ec39344e5874a02ee05d8724874b0fe404184d709a6122401e83490e260e9426d8726874b1c4c1fc84d509a60e9425c44bb87f2135426984bb03ea129a268c027024d131614982748963069c1928378895f0ca437c4471803a127a028c01f0019010601d805100821c9a15fc02704390a3e0b680150211081612a828e8223020c15f40418522020c02080270222084a0e9c1c908f9044604183f107be11c417180f30252039e0fa82048083092411e86e510c20104164872501ce074c0b98603022111c61f883df02f20b8a210c01f002204f402642d9802213a215fc25508050a3e041818788ae100a028c05109b2135414781870cae0e4c38982bf0989061e26a84d709b20144147865d0522061c03484ad07ce0f7c1cf82d90e4a125c23887230c9e1144272846285b30f9c1ef839f0522107c04184d709a600f422a870509120a4c27282d90df10a3e0288069095e0a3c26484210e4911961a4830c884312c426b84d509a2068c39181a7089a1192147c03b00d212b426c84d707ce0f7c32a839f007a0a3a028c291084200ec04183f107be01441718025043a0d2423c8725007a136c3894479899211e2028c08309d60142262c725007a00ea16cc253098a0b62039c02100e513ae270821289d304f408444e789ae135426985d70bb213442ed44e587ce0f7c187839e89c7075409344e1849a08f4012802702fd137e010821c89bb008400642d388c60c942fa405180a2136426b84d305a5136e1c9830c85b30fc41f3824d049201d416c818489a312c4438443f827a077a028c05109b2135c26985c7087e172a0efc01f024906be0d7805103bd133e00c826a899b065413444cb804e04a2263c38706fe0a1a262c0171129130622b839d012e081a259c355061111de0df8126833710240a682ab08ee0424109819b088512ae192826089530e7404b8446894f07240d2449f84ae228a24ec211031e09420e3c68d0d160942088c1c70221126e1c580b68933066c1344485882e1212248c2f70425121609f8124836307ac0a9414b829606c42cd409f85fe) (ReplayFast.packedGroup 6 0xd2c2c945998b3207142c885830696167a2c8c591068a16a2052c0b1014916b616e82db017516ae1b482dd114116462d485830af216422d4c595012e16662c185988b1f025c3e3453b837e0c1a025c53b0095160e2c780e50f5a160c2d3c2ed103906560ca85128b4b125c1aa81d28b2f06fc0d381a08b1f0ca41fb800708eb11d412d43f1845a0fc22c5c34903920f9a2c2c2a906c208720c6c1e903190396072840f0b4a16142cb40e58b4a03942c287fb012e163a2c2c0e50b0a161e20782ed0b0d16161a982ed01ca1694184858b065610342c240e58b4a039420585a70b5216ac04b83450f8d16ae2d280e50816169c2d4858d068a16622d4c5810af2209a2d3c58d021e165404b85988b2f20c404b87cc81cb169407285a70b1a165c04b83451019169e2c0857910210396087858d0b4a160c07280970f4916361a980c481cb16942c640e381c6039405145a58b4a169c09b85a90b27167c04b8593081a1f622d4c293065a096a2d3c5a5026e164c2048847012e1f522c9c7fb012e1f022c8c591012e164a2d2c3290b4a0a4c12d45a58a0e15ea2c3c7e10b061e522bdc57b026e161c40245918b22211a2d1c769081e1df22c7c58f0f8116863f7840b1009086610c807a8b3f212c20687fa8b3b102c3be45999042160c3d743d587aa037a2cbc3450b1916062c0840b080e21322cac78d0b061f1a2c9c7d5080a1f622c8c4051095163e20787cc8b1b1f0c2c187868b171f6c2c18790835710343b440fb835603ea2c4c1c508e5161e20287fe89c306a427045858f56204c2c1c007074915e6097857883cb04a40f281248b0320cc20288368af71034204884c8af3071408a4575839a04a21d2c24d07ee05e406d8199074a03ca2b9c17902b50f2e045800700060f2a29cc29504e90f2e0078539009502de05b8046877b022c1de83cb00f10ef6003808b10b6086603c822f01bd02de05980b7071e012a0efc05d00c20ef444e4195804e13a40a281df024e08640ca457185220d2415f432380ba0c8c032456d81d603bc02e4141828202e2108c21108b9138e16a848c847308e4122814109c5159e1f183728acb088c05c455387f20fdc2a94561841a22722a9c35d09f209822a8c3d907b60d1a2a5c01f024d150e2e885790152153a0d7c01f035d15062a0857b014e154a2a0c0ad0156150a29fc2610a7e078205ac0b50aa1065613d819504f6110c21d453f875e0d1a118c35d05520afa06cc23101b106560ca843a8a5706ac23bc0f9025611dc0d04525875e02ea289c021055608721a2c1ab09c10d0e1a283e306850bb60e282ec88c300442304081827a0202272c40f09c90bd617982f4867b114429542c782ee0b1a13fc33d084500f60ba827e801f003c01e445b8816116a27dc4130a490666011819885630ac428944af881212ba169c40905a506260108188891b107424644e9882a13ea15fc41d057d0e0e12984e884330e0c10c41bb877606ea267c40f099d01661dc80588a7b0e441a481e089db049c094813b027213b229dc0490a7307c405b4533835203e217ac3e507d60bd4135826708160d02295c33704c2000c44a45298792036203ec17300f9149e22a836703c1149620284a10869148e07480eb019a1aea18ec32b06390af628d82bc8a430ffc428451f87160d3a0ccc179024902560cc809486770ce419d80ba8a37087417a88a08a1f08440d9406987620b42031c06300ba0ec403444df854a137a190c01706410b0623181ef08d5097628782c104b904de0d480fb81f604dc0d1451785422252289c32f04d901d612980748a0b003c428450187260c2a1c2c41307090e861f480e901de0f84280830507420e7c28b851304920b240b985048a2703ac077851b002e01740b0826f0a25147620a82a3080e10da289c5130da1146e07780e901d60fcc1f481ff01920b3c28cc00300bd145e1f483e10a020c141d0839f0076145634180ef01d609bc0b0869b0a2706a407d451186a609da041c1730105143e194830a8a1b013c024801102a1142e0fa81a28a1306b40d1450786a60baa281c0ef01d221da280c50101d203ac34b86a3012e03240fa868301de03ac137869b0352068a280c50107c203bc07480eb07e6141c16f807d00f201fc000800700be03a407586870a060322283c50101de03a40128077049a05cc28280ef01d203ac031805f02ae000c06486ba8a0303bc074850100f20b541628391058514061628391004a140435a82d70585140e07780eb02e6055c02e85048a0314042814505914a1a22281c3f307d20b42280c00701d603a4064800101de0174162839102ae01f416a82c28857105c21544ff85320a4c33844fd83d6078c093446187ee052405c816b08c1019e06483b500cd13ee155802104250dd629980a70a610dc61ba83db06e113e61c3837f043913de1ec83e505c5139612a827b09ca133c1db807489eb106c44244f386a60c22220c1270452078c01441e7881e042a040c01f002202040f681e70882042a210c16d02b90206023808108410af615e821c89e30ecc06944eb82d213aa277c15d02be05ac0b484ed82ee02e224ec417027e10240f781e9093a042a275c16b082e04fc2048157090a048c00082230216078c05c416782da059a26ac40900a9059e0ad815d02ce1352274c38d071201d2273c2290505)))) (q (q (ReplayFast.packedGroup 6 0xfbc04d836d051602c4186867481370f841f4839f0a4607d407580ed0ac615bc017c09b034500261f0824107d208ec01780090d4d04b622b8234814f029c096412f826219e4334812f0cd504b607480ed0509029e05380ad0156220a053c0e901da153405385768227000c132409d80060c54131404180220dda018c5bb008200c4004869e80831aec018824701d203ac120824b0476044c02085190139044e07480eb008216f2064c3a10a4500c637b8031048e03a40758241049608ec1d080cb0a32025c04ec25d038d011e1f080e901d60fa429182f1019100c61f0824107d208ec017c2010746148a007c24b04761074004817f05921a5a004c24701de03a412580ed0492002400e8503001e00c4017827d0a1900c6004801d05be091c07780e9049203b4004828b0062061c12b800f003a140c125804702060544027827b0742111a023c257048e03bc12580ed0006160c02386d902a20714146834b0df500c6004802f01de03a412480ed051600c400e807700fb05cc45240318db20a642de86b0805f002400e82de801f002400e82df01de03a4004801d04920fbc123824107d208ec076825505160bbc155819b082a0124007843d000607440da8347005e0d9c2de86890d7e06b40e2809c805f095420a843d07de0fa4076800901de0a2c00e82ab00920d1c00182ef07c2155c1b7400981de03a41248009004a01dc0b988a50dc5002600481d908a615ac25f80ef01d20924123824b06ea0a5401783850db213540a786cb025a00c2004c00905bd00c614a80ef01d20924229838500fa1b62017c4bf0ad60dd414b81d901de03a412483ef07c2091c075824b02a6153c018802f06da010435b407d81de03a4121811305aa01f2017c02f04e6090a017c0ef01da14d4017854c8063117c129845304f20fbc1f083e9006200cc0988075081e2214296836d061e121c0de452d81de03a4076852d048e08ec29880ad03a214ba1bac1d908a609e415c8545069209dc2b542b981de03a412482470476074213cc3ef07e60aec1c282b883b315ac1f783e106e603bc0748249097e076429b827904ee0b5403c8007048e03bc07480eb049603b41ba802f006215340a7826f0742157c343453786b6071437441d981de03a41248247047607642be80ef01da14dc2ac802f04ed15f607480eb0b7e01041ad86c08ad70e8429181ff0d690b7e1f080ef01d20fcc16f44bf8742148c0ff8666826304c425f86de8a9f1b6c2a7866a826304b409886cc8abf03a407580ca8aaf03a4075824104760e8429180cb040e115c10041bd866e06f2132c265040d153e14b86de84db0a8c136409d81d603b42e7854f013a15aa2a2c0e901da15f42ab8545015a157a2bec57f0bca02a42be457f8156029c2bf45bf86a60d6c38a445f8b7e117c37745bf88be1bcc14b866c8a3303bc07585188b7b0f8407480eb07d2032c06481ff073d16ee1f983e9059d13fe0d4869a897f04cc09886c888bf13fc33c82950dfd0b7e16f80788707102425f4119870604621bbc40906ed0cfe19f845f068116e620781088b6b07440ea841b024909360e8824d03a916ae0b681588b2b107421f4335866a0e322b2c1e30ac9150e20a84028a8315042a141e78032079a266c2f709990f561d883a280f701dc1ea807a8243008c090459388a2001c1308001081612f21c6c451040d07be2358463071a07bc08c458588a20cdc13044bd912a098c1ef820689232254135837f0979118615384910865051e0a3846084a3007c1284239882e08e221fc01f087d129620a84a4810309140404575880a16d20c3c257030d144e20d857488b700942d543ff882a161219ec40b0679003e00e800e8517004c145435988a2116a177c4150a2506661ff81988447095442a419981b60664079824d04460d62126c41b004605e4126857505dd126600a859486030aac21c417d860212620a0c4170332008c126817d028605021d2c023074911062048440832b105c0ca454b804e164a134c417028a152a08bc023082e09a2041c1170106129a175c35505d512fe0a6801102150bbe0cc817902fa0bba170c255078509a6126817901e606640ad81fd02860b82128c4bf04a204f416c816904d116de38487f9088220fa0bec1cf02fa04a2194c3290a0109a616380b8833f10e40cf82688883105c22045b5889a128423144e781b60664273835883970d540e545b3889a12841f841cb83960f9a0b3c299038a0c1c12e858302cd0a6612e85b3026e0974410825d05321fea2d9c41d1041059e38887fb02ce1e0212ec32904b916c60e4835507cd121605880ae8533000c0038583087e1d4c2428847053216440958036816b00ac05880b487e310641f845af8832002c44245a9838a0724411459f8352066409580f8894b0aa42528432863f125418f443f84a210fa242c00700061212234c44d094211a2088c0d7022116660b6810c8b2f128424444fb854e09a2258c1fb02b105be0fb816f02b1121609f8441024e042c08484b104760fcc12381b7093213ec0ea443f897e10fc09e82d9024e042c0c7822909fa02e2220c485027e042c2208108805313f401443f1891e12241f888a08b2b059c0b6856c8b2709340bc827e840b11ac23181ef04090af61c682bc8b23042c2cb81268b0716642c180970b29160e2c88583038a) (q (ReplayFast.packedGroup 6 0x125c23d42e585ae097a150c33106be08d2133c2a106ba08720dcc1c503921f9205ac0b5026e161a07dc2cd04cd03960e2834a816b03941d2831501f615e405a40fb8b06071407d834b0b4103ee206834b106d03962c187a8812715841f28092816b02d42c180e5105d02d62c1858107ee0fe42c180b505e20c3c216800b03720c4c17280fa862b160c4084313837e07140e481d910f22052187c0b5012e160c1fb8007043a0d9c18781c90f9d0c3e17880b501f6160c20283f7000e08741b382e510720c0e0e4830681f7102404b85830f7d02d617884050812160c07d87f1035a160c07d82f108120c0c00381c50fb603943f481c90fe60ffc20281950e820c3c3f8832b010e0d0c05a40fb8b0603ec2c0430f8b0620c2181c30705e21014204858305fb0d2c3f842f18b061e9c2c183a5101e160c0e281a1035a06a441a840d0fd907360e680ba833f067c21941bd837a0572177c4a1023e123c116852885bf0ec402183a281870ed4061412f875e13e409742cf827e13420fec027083a004c26f82a5026607f4109413385ea100207cc13301f10136009804c80770e7401d412f804e04ba08fc44d023d06de19b81b6857f00442ca41558762055215cc3c707a90ab6008843e84e71014234420f841e09ca120c4550481089e1d882268537105c1f642998832116a143c4a1089a1014231821508d1045624783cf091502be003800300df1054037403384ee02bc01981148327064c26c428587620f1c1cf809707a9014e17f82d1059e014c44a428185ee0b8a13fc381060600c213ec361006109ee13d881f06a6208a13dc35506b620620e7c207073600c20e6c1cf039a00ba13cc1ad04f107fe22a81e0809f013c0f6849a836b105415184070866129425183890369040626182d080df0a8c08040098816002201dc257007607fc164800d01a201bc117c22f064d09e60d4876a84e712dc278426f80320372136c3dd07d60db2132c3370719003e1fc800e840f07841038363066600c212dc2fb05a1092e14f80308203101c10e82130202101c0fe424985fa03b2089c40b066e114410f81131129091e1e283a2848707240d042418006000420c83670477078413088a10a360f1c1d784f90061082622a83670a7d03a610480e8844f0f1c1798030844b105421c84fb086907f61e680ec83e7101c00982ef07ae0884274837f076e0f340808030808f0a8c20a840706ce115410e82870002001c136804703c1079e12a8542823f104c2cb411d892e10a2026c04d093601d2014c11d023e00a20ecc41d09a103861fd815d02b60434269819102a502a611e82bf05e602a2065c0cb01c2033a02cc3490956096a01dc4c1073a00ec0ff8059019d05d60ae815b03f607dc0ba802e801f003c0f04065800201920e3c3c705c506f6100822502b506de2058451089106d6203826d10d6147400081f307520efa0cdc2630502087a0c2c1fd005d038611380e082ff0bec018415585e60b420a9c209044a00ba0a7c019004e107409284d103ce16e4014c2290051051e01e802f03f602b2075c33701d504c618e87eb065a1ff2097c41d091a146c1e38030808f0f1c1d7832f019a00c402383c082030bcc156826a81df0f3413582f301d90026228833704c2002425e4029801200a2076c009092103ae004859281d300242b240dd80121102066c0090b59031e004833a8177002427640b98012051a056c00909dd02ae00483de81530024272409b801213aa042c00909ad01e6004827e80ef0024080405d8012021201fc009007d011e00480dc8063002405d402f801202e2007c00907ee22841e3851b04c2154c2924009801e002407480eb0742032c00180ef0a2a0174341400f801e03a407580090742032c00382de801f002407480eb0742032c0038003019a03bc1f983e9001e01e403b81790572055c02e82d101da00c4077828b0012025c00183ef048e09041f983e9049600bc0a985b90366011c13d833f030900be0048097000600c41f783e905460cfc136400f813609c4007802f01da00c4077828b001203a407583a10196001c06683e1048e09041f9824b04760b8c341816d02ae0ff40d981550b6a108c09784ff0a91026e1d0800901d203ac065800301de0174348402f81da00c4077828b001203a40758391019600bc05880ed006203bc14583910a4600241c981ff0d0100be0048097016219d2007c09b074203a4075852303ea1c0c00780a9005e15a2007c3a1015603a412380ef047603b42ad81d10492003a055c0e901da02b40558546814f105443f400f801203b401880ef05160d24129824701d203ac120823b001e000400380270b7a032c0e88585036e011c203841504da0c4c20140478062091c1258153014e079c097400f86920f841f98047001e0b8c450404780620d241df800901da03bc14583e107e6011c06382e30919031e00483490062094c12380e9049608ec07681d102a6029c0978019001a031c2a380ad0ab50326207829a8137002404d81ff0191026e004809b012e0e842af409b801200c41f783e1048e03bc07480eb04820fcc1f4824b04760e7c291809b06da04c4012855f00f201dc001827b02ae01740c283250d2a14040e34131826203b401880ef07c20fa41cf824701d61a0c00b826f0ada143c27f8554826303b401880ef07c2) (ReplayFast.packedGroup 6 0x2e441287e101ee1d3a07ac41d09cd02e60d3834b0352209c3f08165017200442cd4071801e009408e841503120a8c1df80f5032601c418c8112832710540ca80f5801e009408e841501e905ce0d4817281eb062407a83fc831300941554091812209140ce849b031105ce0d687e2801f0bb4007417188e61e4a094c279034104761f183db06ba07aa023c20b02e1003e12a879f004e04a4023800f09e9011e3cf8129008e064c20e87b10f6a07240b98227029e1ecc095811c82e7107412a828d0f621ed40e487b3092e05cc1a4847c832705140944173804e1074246851b05c6071c2a8812c82531e7c013841d04aa04a40a9c455001e100a094c79f02a61074094816502e61eec19f87bc82e71ed43d981c909920bc2094c1290f6e1ed420e8451004e0a0c04b858b047504a63db8027083a04a43cc852b0f7104a6013841d02e60794094417382e6077416a858b0919054e02387b08197005424f4047808e1e7c01380dd0482009c0658415027e04941148409047207540f48224808f011c0a2c03b0505050e05a837c81f3102c12340e1866e0cca06bc3bb0429033e19882508197105c1674005800a038204ec0b50139029e0c8815280e3025c0e7403180e20a0c20a8025012e00c422882db04760d741164031863a090401887e5067e1f8a018c31d0482025c12b80a700620d7411683970196141421387788197006c06b8193019d00c604b8415004a228410e851b05ba0aa40188397049e0ee406781f50a11029e18e8241060620b2038c04700e2107401383890f2501c63ce80478196029c0238415028601c41b180f8814f029c0654143880e1054075829e81f303e4000828107f903e61518407049211ba053c0af008e0efc2c280a7068a000417982b101eb1054038819f0886091407a40cb81960a0c20a809701f2115410340f98f1e0c0c3d040cb8196011c0ed40cb8506032c04b82330462009c20a81d88197025c11980270472095c0068231082a03e41a48363028a032c0a184950f6a11e43db41d987f211440ec84610602095c04b800d01960d8c1cd8346819700c4065801a82870a9c11e82f700f210ec0bb822f0286085c017420784d208220e7c1cf072e081a0edc027083a0b220ecc0f503b6050c0ec42db812e0e5c19a429f877e0ff419b8363053e0b8a164c42507fa0d8c27b842f05c60bdc1b780708197025c1ec80d7072e032a155c2db0801022e0038003011500ee04b803a80fb01f4164408b81160f2a116c41506c608b20c0c253030100ee01d84a8853702d42d7420986ce149c104826107d6071c263419383ea2172045c08b0091015e02b819302b5060e14b8182850704dc3e041e583ca0a0c0ea41b5804602820cac1b5044d05160a2829b032a0aac2748405099a10da1c4c1a908ed0c060a2830083cf11440f3422d80620a9c116426986ce115413480070b650dd600980b504a61372150c45507c60f6c1d182a085df0f941d142b9804a01ba134c36705de149a123c33702260cf410f83c507a906d6151840701d60cdc13483fd0572087a038c51d00e206d42334213866e16141328333048d03be009802109be0a940778212844f0dd41134387864a14021bfc21d0692136a116c025045a0872054c0a9099d0da60098419054a00841b4437d8832000c0038369843a04cc1b480ec86b3094c1e141d184aa137208fc4a103a2047a02ec235067a0d6408f83c900b909ce22882570855099e14381b304e5089e075823506b2099c11388a086eb0d9c1b1835d08160cdc199829f0061059612b8164845b0dd410941d1891e08b40a581d086ef0ecc1d1423388aa08ca0f3c40503cd03461ca833480930e2c1c3804880cf019c068437586ba0332156c33105590636244818d09250d161a2846e86df102c19b8359007e087a1a0c3d907b60d02135c003016a09aa1b6c40f09310d8603b812c86bf004c23842158376034c10a829c846b0cdc2288234868f078412784510aa10d1600083be8687221c102433f83920d2a199c40b08a208141dd83b3036d03ee018832d01f6101c15d417f802e102c19b846d065a05fc44a40fb802e0ccc07d432d86660c8218ac0b500190a7e14f8895043e0004179840084fb0da413e419f882a0a8c203819e8627000c05a889484d30a8c089425b836e096c08940f9883a098407c81e083d7105428d81eb043908ce20d852706ce03e413041eb855200c20d5c139027600ba08ec11d0ae208ca097c51106fa13ca07cc027025d016602c827680a3014439981eb0eea03e42c4831481f307ac07c877480a3014418981ab0eea14ec13441ab80a20c4c07cc34501f101463c181ab00a21dd20d5c0f9068a06ac2d1405181f2116405a83fb00a20cc4009841081f30cb407c8784867706b40524331816a0fec00880508357107c2c48733035600743af41ab81f209642088011016a12ea007c0b5001d03e6198873301f206a40d5433188b215ec0d583310af21dd2198c331060e06aa198c1ab06621dfc01083f7037e049c0958532866311642bd80b507f20a4c198878100b211641bd857a866311642bd82930a2103e60d5845901f10cb62ce878481f303e42bd432784ae0f0a18ec025093d003e1b3800e862b1e0c189c4090ed107ae1d2875e82a707ac0a9409f80ae027a187c38106d90596206816485e3))) (q (q (ReplayFast.packedGroup 6 0xcdc10f80d100a603ac132815509820e6410c409d812e0b7c04e40418026102c19b804080eb0d7c1418075052209da050c1a70345024e0498504813f0dc4448409387f6126401c4091826e006e00d87dc80b3016400182ed0f3e0d44067408f86b6072424240598102114400787870f12023c02c878a811f0bb4139879e8077023c007803a811f03141a484a90f1902360f681f1021501f600a816d08420c8c04981de802304f419880cf0022042c03e81e302f20482045c03d015a07e40c24069813e02da018c1570192029c14e402d82c600c401640338532031c0194065801211b419b832d012e0b2c045889480870b5c161853d01890106007889504c6010c17d806905a2159c096401d803a0102027c26d061e03b2022c06500c20354046802e808305340208383056a01141eb809f009d022e04182ba810f113c19b846d112a010c17d806905a2040411a83e308c60dcc25082ba81070f6c1c083a30469020600c8008809b05a4084819102b100760a682b5003a0132019c017006501fe007813280fb020401c4077801e059a023c337008d01b620e841b1075017e42481830ea901461068322807700ec3c4404b817e1112024c0df00fd00e609b80248063004c22b833708da0c4c15782b300ee0d841b2848702fe040425c40258f2a009402482830a9601f43f0402d80260022012c01b004a003c3fb4025850600940108048804b1e5402480250062012c01680390a0204c426d834900a2106422683f1057a0dfa01cc049005a00c4025839300a200b4170803880a316c4403404b805a09743fa403180921da4018804b0f361cd4016878f0b6207143cc834b0f2e0d640b8404b802e00b415c804b00be014439f81cb0e8d017e00b83870065014602881cb0b122002028c5b10fc9012e3f38749012211cc4014031802e10740138133014202d4404854b006200b42d8879904fa138c041404980361fda023c40b064215d414380d2807304c41854033844602d444a851706420a64125401b8116006c04b828280371e5400d82d70066022c12b80390a0a131406287610ece0d6c0e28129064e012a01cc2d7006614e43a2401b8116095c011800d0066006c282828302f202e4023401b82f20b5c12c801b098a14e406282830e860d6c0b781410e8d00ce04581450506014401987910116025c028803305ae095c3b185050e8201243ed81c500721fb419382fc809305e40b78141015100ce141808b0066025c12b8759002e00243cb805f035e0394024405f88aa1cd41c280868067022c16b809704e2060403684550066005c00480c504ea0d2414881ff04c20e6c19780fb011e0b2c1c280170182017c0c680c301b2057a019c7610e620714094809700661612036c0970302106c0118179036a036c2898731037e060c1a587670ed60cdc133405185ae01b402840a983061fb2036c0a905ae01b2054c28305ae022c054808b012e06d412f876c817303cc0fd817902b609140cb824d024102a604b82d70372097c1a5880b01d602843b64091838a1f9a045c58d0ff500ce1a481c50065021e0c1879281070e4c16183ad06150166149805880e70a5402c406d84be1e62028c25f0fe5012e3b685050f3101263c785050ec100e62628275052e1d02018c017059a0442016c02d001e1fea016c4e10172003c20e859f0f5d00860288021081e00b2010c0310106014400982a50042003c12a8039001a09ac189814301160edc07a8049021e075c19283090692086c16e80cd00da031c1c5808704f2150201cc10f00260a94010800f06ea2254110832506120d2410d842f07b60d040258057012100c60288013054a0084041810f0062225411083b701de00e429080f501160b4201cc021002600c400783690b5200e2024c049009500e601081f3002600c40778221034a07d40af815d031e00e404f815100e5020e0288083023a103c1528075064a003c1b480a906da054a048c013054a008419c804b05fe024208ec2830106014400982a50042003c12a811d001a02d41898369064a05240a9c4b30ef105261528313064a09ac1db802101161404184830b06920e4410d842f07a60c6c3d1411d802600840078255062a07f2041c08300a103d61f582ff0095020e009800f03a202d41b481fd0b521dcc24c83070fbd0146176800f0106059c028802104aa0eac0068011026e1d8205cc00f1041020e408805180a202e407a80830042095415f800f02ce0eac08e83290edd04760418021057e10740078255113604c423a40f580a20afc04187ee8173003c02880b9057e008412a81670756020c3b240b9857e003c3f58083883a00841c440518042095405a83ab00a100c612a8314805b088424c8013054a22541db8021001e0b4417a82ff043601cc14581490059003e007802504aa00c420c815280e30b9c05a849880630bb4018800f01ea20a2018c083001e02e4018854b082a10240c381c90342069c08b81c900e20d2c3bb4117802a1662038c41508a20472018c1c90172068408b80710172045c0b0841f0061058620a800f004a05e40f280da822f003c08b81e702e502e617680b881ef07240d0831f03a502e60e4800f0172152c0e480f6823b003c012882b07ce0d243e38097047503de0d281f508421dd205cc00f034a06840fa80f5001e05740af816102f6) (ReplayFast.packedGroup 6 0xac3e38029104e1144004800f00060b143cf80910ee205b420680150196132c030801d00d612c2015c029104e1144019879f0eea00b43a74029801e0244014845505ae097c414402985ae00ec12b879f0062031413a8349052200a40158391064a0b0c16284cf06761d2a01dc257007611543cf82d7006214e417287508077095c019879f00621d3a001c003008500de0018066806b000c2ae4033800601ca018c003020500b600180928057000c130402980060782006c00300190096011857301fe05ac163802e804303cc0738120802704ec20b8012803b0004022401b815a00e2005c0030445001e12e8810800700a41828099004a097400e82ed0056006c05a800b000e000c010879f026e1dc43ed828f022e05b40d8804b009900ae012802d00560a6c01c836d003a0bb441380290656140400e82ed0ef500ae00e82ed005620a2016c02b003a0bb441480250006001c20c807f003a0bb43cf80330ee900ae00e802b05da00a405a800306aa07242d28827005a074c253803503420c2424a81f5089e069c192837902ba06ec131402d803a0bb4014825d026e1f6c176801d005600a42d2882703920d5412e80b50006074c253847f006a06841848495089e069c1928379021a0c340dd84b504c6205a00ec02500520c1401c841d0132015c09d801c80570094016802b007100b6176801b104900ae20e80570276006c014825d00f2007405680310f9500961768037003602d400380030056206c01c80f1007616dc016883d004a1f4201dc037003600ac176805b103500b61758028805700e4014802d0b4a00dc420802b05da00dc001881d06a2022a01ac02906aa02d4184832501ed00ae0158037108900b601c82ed006e00b401d881c805b00dc421402b805600a401c8037007616c4421402b806e169a012c351003b051c0fb80ac8037006c05a800b006e01541768035003a001c001804f00de1d340588029060a02d40eb827b103e0dc40e482430ab2009404680b2803b013c0018029005a013c1eb83250036001c001806f05da00d401480b5001612cc02a881e803700d4176801b104e00a4283803505da001c001804f00de207200dc0070006013c03782ed006a00a4182801d0056006c0a5804100a602c401f81d704f6027c40f403f80520c140278035007e011c1a481bf0909014e014805306a6136a00dc137000e000c027806f05da00d400d401d826e001c001804f00de0bb401a801b000e000c027806f05da00d4014814b003a16343a64053806a0bb4415404f8052097401a82ed102100960d48024806f16340144035800e000c06e8038805b02d4097402985da00a402780530072025c05a800300ba017c08581a700c600b402c80b1052e023c07186c3034207040e18037006a029405181a306d609d409a82e9074e080c1ab834d011100b6016803880c7001c001803901ba090c3eb405f800e000c01c80dd012e04f402f8739011e1f5a02fc039027a04ac04b83f500b31cf41ad833f06f6016439d405d80a6016e01d803880b3002439b4057816a001c001859080a7163c014404f812e003c3e9403f889a000c209811e805300a41768820805300e4014810f009d00a601c803b007e20ec253802903ea04ec0564029807202d400380030212042c0d38029048601b201dc007000602d401e803b021a117401e841b039900fe01f8077106100fe01c8099029e04ec01f404f816a001c0018821009e014c086810b027200ee20d803a80a7106c003809909fa05d4014c0fd024e00a4092404f904200b4410800700060374172805e808f104c05780b5000611342508115009e123a020c51f069e0e3c189402d816a00b4008403f810a05ac0a3403b82d60732016c13d051d005e05081068027127421a4009801212b4228840b066e004c19e8585046a112c04b8137004a035c01682df08c610c414740138076005c00484ad08a2102c19b8013007e0f641ee83c5022604dc01280d705a20d0c1474013801212b41c0801301f100fe00b800f06e500ee19b82b7007100b60098017001212b4228840b066e084c07c800308da00b411a81ef0376083c0ae402d801212b400b845108160cdc10280e108c9005e00b8013812e004a00bc009095a0cdc150801700ba15d41b280470059005e19b8009095a0a8407c840b08a2003c00b834906ca05fc01684630902120c01d82fb057600fc06d8337001e0bb403a87c4807f003c00484ad01f20a8400b836500760bec15d8451066e102c0bf802d08d60b041088059036500ee00484ad08160cdc00781b705de066a016c009095a03e40168377036d00b605583bb04b5005e00484ad01f2102c19b845101d6003c2c282350896000c1428289013a0bec03283bd005a005c069820f062d005e160846b017a015c24c850f00c500260048013810200e2004c0090026114419b80eb001e000c189846d002e00e417d840b04de0d4415d82ad05b2106c0dd811908c5005e19b8313012e004c1f1808280130bb40098009002e1dea004c2ed0026002404b87c8805b00e416c813d06a201a2009c03f00760cdc2058013112a0abc159836101d6003c016837300820f441e6805a807f00ec0758253007e01c401c403f866e1304228840b01d6003c043800304ca0984068839900a600fc13f821880a7102c00780870006)) (q (ReplayFast.packedGroup 3 0x15cc0bc807b012a0f7417c8048800f000c11f8001007a0e94198807d0ead0006001803d0002105c09f8409051e001c0b5809b001200bc0bb8123045600da004c409002612740be82d2800f000c000813f007a062c25780e902b90006001803d000e15cc0048001003e002c19180d5001e06ac08281a70a160572007c1770961002e0048003000e15cc00f80270eba1cbc0c1875a8013000c003800907ee05d40ae813b03ea005a004c003000e002411f80bb037e0c440ae4009800605d4003c003000e05e40cc803501fe0082003c16d0ebd000e00188210b1a00e440e8009000e0064005879e80132084001c00f103a) (ReplayFast.packedGroup 2 0x1768039000600f40008009000a0e94198800700361d5c0b6801500a206f2002c003001605b400a828f022e00140d3800d0236142c2d5400b8006002c000803d0eae06640128034801700240008003046e08fc265820101e61d5a004c0010006022c11b813b000e0a3c00887570046)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16595 : (runProg 6 (evenMask 217) (s16595,get4 s16595 0) p16595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h11 h25 h37 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u37 Z2693 37) 49) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u5 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33) u129 129)
  have u6 := (R u37 (R u5 (R u1 Z201 1) 5) 37)
  have u7 := (R u37 (R u5 (R u1 Z207 1) 5) 37)
  have u13 := (R u37 (R u5 (R u1 Z212 1) 5) 37)
  have good : Claims4 f s16595 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z7555,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1515 u89 89),(R u113 Z2518 113),Z5700⟩,⟨Z353,Z1799,Z3033,Z6026⟩,⟨Z922,(R u112 Z2073 112),Z3620,Z6580⟩,⟨(R u32 Z1203 32),(R u112 Z2273 112),Z5309,(R (R (R Z7017 u6 6) u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7613 u54 54) u118 118),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1580 32),Z2645,Z5784⟩,⟨(R u10 Z478 10),Z1846,Z3080,(R Z6136 u7 7)⟩,⟨(R Z983 u81 81),Z2134,Z3875,Z6672⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R Z2343 u101 101),Z5394,(R Z7105 u7 7)⟩⟩,⟨⟨⟨Z185,(R (R Z7788 u54 54) u118 118),Z185,Z185⟩,(R u96 Z1650 96),(R u55 Z2796 55),Z5836⟩,⟨Z651,(R u37 (R u5 Z1880 5) 37),(R Z3184 u54 54),(R Z6342 u13 13)⟩,⟨Z1022,(R Z2185 u74 74),Z4921,Z6796⟩,⟨(R u25 (R u11 Z1363 11) 25),(R u48 Z2405 48),Z5563,(R (R (R Z7406 u13 13) u54 54) u118 118)⟩⟩,⟨⟨(R Z296 u69 69),Z1752,Z2992,Z5871⟩,⟨(R Z775 u75 75),(R Z2025 u101 101),Z3337,Z6428⟩,⟨Z1095,Z2223,Z5028,(R Z6946 u6 6)⟩,⟨(R u32 Z1432 32),(R u112 Z2476 112),Z5658,(R (R Z7496 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7560 u54 54) u118 118),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1546 96),(R u113 Z2552 113),Z5707⟩,⟨(R Z379 u6 6),Z1813,Z3046,(R Z6050 u6 6)⟩,⟨(R Z932 u81 81),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3672,Z6594⟩,⟨(R u32 Z1218 32),(R u112 Z2280 112),Z5337,(R (R Z7073 u7 7) u13 13)⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z7625 u54 54) u118 118),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u96 Z1603 96),(R (R (R Z2652 u50 50) u51 51) u180 180),Z5813⟩,⟨(R u11 Z519 11),Z1852,Z3103,(R (R (R Z6152 u7 7) u54 54) u118 118)⟩,⟨(R Z988 u81 81),(R u10 Z2145 10),Z4720,Z6704⟩,⟨(R u25 (R u10 Z1315 10) 25),(R u48 Z2362 48),Z5417,(R (R (R Z7132 u7 7) u54 54) u118 118)⟩⟩,⟨⟨⟨Z189,Z7821,Z189,Z189⟩,(R u96 Z1654 96),(R Z2866 u54 54),Z5849⟩,⟨(R Z665 u69 69),(R (R Z1950 u6 6) u54 54),(R u55 Z3222 55),Z6350⟩,⟨Z1029,Z2189,Z4939,Z6805⟩,⟨(R u25 (R u11 Z1376 11) 25),(R u112 Z2430 112),Z5583,(R Z7422 u13 13)⟩⟩,⟨⟨Z331,Z1760,Z2996,Z5974⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2039 48),Z3393,Z6442⟩,⟨(R u85 Z1122 85),Z2232,Z5068,(R (R (R Z6954 u6 6) u54 54) u118 118)⟩,⟨(R u96 Z1446 96),(R u112 Z2480 112),Z5669,Z7522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7592 u54 54) u118 118),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1556 96),(R Z2574 u118 118),Z5731⟩,⟨Z403,Z1818,Z3050,(R (R (R Z6082 u6 6) u54 54) u118 118)⟩,⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z2113,Z3827,(R (R Z6634 u54 54) u118 118)⟩,⟨(R u96 Z1232 96),Z2295,Z5360,(R Z7085 u7 7)⟩⟩,⟨⟨⟨Z160,(R (R Z7749 u54 54) u118 118),Z160,Z160⟩,(R u96 Z1607 96),Z2674,Z5824⟩,⟨(R u11 (R u10 Z567 10) 11),Z1858,Z3109,(R Z6298 u13 13)⟩,⟨Z999,Z2165,Z4745,(R Z6717 u6 6)⟩,⟨Z1348,(R u112 Z2376 112),Z5502,(R (R (R Z7158 u7 7) u54 54) u118 118)⟩⟩,⟨⟨Z193,(R u96 Z1658 96),(R u113 Z2927 113),Z5859⟩,⟨(R Z670 u69 69),(R (R Z1974 u101 101) u118 118),(R u48 (R u32 Z3283 32) 48),(R (R Z6382 u54 54) u118 118)⟩,⟨Z1037,Z2203,Z4984,Z6816⟩,⟨(R (R Z1407 u75 75) u89 89),(R u112 Z2434 112),Z5592,(R Z7455 u13 13)⟩⟩,⟨⟨Z344,Z1765,Z3005,Z5994⟩,⟨Z883,(R u48 Z2050 48),Z3452,Z6536⟩,⟨(R Z1147 u118 118),(R Z2239 u75 75),Z5189,(R Z6961 u6 6)⟩,⟨(R u96 Z1456 96),(R u112 Z2484 112),Z5683,Z7528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z7598,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1560 96),(R u113 Z2615 113),Z5765⟩,⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z1834,Z3074,(R (R Z6112 u7 7) u13 13)⟩,⟨Z967,Z2121,Z3859,Z6652⟩,⟨(R u96 Z1241 96),Z2333,Z5381,(R Z7093 u7 7)⟩⟩,⟨⟨⟨Z177,Z7766,Z177,Z177⟩,(R u96 Z1645 96),Z2678,Z5830⟩,⟨(R Z616 u75 75),Z1866,(R Z3152 u117 117),(R Z6328 u13 13)⟩,⟨Z1016,Z2176,Z4848,(R Z6787 u13 13)⟩,⟨(R (R Z1357 u74 74) u89 89),(R u112 Z2387 112),Z5529,(R Z7170 u7 7)⟩⟩,⟨⟨Z290,Z1712,Z2946,Z5867⟩,⟨(R Z720 u74 74),(R u55 (R u37 Z1991 37) 55),(R u112 (R u96 Z3310 96) 112),Z6410⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u11 Z2208 11),Z4996,(R (R Z6887 u6 6) u7 7)⟩,⟨(R Z1411 u75 75),(R u112 Z2472 112),Z5645,(R (R (R Z7480 u13 13) u54 54) u118 118)⟩⟩,⟨⟨(R Z348 u69 69),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R Z3020 u51 51) u57 57) u187 187),Z6006⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R u112 Z2065 112),Z3528,(R (R Z6552 u54 54) u118 118)⟩,⟨(R u85 Z1186 85),(R u48 Z2254 48),Z5235,(R Z6969 u6 6)⟩,⟨(R u85 Z1501 85),(R u113 Z2508 113),Z5694,Z7537⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7556,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1522 32),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z5702⟩,⟨(R (R Z374 u6 6) u7 7),Z1800,Z3035,(R (R Z6030 u6 6) u7 7)⟩,⟨Z927,(R u112 Z2074 112),Z3654,(R (R Z6582 u54 54) u118 118)⟩,⟨(R u32 Z1209 32),(R u112 Z2274 112),Z5312,(R (R (R Z7022 u6 6) u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7616,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1599 96),Z2646,Z5785⟩,⟨(R (R u10 (R (R Z480 u2 2) u9 9) 10) u138 138),Z1847,Z3086,(R Z6142 u7 7)⟩,⟨(R Z984 u81 81),Z2135,Z3878,(R (R Z6680 u54 54) u118 118)⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R Z2345 u101 101),Z5409,(R Z7106 u7 7)⟩⟩,⟨⟨⟨Z186,(R (R Z7789 u54 54) u118 118),Z186,Z186⟩,(R u96 Z1651 96),(R u55 Z2797 55),Z5837⟩,⟨Z654,(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),Z3190,(R Z6343 u13 13)⟩,⟨Z1024,(R Z2186 u74 74),Z4924,Z6800⟩,⟨(R u25 (R u11 Z1372 11) 25),(R u48 Z2410 48),Z5574,(R Z7413 u13 13)⟩⟩,⟨⟨(R Z297 u69 69),Z1753,Z2993,Z5872⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z2027 u101 101) u119 119),Z3339,(R (R Z6430 u54 54) u118 118)⟩,⟨(R (R Z1116 u6 6) u21 21),Z2226,Z5042,(R Z6949 u6 6)⟩,⟨(R u96 Z1440 96),(R u112 Z2477 112),Z5661,Z7498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7564,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1547 96),(R u113 Z2556 113),Z5726⟩,⟨Z380,Z1814,Z3047,(R Z6074 u6 6)⟩,⟨(R Z933 u81 81),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3760,Z6596⟩,⟨(R u32 Z1219 32),(R u112 Z2281 112),Z5353,(R (R Z7076 u7 7) u13 13)⟩⟩,⟨⟨⟨Z141,(R (R Z7626 u54 54) u118 118),Z141,Z141⟩,(R u96 Z1604 96),Z2664,Z5815⟩,⟨(R u11 Z522 11),Z1854,Z3104,(R Z6160 u7 7)⟩,⟨Z989,(R u10 Z2146 10),Z4732,Z6708⟩,⟨(R u25 Z1316 25),(R u48 Z2363 48),Z5453,(R Z7134 u7 7)⟩⟩,⟨⟨⟨Z190,(R (R Z7824 u54 54) u118 118),Z190,Z190⟩,(R u96 Z1655 96),(R (R Z2890 u118 118) u119 119),Z5852⟩,⟨(R Z666 u69 69),Z1963,(R Z3261 u119 119),Z6362⟩,⟨Z1030,(R u11 Z2193 11),Z4940,Z6808⟩,⟨(R u11 Z1380 11),(R u112 Z2431 112),Z5585,(R Z7447 u13 13)⟩⟩,⟨⟨Z332,Z1761,Z2997,Z5978⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2044 48),Z3394,Z6444⟩,⟨(R u85 Z1126 85),Z2236,Z5115,(R Z6956 u6 6)⟩,⟨(R u96 Z1450 96),(R u112 Z2481 112),Z5671,Z7524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z7594,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1557 96),(R u113 Z2603 113),Z5752⟩,⟨Z404,Z1821,Z3051,(R (R (R Z6084 u6 6) u54 54) u118 118)⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z2115,Z3828,(R (R Z6636 u54 54) u118 118)⟩,⟨(R u96 Z1235 96),(R u37 Z2312 37),Z5362,(R Z7089 u7 7)⟩⟩,⟨⟨⟨Z161,(R (R Z7754 u54 54) u118 118),Z161,Z161⟩,(R u32 Z1629 32),Z2675,Z5825⟩,⟨(R (R Z612 u74 74) u75 75),Z1859,Z3115,(R Z6300 u13 13)⟩,⟨Z1005,Z2167,Z4778,(R (R (R Z6726 u6 6) u54 54) u118 118)⟩,⟨(R (R Z1354 u74 74) u89 89),(R u112 Z2377 112),Z5505,(R (R (R Z7164 u7 7) u54 54) u118 118)⟩⟩,⟨⟨Z286,(R u113 (R u65 Z1695 65) 113),(R u113 Z2930 113),Z5862⟩,⟨(R (R Z695 u6 6) u13 13),(R Z1976 u118 118),(R u112 (R u96 Z3300 96) 112),(R (R Z6384 u54 54) u118 118)⟩,⟨Z1040,(R u11 Z2204 11),Z4985,(R (R Z6864 u54 54) u118 118)⟩,⟨(R Z1408 u89 89),(R u112 Z2435 112),Z5597,(R (R (R Z7456 u13 13) u54 54) u118 118)⟩⟩,⟨⟨Z345,Z1770,Z3006,Z5996⟩,⟨Z894,(R u112 Z2058 112),Z3456,Z6546⟩,⟨Z1148,(R Z2240 u75 75),Z5192,(R Z6964 u6 6)⟩,⟨(R u96 Z1457 96),(R u112 Z2485 112),Z5684,Z7529⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z7599,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u32 Z1575 32),(R u113 Z2616 113),Z5767⟩,⟨(R u10 Z471 10),Z1843,Z3075,(R Z6114 u7 7)⟩,⟨Z968,Z2130,Z3860,(R (R Z6656 u54 54) u118 118)⟩,⟨(R u96 Z1242 96),Z2334,Z5389,(R Z7094 u7 7)⟩⟩,⟨⟨⟨Z179,Z7780,Z179,Z179⟩,(R u96 Z1646 96),Z2679,Z5831⟩,⟨(R Z617 u74 74),Z1869,(R Z3153 u117 117),(R (R (R Z6330 u13 13) u54 54) u118 118)⟩,⟨Z1017,Z2179,Z4875,(R Z6790 u13 13)⟩,⟨(R (R Z1358 u74 74) u89 89),(R u112 Z2388 112),Z5547,(R Z7171 u7 7)⟩⟩,⟨⟨Z293,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z2958,Z5868⟩,⟨(R Z723 u74 74),Z2010,Z3331,Z6414⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u11 Z2209 11),Z4997,(R (R Z6892 u6 6) u7 7)⟩,⟨(R (R Z1412 u75 75) u89 89),(R u112 Z2473 112),Z5646,Z7491⟩⟩,⟨⟨(R Z349 u69 69),Z1796,(R (R (R Z3021 u51 51) u57 57) u187 187),Z6008⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R u112 Z2067 112),Z3616,Z6558⟩,⟨(R u85 Z1188 85),(R u48 Z2259 48),Z5241,(R Z6970 u6 6)⟩,⟨(R u85 Z1506 85),(R u113 Z2509 113),Z5696,(R (R Z7547 u54 54) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7558 u54 54) u118 118),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1534 32),(R u113 Z2550 113),Z5704⟩,⟨(R (R Z377 u6 6) u7 7),Z1809,Z3041,(R (R Z6032 u6 6) u7 7)⟩,⟨(R Z930 u81 81),Z2083,Z3656,(R (R Z6584 u54 54) u118 118)⟩,⟨(R u32 Z1215 32),(R u112 Z2275 112),Z5330,(R (R (R Z7028 u6 6) u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7618 u54 54) u118 118),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1600 96),Z2647,Z5788⟩,⟨(R (R u10 (R (R Z483 u2 2) u9 9) 10) u138 138),Z1848,Z3092,(R Z6148 u7 7)⟩,⟨(R Z985 u81 81),Z2136,Z3881,(R (R Z6684 u54 54) u118 118)⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R u48 Z2350 48),Z5413,(R Z7130 u7 7)⟩⟩,⟨⟨⟨Z187,(R (R Z7790 u54 54) u118 118),Z187,Z187⟩,(R u96 Z1652 96),(R u55 Z2807 55),Z5843⟩,⟨Z656,Z1924,(R Z3208 u118 118),(R Z6344 u13 13)⟩,⟨Z1025,(R Z2187 u74 74),Z4927,(R (R Z6801 u54 54) u118 118)⟩,⟨(R u25 (R u11 Z1374 11) 25),(R u112 Z2428 112),Z5576,(R Z7414 u13 13)⟩⟩,⟨⟨(R Z298 u69 69),Z1756,Z2994,(R Z5960 u7 7)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z2028 u119 119),Z3341,(R (R Z6432 u54 54) u118 118)⟩,⟨(R (R (R Z1119 u6 6) u21 21) u54 54),Z2227,Z5053,(R Z6952 u6 6)⟩,⟨(R u96 Z1444 96),(R u112 Z2478 112),Z5666,Z7499⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z7590,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u96 Z1548 96),(R u113 Z2557 113),Z5727⟩,⟨Z382,Z1815,Z3048,(R Z6076 u6 6)⟩,⟨(R Z934 u81 81),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3761,Z6600⟩,⟨(R u32 Z1221 32),(R u112 Z2285 112),Z5357,(R (R (R (R Z7077 u7 7) u13 13) u54 54) u118 118)⟩⟩,⟨⟨⟨Z158,Z7630,Z158,Z158⟩,(R u96 Z1605 96),Z2668,Z5816⟩,⟨(R u11 Z531 11),Z1856,Z3105,(R Z6164 u7 7)⟩,⟨Z992,(R u10 Z2156 10),Z4734,Z6712⟩,⟨(R u25 (R u10 Z1317 10) 25),(R u48 Z2364 48),Z5480,(R (R (R Z7140 u7 7) u54 54) u118 118)⟩⟩,⟨⟨⟨Z191,(R (R Z7834 u54 54) u118 118),Z191,Z191⟩,(R u96 Z1656 96),(R u113 Z2921 113),Z5857⟩,⟨(R Z668 u69 69),Z1968,Z3264,Z6378⟩,⟨Z1031,(R u11 Z2198 11),Z4946,Z6809⟩,⟨Z1395,(R u112 Z2432 112),Z5586,(R (R (R Z7448 u13 13) u54 54) u118 118)⟩⟩,⟨⟨Z335,Z1762,Z2998,Z5990⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2047 48),Z3395,Z6448⟩,⟨(R u85 Z1127 85),(R Z2237 u75 75),Z5137,(R Z6957 u6 6)⟩,⟨(R u96 Z1451 96),(R u112 Z2482 112),Z5679,Z7525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7595,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1558 96),(R u113 Z2604 113),Z5760⟩,⟨Z405,Z1822,Z3052,(R Z6098 u6 6)⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z2116,Z3830,Z6646⟩,⟨(R u96 Z1236 96),Z2327,Z5374,(R (R (R Z7090 u7 7) u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z7756,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,(R u32 Z1642 32),Z2676,Z5826⟩,⟨(R (R Z613 u74 74) u75 75),Z1860,Z3121,(R Z6314 u13 13)⟩,⟨Z1008,Z2168,Z4793,(R Z6734 u7 7)⟩,⟨(R Z1355 u89 89),(R u112 Z2378 112),Z5508,(R (R (R Z7165 u7 7) u54 54) u118 118)⟩⟩,⟨⟨Z287,(R u113 (R u65 Z1701 65) 113),(R u113 Z2933 113),Z5863⟩,⟨Z705,Z1977,(R u112 (R u96 Z3306 96) 112),Z6392⟩,⟨Z1041,(R u11 Z2205 11),Z4986,Z6867⟩,⟨(R (R Z1409 u75 75) u89 89),(R u112 Z2436 112),Z5624,(R (R (R Z7474 u13 13) u54 54) u118 118)⟩⟩,⟨⟨Z346,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z3009,Z6002⟩,⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R u112 Z2061 112),Z3460,Z6548⟩,⟨(R u85 Z1175 85),(R Z2241 u75 75),Z5196,(R (R (R Z6966 u6 6) u54 54) u118 118)⟩,⟨Z1466,(R u112 Z2487 112),Z5686,Z7530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z7600 u54 54) u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1577 32),(R u113 Z2617 113),Z5779⟩,⟨(R u10 Z472 10),Z1844,Z3077,(R Z6120 u7 7)⟩,⟨Z979,Z2131,Z3861,Z6664⟩,⟨(R u96 Z1244 96),Z2340,Z5391,(R Z7101 u7 7)⟩⟩,⟨⟨⟨Z183,Z7784,Z183,Z183⟩,(R u96 Z1647 96),Z2680,Z5832⟩,⟨Z645,Z1870,(R Z3155 u117 117),(R (R (R Z6332 u13 13) u54 54) u118 118)⟩,⟨Z1018,Z2183,Z4900,(R Z6791 u13 13)⟩,⟨(R Z1359 u74 74),(R u112 Z2389 112),Z5548,(R Z7172 u7 7)⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z2959,Z5869⟩,⟨(R (R Z748 u7 7) u13 13),Z2021,Z3333,Z6416⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z2217,Z5001,(R (R Z6895 u6 6) u7 7)⟩,⟨(R u32 Z1426 32),(R u112 Z2474 112),Z5649,Z7492⟩⟩,⟨⟨(R Z350 u69 69),Z1797,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z6012 u54 54) u118 118)⟩,⟨Z920,(R u112 Z2070 112),Z3617,Z6560⟩,⟨Z1191,(R u48 Z2261 48),Z5248,(R (R (R Z6996 u6 6) u54 54) u118 118)⟩,⟨(R u85 Z1507 85),(R u113 Z2512 113),Z5697,Z7549⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7559 u54 54) u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1535 32),(R u113 Z2551 113),Z5706⟩,⟨(R Z378 u7 7),Z1812,Z3042,(R (R Z6042 u6 6) u13 13)⟩,⟨(R Z931 u81 81),Z2084,Z3660,Z6592⟩,⟨(R u32 Z1216 32),(R u112 Z2279 112),Z5336,(R (R Z7072 u7 7) u13 13)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7624 u54 54) u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1601 96),Z2648,Z5797⟩,⟨(R u11 Z518 11),Z1850,Z3101,(R (R (R Z6150 u7 7) u54 54) u118 118)⟩,⟨(R Z986 u81 81),Z2144,Z4620,(R (R Z6688 u54 54) u118 118)⟩,⟨Z1307,(R u48 Z2361 48),Z5414,(R Z7131 u7 7)⟩⟩,⟨⟨⟨Z188,(R (R Z7818 u54 54) u118 118),Z188,Z188⟩,(R u96 Z1653 96),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z5845⟩,⟨Z663,(R u37 Z1925 37),(R Z3210 u118 118),(R Z6348 u13 13)⟩,⟨Z1027,(R Z2188 u74 74),Z4932,Z6804⟩,⟨(R u25 Z1375 25),(R u112 Z2429 112),Z5581,(R (R (R Z7418 u13 13) u54 54) u118 118)⟩⟩,⟨⟨Z299,Z1759,Z2995,(R Z5970 u13 13)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2038 48),Z3392,Z6440⟩,⟨(R (R Z1121 u6 6) u54 54),Z2229,Z5056,(R Z6953 u6 6)⟩,⟨(R u96 Z1445 96),(R u112 Z2479 112),Z5668,Z7500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7591,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1549 96),(R u113 Z2558 113),Z5730⟩,⟨Z383,Z1817,Z3049,(R Z6080 u6 6)⟩,⟨Z936,Z2110,Z3764,Z6632⟩,⟨(R u96 Z1229 96),(R u112 Z2286 112),Z5359,(R Z7082 u7 7)⟩⟩,⟨⟨⟨Z159,(R (R Z7736 u54 54) u118 118),Z159,Z159⟩,(R u96 Z1606 96),Z2670,Z5823⟩,⟨(R (R u11 (R (R Z536 u3 3) u9 9) 11) u139 139),Z1857,Z3108,(R Z6168 u7 7)⟩,⟨Z993,Z2164,Z4739,(R (R Z6713 u6 6) u7 7)⟩,⟨(R u10 Z1327 10),(R u112 Z2375 112),Z5489,(R (R (R Z7153 u7 7) u54 54) u118 118)⟩⟩,⟨⟨Z192,(R u96 Z1657 96),(R u113 Z2924 113),Z5858⟩,⟨(R Z669 u69 69),(R (R Z1971 u101 101) u118 118),(R u48 (R u32 Z3280 32) 48),Z6380⟩,⟨Z1036,(R u11 Z2202 11),Z4979,(R (R Z6813 u54 54) u118 118)⟩,⟨Z1404,(R u112 Z2433 112),Z5591,(R Z7451 u13 13)⟩⟩,⟨⟨Z343,Z1763,Z2999,Z5992⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2048 48),Z3399,Z6534⟩,⟨(R u85 Z1129 85),(R Z2238 u75 75),Z5178,(R Z6958 u6 6)⟩,⟨(R u96 Z1452 96),(R u112 Z2483 112),Z5681,(R (R Z7526 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7596,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1559 96),(R u113 Z2605 113),Z5764⟩,⟨(R u65 Z450 65),Z1828,Z3054,(R (R Z6110 u7 7) u13 13)⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z2119,Z3858,Z6648⟩,⟨(R u96 Z1238 96),Z2328,Z5377,(R Z7092 u7 7)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R (R Z7760 u54 54) u118 118),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,(R u96 Z1644 96),Z2677,Z5827⟩,⟨(R (R Z614 u74 74) u75 75),Z1865,Z3141,(R Z6326 u13 13)⟩,⟨Z1014,Z2170,Z4843,(R Z6783 u13 13)⟩,⟨(R (R Z1356 u74 74) u89 89),(R u112 Z2385 112),Z5526,(R (R (R Z7166 u7 7) u54 54) u118 118)⟩⟩,⟨⟨Z289,(R u113 (R u65 Z1705 65) 113),(R u113 Z2936 113),Z5864⟩,⟨Z706,(R u55 (R u37 Z1989 37) 55),(R u112 (R u96 Z3309 96) 112),Z6396⟩,⟨(R u85 Z1070 85),(R u11 Z2207 11),Z4992,(R (R (R Z6886 u6 6) u7 7) u13 13)⟩,⟨(R (R Z1410 u75 75) u89 89),(R u48 Z2471 48),Z5644,(R Z7477 u13 13)⟩⟩,⟨⟨(R Z347 u69 69),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z3018,Z6004⟩,⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R u112 Z2064 112),Z3510,(R (R Z6550 u54 54) u118 118)⟩,⟨(R u85 Z1185 85),(R u48 Z2248 48),Z5202,(R Z6968 u6 6)⟩,⟨(R u85 Z1500 85),(R u113 Z2506 113),Z5692,(R (R Z7534 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z7603,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1578 32),Z2628,Z5780⟩,⟨(R u10 Z475 10),Z1845,Z3078,(R Z6130 u7 7)⟩,⟨Z980,Z2133,Z3862,Z6668⟩,⟨(R u96 Z1245 96),(R Z2342 u101 101),Z5393,(R (R (R Z7102 u7 7) u54 54) u118 118)⟩⟩,⟨⟨⟨Z184,Z7785,Z184,Z184⟩,(R u96 Z1648 96),(R u55 Z2795 55),Z5834⟩,⟨Z650,(R u37 Z1873 37),(R Z3157 u117 117),(R Z6338 u13 13)⟩,⟨Z1019,(R Z2184 u74 74),Z4903,Z6793⟩,⟨Z1360,(R u48 Z2402 48),Z5560,(R Z7401 u13 13)⟩⟩,⟨⟨(R Z295 u69 69),Z1749,Z2962,Z5870⟩,⟨(R Z773 u75 75),(R (R Z2024 u101 101) u119 119),Z3335,Z6426⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z2218,Z5015,(R (R (R (R Z6896 u6 6) u7 7) u54 54) u118 118)⟩,⟨(R u32 Z1431 32),(R u112 Z2475 112),Z5652,Z7494⟩⟩,⟨⟨(R Z352 u69 69),Z1798,(R (R (R Z3025 u51 51) u57 57) u187 187),Z6020⟩,⟨Z921,(R u112 Z2071 112),Z3619,Z6578⟩,⟨(R Z1199 u119 119),(R u112 Z2269 112),Z5271,(R (R (R Z7004 u6 6) u54 54) u118 118)⟩,⟨(R u85 Z1512 85),(R u113 Z2513 113),Z5698,(R (R Z7552 u54 54) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16595 ok16595)
