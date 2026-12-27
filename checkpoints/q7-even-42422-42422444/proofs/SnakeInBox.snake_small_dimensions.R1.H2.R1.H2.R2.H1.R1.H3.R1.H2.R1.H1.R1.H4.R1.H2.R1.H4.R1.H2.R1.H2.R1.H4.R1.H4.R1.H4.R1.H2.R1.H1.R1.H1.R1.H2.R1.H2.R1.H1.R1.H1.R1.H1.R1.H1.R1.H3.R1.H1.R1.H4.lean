import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29863 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 963864889196724268) (lf 1204363) (lf 1204363)) (node (lf 11879686313) (lf 9298140892434703007788) (lf 11879686313) (lf 11879686313)) (node (lf 14564368581) (lf 1157562557281550418) (lf 14564368581) (lf 14564368581)) (node (lf 66528440393817) (lf 9076897045045469675542) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 9346855575561) (lf 117658683949142) (lf 9346855575561) (lf 9346855575561)) (node (lf 516123) (lf 1135023662786642004) (lf 516123) (lf 516123)) (node (lf 1126021967399051474) (lf 1098953083654012936) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105593) (lf 1126030756914511898) (lf 2105593) (lf 2105593))) (node (node (lf 12416393367) (lf 8043492068447412797464) (lf 12416393367) (lf 12416393367)) (node (lf 1614019) (lf 78067741761550) (lf 1614019) (lf 1614019)) (node (lf 1777873) (lf 945832893064986636) (lf 1777873) (lf 1777873)) (node (lf 3473761) (lf 1108000964973576230) (lf 3473761) (lf 3473761))) (node (node (lf 31338833174537) (lf 9297942726354516951070) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449747535) (lf 3355738145) (lf 7449747535) (lf 7449747535)) (node (lf 62129856946281) (lf 882783596854001678) (lf 62129856946281) (lf 62129856946281)) (lf 927831143637172248))) (node (node (node (lf 92919001391241) (lf 1135002774548742190) (lf 92919001391241) (lf 92919001391241)) (node (lf 11363716799950966136882) (lf 927837189206294574) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804250415303) (lf 1157562559563251828) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 115454224154650) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 97316510998665) (lf 5756068777307456864272) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107757) (lf 1135043453995942008) (lf 8389107757) (lf 8389107757)) (node (lf 14832853197) (lf 1107960283043086344) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 127550328553508) (lf 3424537) (lf 3424537))) (node (node (lf 10478164998020239958028) (lf 6198817663272125448220) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14564253893) (lf 88520752578582) (lf 14564253893) (lf 14564253893)) (node (lf 65978214719528) (lf 8560172032700990390284) (lf 65978214719528) (lf 65978214719528)) (node (lf 3539321) (lf 1126007667169984562) (lf 3539321) (lf 3539321))) (node (node (lf 376876) (lf 8043735266125826129950) (lf 376876) (lf 376876)) (node (lf 1071978771065200838) (lf 141303619682340) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16577896691) (lf 9224317870850037137422) (lf 16577896691) (lf 16577896691)) (lf 819744752848519196))) (node (node (node (lf 112710479093899) (lf 963870386754863158) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802505322647) (lf 954863185017077814) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 8707502788712033533960) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 891820483057057818) (lf 2072701) (lf 2072701))) (node (node (lf 14295670937) (lf 7822131135164449013776) (lf 14295670937) (lf 14295670937)) (node (lf 4228243487) (lf 74769341095944) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 9224470989938833129480) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 1107994367903711268) (lf 3424553) (lf 3424553))) (node (node (lf 122608365592727) (lf 6641602571436743295004) (lf 122608365592727) (lf 122608365592727)) (node (lf 972891882010476680) (lf 10804838426) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 68177238007884) (lf 8781713105571002810380) (lf 68177238007884) (lf 68177238007884)) (node (lf 878285499884830736) (lf 1126029657402867762) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 3288719399) (lf 918826691416653864) (lf 3288719399) (lf 3288719399)) (node (lf 14027448465) (lf 141304022384678) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 1107967979624284182) (lf 139104933028083) (lf 139104933028083)) (lf 819744752982736926))) (node (node (node (lf 42884040622095) (lf 963883580894396494) (lf 42884040622095) (lf 42884040622095)) (node (lf 8120639529) (lf 9298140910026889052236) (lf 8120639529) (lf 8120639529)) (node (lf 2040025) (lf 882780298318921736) (lf 2040025) (lf 2040025)) (node (lf 9445872513899808129212) (lf 1062964968028782618) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118207768879251) (lf 9150666003643397701648) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 141296639705100) (lf 1564861) (lf 1564861)) (node (lf 761889) (lf 1071933684510310412) (lf 761889) (lf 761889)) (node (lf 3473729) (lf 134148203626534) (lf 3473729) (lf 3473729))) (node (node (lf 29140078370853) (lf 8855419025868775440412) (lf 29140078370853) (lf 29140078370853)) (node (lf 7315496973) (lf 129753177489434) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 78068681310222) (lf 1957999) (lf 1957999)) (node (lf 1116982327450206224) (lf 9224317901636362715206) (lf 1116982327450206224) (lf 1116982327450206224))) (node (node (lf 1071961176731410574) (lf 9150395803058917769260) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8929188018558074372242) (lf 1157555959272161348) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440148023) (lf 1107967979624382486) (lf 66528440148023) (lf 66528440148023)) (lf 918826693899681832)))) (node (node (node (node (lf 1597587) (lf 1116987276527599660) (lf 1597587) (lf 1597587)) (node (lf 16174686377) (lf 9298276000423524368428) (lf 16174686377) (lf 16174686377)) (node (lf 9003002018649834406084) (lf 1157560359734657128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077785) (lf 107756703219738) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 44531361898505) (lf 1117012565295038554) (lf 44531361898505) (lf 44531361898505)) (node (lf 8254808091) (lf 9298239994716249522262) (lf 8254808091) (lf 8254808091)) (node (lf 1810525) (lf 891787497707978760) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 3355754532) (lf 3449251) (lf 3449251))) (node (node (lf 14563877001) (lf 7600842268271616311320) (lf 14563877001) (lf 14563877001)) (node (lf 5704884293) (lf 141296773939214) (lf 5704884293) (lf 5704884293)) (node (lf 1712289) (lf 1107962482066243596) (lf 1712289) (lf 1712289)) (node (lf 3375473) (lf 1099009158747635750) (lf 3375473) (lf 3375473))) (node (node (lf 57727112224777) (lf 8043591150937750011934) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 107760797122596) (lf 7449862223) (lf 7449862223)) (node (lf 62129722499121) (lf 1062927584633176078) (lf 62129722499121) (lf 62129722499121)) (lf 981874339165716504))) (node (node (node (lf 92369178460297) (lf 927840490224205876) (lf 92369178460297) (lf 92369178460297)) (node (lf 1499191) (lf 9298276001523035996206) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 630578717038575624) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 134148203528218) (lf 2056315) (lf 2056315))) (node (node (lf 7674638256168252833928) (lf 684626316653428752) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091061) (lf 141301337702433) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 8781532959386884407304) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 137447141163044) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 6715326497336932417564) (lf 1302559) (lf 1302559)) (node (lf 14027382921) (lf 141297310908438) (lf 14027382921) (lf 14027382921)) (node (lf 136905372803241) (lf 9224254819355742208012) (lf 136905372803241) (lf 136905372803241)) (node (lf 3441021) (lf 1071965570347876402) (lf 3441021) (lf 3441021))) (node (node (lf 3020201997) (lf 9150566932148176764958) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125265038) (lf 107756703236129) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 9076870019049658892302) (lf 16577880275) (lf 16577880275)) (lf 963859940924637212))) (node (node (node (lf 112711552868493) (lf 1116992774085738550) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252279746710) (lf 9150666024534118629430) (lf 135252279746710) (lf 135252279746710)) (node (lf 8120901719) (lf 675614712641273864) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419804) (lf 1071964470836232218) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 116560313385106) (lf 6420223621556246741008) (lf 116560313385106) (lf 116560313385106)) (node (lf 12819292319) (lf 1157554855733985288) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 8707502790911056789516) (lf 14967070935) (lf 14967070935)) (node (lf 3375413) (lf 1126015363751493668) (lf 3375413) (lf 3375413))) (node (node (lf 999903581619609750) (lf 774704906270769180) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1044953874766004360) (lf 8657453082) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 132507057873101) (lf 675618011981463566) (lf 132507057873101) (lf 132507057873101)) (node (lf 756694357259911184) (lf 1126035154961088562) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 3154436111) (lf 6641611587432091074604) (lf 3154436111) (lf 3154436111)) (node (lf 1974481) (lf 141301337702450) (lf 1974481) (lf 1974481)) (node (lf 139104933028053) (lf 882787994900398102) (lf 139104933028053) (lf 139104933028053)) (lf 963859941058854942))) (node (node (node (lf 96217938927759) (lf 1117005968225271886) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 1080976069211586636) (lf 12416639129) (lf 12416639129)) (node (lf 6241869907) (lf 1062924286098096136) (lf 6241869907) (lf 6241869907)) (node (lf 69826975227967) (lf 1126015363751493658) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 100615985488019) (lf 5829873772398985314328) (lf 100615985488019) (lf 100615985488019)) (node (lf 2105535) (lf 945844441829752844) (lf 2105535) (lf 2105535)) (node (lf 1056849) (lf 76969169682444) (lf 1056849) (lf 1056849)) (node (lf 3391821) (lf 945863679390810150) (lf 3391821) (lf 3391821))) (node (node (lf 30239724216359) (lf 1080949680932519964) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724033677) (lf 134151224066074) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438094895) (lf 1062927584633061390) (lf 69826438094895) (lf 69826438094895)) (node (lf 878287699444989976) (lf 9224471024023693590598) (lf 878287699444989976) (lf 878287699444989976))) (node (node (lf 3288719377) (lf 7600977387255553949740) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158341) (lf 1157540566243360838) (lf 64327135158341) (lf 64327135158341)) (node (lf 65978684325942) (lf 1044917583901769750) (lf 65978684325942) (lf 65978684325942)) (lf 981891932425502760)))) (node (node (node (node (lf 565257) (lf 819750800632234030) (lf 565257) (lf 565257)) (node (lf 1482805) (lf 819750798149206062) (lf 1482805) (lf 1482805)) (node (lf 65427317907539) (lf 1157559260491448428) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955257345633878072) (lf 129749620129818) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82208726765350394861289480) (lf 1117024659922944112) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 499765) (lf 9150666044325327929434) (lf 499765) (lf 499765)) (node (lf 6241869853) (lf 1098953083654029320) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 127550328455204) (lf 3383707) (lf 3383707))) (node (node (lf 6107144219) (lf 918817895323631640) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 1157552657113350158) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1044912086343630860) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 1126035154961088550) (lf 3482023) (lf 3482023))) (node (node (lf 128105521160329) (lf 8043699237328807100446) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929432590) (lf 141300532297764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991730552880) (lf 7305793436785970806798) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 1134996726496591896))) (node (node (node (lf 24740957921293) (lf 981891933230809140) (lf 24740957921293) (lf 24740957921293)) (node (lf 65425170161715) (lf 819754096684089396) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804653068487) (lf 8707493781512778776584) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523833435) (lf 108856349179930) (lf 8523833435) (lf 8523833435))) (node (node (lf 10537345171) (lf 7600761199080276983824) (lf 10537345171) (lf 10537345171)) (node (lf 1564735) (lf 141303619682337) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 8707754990291166740488) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 1062957271447273508) (lf 3490077) (lf 3490077))) (node (node (lf 52228882915343) (lf 7895918118056491204636) (lf 52228882915343) (lf 52228882915343)) (node (lf 15638077637) (lf 1157555956185153558) (lf 15638077637) (lf 15638077637)) (node (lf 16040960235) (lf 9002902897670079692812) (lf 16040960235) (lf 16040960235)) (node (lf 3359103) (lf 1062964968028782642) (lf 3359103) (lf 3359103))) (node (node (lf 59926403915789) (lf 9298239963929923944478) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 127550328455201) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 82466727739414) (lf 68727597867093) (lf 68727597867093)) (lf 1116982328255512604))) (node (node (node (lf 918828891648401546) (lf 927853684363739212) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825655861) (lf 1135007170112225334) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 7748308125674411048968) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 945864778902454298) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 30238650343447) (lf 9297933711458680799248) (lf 30238650343447) (lf 30238650343447)) (node (lf 516129) (lf 1157562552315494408) (lf 516129) (lf 516129)) (node (lf 14967038111) (lf 7305586270103599759372) (lf 14967038111) (lf 14967038111)) (node (lf 3424567) (lf 1126029657402867748) (lf 3424567) (lf 3424567))) (node (node (lf 270367) (lf 819740902544556060) (lf 270367) (lf 270367)) (node (lf 737356) (lf 107760797122586) (lf 737356) (lf 737356)) (node (lf 139104396091565) (lf 78068681228302) (lf 139104396091565) (lf 139104396091565)) (node (lf 819744752043212816) (lf 8560235113882099269700) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 61026049777679) (lf 783720901618548780) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033618231379) (lf 141303216980018) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 1107967979624366102) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1080953531370700830))) (node (node (node (lf 113810124955787) (lf 981901280086278228) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622837) (lf 9150666037728258162766) (lf 16711622837) (lf 16711622837)) (node (lf 6107586587) (lf 1125974681820807176) (lf 6107586587) (lf 6107586587)) (node (lf 115457138711704186097745982) (lf 1108013059601661978) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 963870386017198226) (lf 7600761203478323494936) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2105533) (lf 1157555955514064908) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 1044912086343516172) (lf 1827033) (lf 1827033)) (node (lf 3391829) (lf 1107993268392067110) (lf 3391829) (lf 3391829))) (node (node (lf 3624255527) (lf 6641602572536254922782) (lf 3624255527) (lf 3624255527)) (node (lf 130305886822541) (lf 137447141023770) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507191861423) (lf 78068681326606) (lf 132507191861423) (lf 132507191861423)) (node (lf 774708756306296856) (lf 9224435001823744327762) (lf 774708756306296856) (lf 774708756306296856))) (node (node (lf 7583703085) (lf 9298077842039919706156) (lf 7583703085) (lf 7583703085)) (node (lf 12544308438262711230532) (lf 1157555959406379078) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 135805995245751) (lf 1125982378402398230) (lf 135805995245751) (lf 135805995245751)) (lf 92369916510248)))) (node (node (node (node (lf 1170973288927690760) (lf 963865988708352046) (lf 1170973288927690760) (lf 1170973288927690760)) (node (lf 64325524299827) (lf 8043708253324154880046) (lf 64325524299827) (lf 64325524299827)) (node (lf 65427317907479) (lf 1157559260625666158) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775325369) (lf 137447141048346) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 82209907429036952849055752) (lf 1135043456478969976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074925) (lf 1135026961321525338) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 945830694041829384) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 137447141064740) (lf 3457297) (lf 3457297))) (node (node (lf 10478020867438799962124) (lf 9150666008041444212760) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5772001351) (lf 1157555955648282638) (lf 5772001351) (lf 5772001351)) (node (lf 133056612024482) (lf 1107962482066341900) (lf 133056612024482) (lf 133056612024482)) (node (lf 3424633) (lf 1062957271447273522) (lf 3424633) (lf 3424633))) (node (node (lf 127555698237576) (lf 8855364983772758523934) (lf 127555698237576) (lf 127555698237576)) (node (lf 131406606491847) (lf 141302814277668) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192074449) (lf 9224254820455253835790) (lf 132507192074449) (lf 132507192074449)) (lf 756694358065217564))) (node (node (node (lf 86321394720907) (lf 98966986276916) (lf 86321394720907) (lf 86321394720907)) (node (lf 65425170161703) (lf 1080962875072053300) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571270) (lf 639585916427550728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138555311407322) (lf 130849266090010) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 14295474323) (lf 6346391609265000529936) (lf 14295474323) (lf 14295474323)) (node (lf 1040447) (lf 1157502079175065608) (lf 1040447) (lf 1040447)) (node (lf 8523604059) (lf 8781695088973470040072) (lf 8523604059) (lf 8523604059)) (node (lf 3440927) (lf 945864778902454308) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614550798358) (lf 9297870667660967264284) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15637979273) (lf 2416189466) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930637) (lf 8781596011980690964492) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473791) (lf 1126015363751493682) (lf 3473791) (lf 3473791))) (node (node (lf 1062952877965025420) (lf 6641602578033813061672) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965201) (lf 130849265991713) (lf 7583965201) (lf 7583965201)) (node (lf 68177774944340) (lf 1044917583901573142) (lf 68177774944340) (lf 68177774944340)) (lf 774708756708950046))) (node (node (node (lf 25840603766799) (lf 1080976071694614604) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 7896161338824648720460) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 9076473698983914684424) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180221) (lf 1098987168514752538) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 29688827412503) (lf 918813497277120528) (lf 29688827412503) (lf 29688827412503)) (node (lf 466993) (lf 88520081489932) (lf 466993) (lf 466993)) (node (lf 778321) (lf 76969169600524) (lf 778321) (lf 778321)) (node (lf 3522875) (lf 115454224252966) (lf 3522875) (lf 3522875))) (node (node (lf 1319071) (lf 918820094346887196) (lf 1319071) (lf 1319071)) (node (lf 7315529805) (lf 115459526115354) (lf 7315529805) (lf 7315529805)) (node (lf 1135039063399415980) (lf 1071934784021938190) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 963877532305375248) (lf 9003074065242245660740) (lf 963877532305375248) (lf 963877532305375248))) (node (node (lf 104465417232526) (lf 7822230229749414133804) (lf 104465417232526) (lf 104465417232526)) (node (lf 120410953392339) (lf 137447141163041) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982617780) (lf 945838390623125526) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 774711505823563816))) (node (node (node (lf 927828394321764490) (lf 981902379597906006) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 499763) (lf 8043744303011894837332) (lf 499763) (lf 499763)) (node (lf 138003542139091) (lf 891787497707962376) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 1108015258624950298) (lf 1056893) (lf 1056893))) (node (node (lf 10330573028833030774806) (lf 6198817661073102192664) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1450145) (lf 1157507577135939598) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 1125976880844144652) (lf 1810649) (lf 1810649)) (node (lf 3539291) (lf 1071965570347876390) (lf 3539291) (lf 3539291))) (node (node (lf 22542605918217) (lf 9297933719155262193694) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472298815628) (lf 2550431777) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1080995317913600174) (lf 1044913185855160334) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 810737553325326360) (lf 9003083092232709718120) (lf 810737553325326360) (lf 810737553325326360))) (node (node (lf 11879702701) (lf 8043735273822407524396) (lf 11879702701) (lf 11879702701)) (node (lf 14832804051) (lf 1157552661676752978) (lf 14832804051) (lf 14832804051)) (node (lf 136356019486902) (lf 9224263832052555104278) (lf 136356019486902) (lf 136356019486902)) (lf 819749701120606252))))) (node (node (node (node (node (lf 1335435) (lf 981879287706239020) (lf 1335435) (lf 1335435)) (node (lf 11879686289) (lf 981879285223211052) (lf 11879686289) (lf 11879686289)) (node (lf 14832804037) (lf 1157554862176436328) (lf 14832804037) (lf 14832804037)) (node (lf 66528440393785) (lf 9224480004834669281302) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 26939175854093) (lf 117660831432790) (lf 26939175854093) (lf 26939175854093)) (node (lf 1007679) (lf 9298140915524447191126) (lf 1007679) (lf 1007679)) (node (lf 137453853442267) (lf 1107960283042971656) (lf 137453853442267) (lf 137453853442267)) (node (lf 2105585) (lf 1108019656671526938) (lf 2105585) (lf 2105585))) (node (node (lf 14563877015) (lf 711652312464211992) (lf 14563877015) (lf 14563877015)) (node (lf 1630403) (lf 78073982910478) (lf 1630403) (lf 1630403)) (node (lf 2105561) (lf 1044912086343532556) (lf 2105561) (lf 2105561)) (node (lf 3490145) (lf 1126015363751493670) (lf 3490145) (lf 3490145))) (node (node (lf 57727112241161) (lf 783713205037154334) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 8657453092) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946257) (lf 891790796242960398) (lf 62129856946257) (lf 62129856946257)) (lf 927848735823216664))) (node (node (node (lf 10268844169) (lf 95668451393582) (lf 10268844169) (lf 10268844169)) (node (lf 11363716799950966136868) (lf 9150666020136072118318) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119311441649815) (lf 1126035157578367094) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 127550328455194) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 114908697043081) (lf 5829855753602429288464) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107741) (lf 88520082333708) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 1125974681821003784) (lf 16980353243) (lf 16980353243)) (node (lf 3473689) (lf 129749620244516) (lf 3473689) (lf 3473689))) (node (node (lf 14832345229) (lf 6346391615862070296604) (lf 14832345229) (lf 14832345229)) (node (lf 15637995717) (lf 82465788272662) (lf 15637995717) (lf 15637995717)) (node (lf 7517052968) (lf 8707745985290935238668) (lf 7517052968) (lf 7517052968)) (node (lf 3375485) (lf 945864778902454322) (lf 3375485) (lf 3375485))) (node (node (lf 1417261) (lf 954849990877544478) (lf 1417261) (lf 1417261)) (node (lf 999913480378695822) (lf 137449758998564) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846332147) (lf 9224416950041839468558) (lf 16846332147) (lf 16846332147)) (lf 918823944650850332))) (node (node (node (lf 112711552835723) (lf 963877534855512118) (lf 112711552835723) (lf 112711552835723)) (node (lf 104465954168982) (lf 963870384271835190) (lf 104465954168982) (lf 104465954168982)) (node (lf 9076798001593970114710) (lf 9002650693891923230728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 945863679390810138) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14295670941) (lf 8043492064049366286352) (lf 14295670941) (lf 14295670941)) (node (lf 8523341871) (lf 1157532865501102088) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 9224479997138087886856) (lf 8523604047) (lf 8523604047)) (node (lf 3522857) (lf 1126008766681628708) (lf 3522857) (lf 3522857))) (node (node (lf 122608365592719) (lf 7527046286976412385308) (lf 122608365592719) (lf 122608365592719)) (node (lf 1044949476048404616) (lf 8657354778) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 68177238007852) (lf 9003074034455920082956) (lf 68177238007852) (lf 68177238007852)) (node (lf 734172510832263184) (lf 1108016358136594482) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 3288719375) (lf 927833890671411240) (lf 3288719375) (lf 3288719375)) (node (lf 1712333) (lf 107762944606258) (lf 1712333) (lf 1712333)) (node (lf 139104664576213) (lf 1125982378402201622) (lf 139104664576213) (lf 139104664576213)) (lf 918823944785068062))) (node (node (node (lf 42884040736783) (lf 963883583041880142) (lf 42884040736783) (lf 42884040736783)) (node (lf 8120639513) (lf 981896877409255500) (lf 8120639513) (lf 8120639513)) (node (lf 1777817) (lf 891787497707880456) (lf 1777817) (lf 1777817)) (node (lf 9445872510601273245884) (lf 1071972167417741338) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 100615985504407) (lf 1080943083862753296) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564857) (lf 882794047046451212) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 1107962482066145292) (lf 729169) (lf 729169)) (node (lf 3506497) (lf 135247849472038) (lf 3506497) (lf 3506497))) (node (node (lf 3020234789) (lf 9150566931048665137180) (lf 3020234789) (lf 3020234789)) (node (lf 44535388872717) (lf 141303082745882) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 882783596853886990) (lf 69826572574799) (lf 69826572574799)) (node (lf 1134996725959720976) (lf 8781713137456840015942) (lf 1134996725959720976) (lf 1134996725959720976))) (node (node (lf 130854635823246) (lf 810742499382820908) (lf 130854635823246) (lf 130854635823246)) (node (lf 8929206032956583854226) (lf 1157559257807093828) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69826975031351) (lf 882787994900512790) (lf 69826975031351) (lf 69826975031351)) (lf 927833893154439208)))) (node (node (node (node (lf 106663500726410) (lf 1135001675037114412) (lf 106663500726410) (lf 106663500726410)) (node (lf 16174686353) (lf 1116987274044571692) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1126027460996972648) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 108856349065242) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 26939175837705) (lf 1117012567442522202) (lf 26939175837705) (lf 26939175837705)) (node (lf 1007643) (lf 1080981566769725526) (lf 1007643) (lf 1007643)) (node (lf 6241869909) (lf 945830694041731080) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 107756703236132) (lf 3482023) (lf 3482023))) (node (node (lf 7969822190145161576584) (lf 6715425574329711493144) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5637767237) (lf 1157532865903755278) (lf 5637767237) (lf 5637767237)) (node (lf 9445732885817342951584) (lf 882782497342373900) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408241) (lf 1108016358136594470) (lf 3408241) (lf 3408241))) (node (node (lf 89464347826477860678582308) (lf 7896026205547059920926) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7449731087) (lf 108856349065249) (lf 7449731087) (lf 7449731087)) (node (lf 111225898279995991999184976) (lf 1071934784022134798) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 981891931351760920))) (node (node (node (lf 9597722763) (lf 954862087988478004) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1116988373556199470) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 630578717978099720) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979483) (lf 135247849373722) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1237139) (lf 5829873768000938803216) (lf 1237139) (lf 1237139)) (node (lf 12684992669) (lf 141302814277665) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 9076680864566774104072) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 891820483057057828) (lf 3391773) (lf 3391773))) (node (node (lf 17044242358287) (lf 7526983236581629083676) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638143175) (lf 1157532866440626198) (lf 15638143175) (lf 15638143175)) (node (lf 16175145129) (lf 8560181039900245147660) (lf 16175145129) (lf 16175145129)) (node (lf 3473789) (lf 1107994367903711282) (lf 3473789) (lf 3473789))) (node (node (lf 7315234853) (lf 9298140884738121613342) (lf 7315234853) (lf 7315234853)) (node (lf 1071978770998018190) (lf 107762944606246) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 9224480000436622770190) (lf 16846315731) (lf 16846315731)) (lf 981874339434151964))) (node (node (node (lf 112711552966797) (lf 1135007172595253302) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287310998) (lf 1080963974583681078) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973401625) (lf 675614713312362504) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 1098986069003108378) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 116560313417874) (lf 6641602564839673528336) (lf 116560313417874) (lf 116560313417874)) (node (lf 12819226783) (lf 1157555955245629448) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 8781289767206029213708) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 1108013059601661988) (lf 3391797) (lf 3391797))) (node (node (lf 999903581619609742) (lf 8043564128240474112028) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 6107553869) (lf 17247387674) (lf 6107553869) (lf 6107553869)) (node (lf 139104127639757) (lf 675618012786769934) (lf 139104127639757) (lf 139104127639757)) (node (lf 774708755769425936) (lf 7748524331441874059332) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 7449468967) (lf 7600842279266732589100) (lf 7449468967) (lf 7449468967)) (node (lf 1712273) (lf 127554154201138) (lf 1712273) (lf 1712273)) (node (lf 139104933028021) (lf 891795194289356822) (lf 139104933028021) (lf 139104933028021)) (lf 963877533244899358))) (node (node (node (lf 113810124972175) (lf 1135020366734786638) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622839) (lf 9298276018015710412876) (lf 16711622839) (lf 16711622839)) (node (lf 6376087635) (lf 1071931485487054856) (lf 6376087635) (lf 6376087635)) (node (lf 115457138711704186634747998) (lf 1062977062656868378) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 118209782210711) (lf 6346382606463792283672) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548473) (lf 1157540562351046668) (lf 1548473) (lf 1548473)) (node (lf 663585) (lf 882782497342259212) (lf 663585) (lf 663585)) (node (lf 3457357) (lf 1044942872669356070) (lf 3457357) (lf 3457357))) (node (node (lf 29689901285415) (lf 1116978477951549468) (lf 29689901285415) (lf 29689901285415)) (node (lf 130306155323533) (lf 141303619682330) (lf 130306155323533) (lf 130306155323533)) (node (lf 69276749652014) (lf 1071934784022020110) (lf 69276749652014) (lf 69276749652014)) (node (lf 734173610880778264) (lf 9224480031222948347974) (lf 734173610880778264) (lf 734173610880778264))) (node (node (lf 7583703087) (lf 8043699245025388494892) (lf 7583703087) (lf 7583703087)) (node (lf 12544200349672429731908) (lf 1157552660871446598) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69277219209270) (lf 1062931982679687190) (lf 69277219209270) (lf 69277219209270)) (lf 1080956280485314600)))) (node (node (node (node (lf 303117) (lf 918829992434565166) (lf 303117) (lf 303117)) (node (lf 31339638579237) (lf 7600977388355065577518) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 1157560360003092588) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554793) (lf 130849265975322) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82209907356971112272592904) (lf 1135039058432458864) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 499757) (lf 9298239996915272777818) (lf 499757) (lf 499757)) (node (lf 6241820749) (lf 1107960283042988040) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 130849265991716) (lf 3375377) (lf 3375377))) (node (node (lf 6107160603) (lf 927825094578389016) (lf 6107160603) (lf 6107160603)) (node (lf 5772001351) (lf 1157554856136638478) (lf 5772001351) (lf 5772001351)) (node (lf 1990851) (lf 1062926485121548300) (lf 1990851) (lf 1990851)) (node (lf 3506545) (lf 891820483057057842) (lf 3506545) (lf 3506545))) (node (node (lf 101166882300040) (lf 8855355976573503766558) (lf 101166882300040) (lf 101166882300040)) (node (lf 131405666967751) (lf 141301337702436) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279994892218925104) (lf 7748515294555805351950) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 89620399243288))) (node (node (node (lf 42333143965709) (lf 1080962877555081268) (lf 42333143965709) (lf 42333143965709)) (node (lf 30239992635415) (lf 918833288486420532) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 5534662808028219293704) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067163867) (lf 115454224252954) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 12147957907) (lf 8043483056850111528976) (lf 12147957907) (lf 12147957907)) (node (lf 516151) (lf 141303753916449) (lf 516151) (lf 516151)) (node (lf 9298154428528259072156) (lf 8781541966586139164680) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3522845) (lf 1071964470836232228) (lf 3522845) (lf 3522845))) (node (node (lf 34636696838159) (lf 8043492070646436053020) (lf 34636696838159) (lf 34636696838159)) (node (lf 14027366537) (lf 1157559254720086038) (lf 14027366537) (lf 14027366537)) (node (lf 16846266603) (lf 9076689873965052117004) (lf 16846266603) (lf 16846266603)) (node (lf 3383707) (lf 1071972167417741362) (lf 3383707) (lf 3383707))) (node (node (lf 103365905588364) (lf 1080950780444147742) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465169) (lf 127552006717478) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 882787994900316182) (lf 68727597867061) (lf 68727597867061)) (lf 1134996726765027356))) (node (node (node (lf 918828892453707914) (lf 954875282128011340) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825655849) (lf 8855365009061525962828) (lf 3825655849) (lf 3825655849)) (node (lf 14564384981) (lf 8559964864919107715080) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245805) (lf 1044943972181000218) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 47830836387863) (lf 774698309201002512) (lf 47830836387863) (lf 47830836387863)) (node (lf 499769) (lf 1157503178955145228) (lf 499769) (lf 499769)) (node (lf 14966972575) (lf 9076473701182937939980) (lf 14966972575) (lf 14966972575)) (node (lf 3359035) (lf 1108016358136594468) (lf 3359035) (lf 3359035))) (node (node (lf 270365) (lf 8043699236229295472668) (lf 270365) (lf 270365)) (node (lf 737358) (lf 141300398063642) (lf 737358) (lf 737358)) (node (lf 132507057627309) (lf 882783596853805070) (lf 132507057627309) (lf 132507057627309)) (node (lf 918823943845543952) (lf 8781596042767016542276) (lf 918823943845543952) (lf 918823943845543952))) (node (node (lf 91277957943850287122137102) (lf 6715425585324827770924) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5772050515) (lf 141303619682354) (lf 5772050515) (lf 5772050515)) (node (lf 1135043461982863540) (lf 82466727837718) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 1116982328389730334))) (node (node (node (lf 113811198697611) (lf 1135023665269669972) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416524441) (lf 9298239990318203011150) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694811) (lf 74769341120520) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711701987074490430) (lf 1126027458379579418) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 963870386419851410) (lf 8043483061248158040088) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1515697) (lf 1157559254048997388) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 1062926485121433612) (lf 1827025) (lf 1827025)) (node (lf 3424597) (lf 945864778902454310) (lf 3424597) (lf 3424597))) (node (node (lf 1384489) (lf 7527046288075924013086) (lf 1384489) (lf 1384489)) (node (lf 130306960629901) (lf 137449758998554) (lf 130306960629901) (lf 130306960629901)) (node (lf 131407411798191) (lf 882783596853903374) (lf 131407411798191) (lf 131407411798191)) (node (lf 878296495538143256) (lf 9224444009022999085138) (lf 878296495538143256) (lf 878296495538143256))) (node (node (lf 3288670225) (lf 918828890439909420) (lf 3288670225) (lf 3288670225)) (node (lf 119311307530437) (lf 1157559257941311558) (lf 119311307530437) (lf 119311307530437)) (node (lf 136356019716310) (lf 8781532967083465801750) (lf 136356019716310) (lf 136356019716310)) (lf 783720904101576748)))) (node (node (node (node (lf 1122313) (lf 981880387217866798) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 8855364992568851546158) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 1157560360137310318) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641238713) (lf 3355754522) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 79724190736521) (lf 136350381621368) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074909) (lf 9298276037806919712880) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1044909887320375304) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 107756703334436) (lf 3490065) (lf 3490065))) (node (node (lf 10478164982626875817996) (lf 1080947481909264408) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14430101703) (lf 1157559254183215118) (lf 14430101703) (lf 14430101703)) (node (lf 1908841) (lf 1125976880844259340) (lf 1908841) (lf 1908841)) (node (lf 3449251) (lf 1071964470836232242) (lf 3449251) (lf 3449251))) (node (node (lf 1044936280432255112) (lf 9298086841542593069086) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 122609439662223) (lf 141303082745892) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464107209818288) (lf 8707754993589701623822) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 774708756574732316))) (node (node (node (lf 95117487743115) (lf 918834390481076278) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633159703) (lf 1135006070600597556) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 639585917232857096) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138555311341786) (lf 134148203626522) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 14295670931) (lf 6420178585559972954128) (lf 14295670931) (lf 14295670931)) (node (lf 4228309039) (lf 639585916092006408) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 9003056017858387312648) (lf 6376087583) (lf 6376087583)) (node (lf 3473695) (lf 1044943972181000228) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614550798350) (lf 711654511487467548) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15638077577) (lf 10804822042) (lf 15638077577) (lf 15638077577)) (node (lf 68727060930605) (lf 9224317869750525509644) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506559) (lf 1062977062656868402) (lf 3506559) (lf 3506559))) (node (node (lf 129754989961356) (lf 9150359772062875484200) (lf 129754989961356) (lf 129754989961356)) (node (lf 14027448525) (lf 141303216980006) (lf 14027448525) (lf 14027448525)) (node (lf 68177774944308) (lf 1062931982679490582) (lf 68177774944308) (lf 68177774944308)) (lf 878296495940796446))) (node (node (node (lf 43432789811215) (lf 1135019267223158860) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 954875279644983372) (lf 3825639449) (lf 3825639449)) (node (lf 1777877) (lf 74769206820872) (lf 1777877) (lf 1777877)) (node (lf 139104664527069) (lf 1107994367903711258) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 47282624118807) (lf 8855364976076177129488) (lf 47282624118807) (lf 47282624118807)) (node (lf 466977) (lf 141296639623180) (lf 466977) (lf 466977)) (node (lf 778273) (lf 882782497342177292) (lf 778273) (lf 778273)) (node (lf 3375425) (lf 127550328553510) (lf 3375425) (lf 3375425))) (node (node (lf 1319069) (lf 8043708243428550230044) (lf 1319069) (lf 1319069)) (node (lf 7315497029) (lf 141301337702426) (lf 7315497029) (lf 7315497029)) (node (lf 1080994218401956012) (lf 1107963581577773070) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 981874338628845584) (lf 9224471022924181962820) (lf 981874338628845584) (lf 981874338628845584))) (node (node (lf 130854635831471) (lf 7896017206044386557996) (lf 130854635831471) (lf 130854635831471)) (node (lf 120410953375891) (lf 141304022384690) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 1062931982679588886) (lf 2023543) (lf 2023543)) (lf 783718705078321192))) (node (node (node (lf 927837190414786698) (lf 1080981569252753494) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 499739) (lf 9150548947436481200212) (lf 499739) (lf 499739)) (node (lf 138003676356819) (lf 945830694041714696) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 1126029657402867738) (lf 1056889) (lf 1056889))) (node (node (lf 84628054252200188107210760) (lf 6346391613663047041048) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105521) (lf 88520215707662) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 76969169698828) (lf 1810641) (lf 1810641)) (node (lf 3375457) (lf 1107994367903711270) (lf 3375457) (lf 3375457))) (node (node (lf 57727112241189) (lf 774706005782396958) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 10804838436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957436039342) (lf 1071934784022036494) (lf 131957436039342) (lf 131957436039342)) (node (lf 819744752580083736) (lf 9076870068527682142312) (lf 819744752580083736) (lf 819744752580083736))) (node (node (lf 11879702697) (lf 954857687458938924) (lf 11879702697) (lf 11879702697)) (node (lf 134704470319301) (lf 1157554860700041298) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928128694) (lf 8560235088593331830806) (lf 135805928128694) (lf 135805928128694)) (lf 918828892922937388))))) (node (node (node (node (node (lf 1597579) (lf 981891932693938220) (lf 1597579) (lf 1597579)) (node (lf 16174686381) (lf 9150666019036560490540) (lf 16174686381) (lf 16174686381)) (node (lf 16443482325) (lf 1157555961688080488) (lf 16443482325) (lf 16443482325)) (node (lf 66528440295513) (lf 2550431770) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 44531361898509) (lf 1080983768276009050) (lf 44531361898509) (lf 44531361898509)) (node (lf 417819) (lf 981902374967394390) (lf 417819) (lf 417819)) (node (lf 137453719216338) (lf 74770146443272) (lf 137453719216338) (lf 137453719216338)) (node (lf 3375365) (lf 1126034055449444378) (lf 3375365) (lf 3375365))) (node (node (lf 101715094462601) (lf 6641602569237720039448) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 141296773922830) (lf 1728707) (lf 1728707)) (node (lf 1777825) (lf 1062926485121449996) (lf 1777825) (lf 1777825)) (node (lf 3514795) (lf 1071986461069115430) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128485) (lf 6715425577628246376478) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 17247387684) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913457) (lf 945833992576712718) (lf 62129856913457) (lf 62129856913457)) (lf 963859940656201752))) (node (node (node (lf 11342585993) (lf 819754099167117364) (lf 11342585993) (lf 11342585993)) (node (lf 16443187381) (lf 9298239972726016966702) (lf 16443187381) (lf 16443187381)) (node (lf 135804250415255) (lf 1157562559697469558) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302006923448) (lf 129749620146202) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7674638256168252850316) (lf 6346364587667236257808) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058221) (lf 141296773898254) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 7305793433487435923464) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 130849266090020) (lf 3490073) (lf 3490073))) (node (node (lf 14832607389) (lf 6420178592157042720796) (lf 14832607389) (lf 14832607389)) (node (lf 13356277897) (lf 141297310793750) (lf 13356277897) (lf 13356277897)) (node (lf 8053923880) (lf 8781532961585907662860) (lf 8053923880) (lf 8053923880)) (node (lf 3391869) (lf 1044943972181000242) (lf 3391869) (lf 3391869))) (node (node (lf 3288703013) (lf 8043744273325080887326) (lf 3288703013) (lf 3288703013)) (node (lf 1071971074416623758) (lf 141304022384676) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443662547) (lf 8781713106670514438158) (lf 16443662547) (lf 16443662547)) (lf 927831143905607708))) (node (node (node (lf 95118293082253) (lf 981884785264377910) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252682408119) (lf 9298140897932261146678) (lf 135252682408119) (lf 135252682408119)) (node (lf 1777753) (lf 9076437670186895654920) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 1044942872669356058) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 98966516727954) (lf 9297870661063897497616) (lf 98966516727954) (lf 98966516727954)) (node (lf 8523341855) (lf 1157540562082611208) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 639588115316588556) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 1062964968028782628) (lf 3359023) (lf 3359023))) (node (node (lf 855771900802154638) (lf 8043555121041219354652) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1044953874094915720) (lf 3355713562) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 61579966644268) (lf 9224434963340837355532) (lf 61579966644268) (lf 61579966644268)) (node (lf 734173610343907344) (lf 1126030756914511922) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 7449485359) (lf 1080956278002286632) (lf 7449485359) (lf 7449485359)) (node (lf 16174948557) (lf 141300398063666) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576181) (lf 82465922514966) (lf 139104664576181) (lf 139104664576181)) (lf 927831144039825438))) (node (node (node (lf 87420906365067) (lf 981897979403911246) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639157) (lf 9150666036628746534988) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 945830694041632776) (lf 16711884953) (lf 16711884953)) (node (lf 69827243729007) (lf 1098993765584617498) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 118208171548823) (lf 9298275985030361579536) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564849) (lf 1157532865769537548) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 1125976880844062732) (lf 1056857) (lf 1056857)) (node (lf 3522881) (lf 137447141163046) (lf 3522881) (lf 3522881))) (node (node (lf 3557105701) (lf 9298140883638609985564) (lf 3557105701) (lf 3557105701)) (node (lf 100344827939109294114897932) (lf 130852689133594) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574767) (lf 891790796242845710) (lf 69826572574767) (lf 69826572574767)) (node (lf 89619862372368) (lf 9076861042636729712710) (lf 89619862372368) (lf 89619862372368))) (node (node (lf 1450033) (lf 9150404810258172526636) (lf 1450033) (lf 1450033)) (node (lf 8929206034056095482002) (lf 1157560357318737988) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69277286588502) (lf 891795194289471510) (lf 69277286588502) (lf 69277286588502)) (lf 963862690173468712)))) (node (node (node (node (lf 106505) (lf 94568939765804) (lf 106505) (lf 106505)) (node (lf 3691421747) (lf 1135001672554086444) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254355) (lf 1157562558757945448) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950812216) (lf 115454224138266) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 44531361882121) (lf 1135026963804553306) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751533025017882) (lf 9298276023513268551766) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 6241869901) (lf 1044909887320277000) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 108856349081636) (lf 3514795) (lf 3514795))) (node (node (lf 2080612379) (lf 7896017195049270280216) (lf 2080612379) (lf 2080612379)) (node (lf 14295867589) (lf 1157533965415399438) (lf 14295867589) (lf 14295867589)) (node (lf 1990891) (lf 891789696731332620) (lf 1990891) (lf 1990891)) (node (lf 3441009) (lf 1126030756914511910) (lf 3441009) (lf 3441009))) (node (node (lf 89464347826477860678582280) (lf 8043600158137004769310) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197523471) (lf 108862456250404) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991999184944) (lf 1107963581577969678) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 1080953530968047640))) (node (node (node (lf 9530605707) (lf 963869287243235380) (lf 9530605707) (lf 9530605707)) (node (lf 65424767508531) (lf 1135002772065714222) (lf 65424767508531) (lf 65424767508531)) (node (lf 118211661586583) (lf 7305541231908302716936) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523849851) (lf 137447141064730) (lf 8523849851) (lf 8523849851))) (node (node (lf 1728659) (lf 6346382602065745772560) (lf 1728659) (lf 1728659)) (node (lf 16980091053) (lf 141303082745889) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 7748524298456525225992) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 945863679390810148) (lf 3440925) (lf 3440925))) (node (node (lf 34636696870935) (lf 7600770212876601507868) (lf 34636696870935) (lf 34636696870935)) (node (lf 14564253833) (lf 1157552657650221078) (lf 14564253833) (lf 14564253833)) (node (lf 16712016041) (lf 8707754992490189996044) (lf 16712016041) (lf 16712016041)) (node (lf 3506557) (lf 1126008766681628722) (lf 3506557) (lf 3506557))) (node (node (lf 7315365933) (lf 981871588641816606) (lf 7315365933) (lf 7315365933)) (node (lf 1712209) (lf 141300398063654) (lf 1712209) (lf 1712209)) (node (lf 1126035163149394130) (lf 82465788215318) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 981891931620196380))) (node (node (node (lf 774704907479523466) (lf 100066497904694) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 135252682399894) (lf 9298276005921082507318) (lf 135252682399894) (lf 135252682399894)) (node (lf 8120901717) (lf 675614713446580232) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 1107993268392067098) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 116560313417880) (lf 7527046280379342618640) (lf 116560313417880) (lf 116560313417880)) (node (lf 516153) (lf 1157559253780561928) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 675616912335618060) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 1099008059235991588) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627843072142) (lf 8043591149838238384156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6040436812) (lf 107756703195162) (lf 6040436812) (lf 6040436812)) (node (lf 130307900154029) (lf 78067741704206) (lf 130307900154029) (lf 130307900154029)) (node (lf 783715955024183312) (lf 8781541999571487998020) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 7449600047) (lf 8855220876281263800364) (lf 7449600047) (lf 7449600047)) (node (lf 16174948497) (lf 141302814277682) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 945838390623109142) (lf 136905641074869) (lf 136905641074869)) (lf 981874339568369694))) (node (node (node (lf 113811198713999) (lf 113260637438030) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 1117004866230616140) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 1098953083653931016) (lf 6376087579) (lf 6376087579)) (node (lf 115457138711704186634747966) (lf 1071984262045827098) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 819742003801809042) (lf 6420169582758764707864) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1548465) (lf 1062926486531309580) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 891789696731217932) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359055) (lf 1062957271447273510) (lf 3359055) (lf 3359055))) (node (node (lf 3087335463) (lf 1134992876461064220) (lf 3087335463) (lf 3087335463)) (node (lf 130306960629957) (lf 135250735710234) (lf 130306960629957) (lf 130306960629957)) (node (lf 61580100878382) (lf 1107963581577854990) (lf 61580100878382) (lf 61580100878382)) (node (lf 878288798956634136) (lf 9224416987425234813010) (lf 878288798956634136) (lf 878288798956634136))) (node (node (lf 3288703017) (lf 8855355984270085161004) (lf 3288703017) (lf 3288703017)) (node (lf 12544308438262711230546) (lf 1157554859894734918) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775538359) (lf 1071939182068645910) (lf 136905775538359) (lf 136905775538359)) (lf 1116985077504344104)))) (node (node (node (node (lf 565261) (lf 927837191689322542) (lf 565261) (lf 565261)) (node (lf 64325255864371) (lf 8855355985369596788782) (lf 64325255864371) (lf 64325255864371)) (node (lf 47834326425623) (lf 1126029660020228204) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 134148203511834) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 82209907429036952849072140) (lf 131952335110256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 499741) (lf 1080983765792981082) (lf 499741) (lf 499741)) (node (lf 8389369941) (lf 882780298319118344) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 134148203528228) (lf 3408145) (lf 3408145))) (node (node (lf 1286173) (lf 7896161310237346398232) (lf 1286173) (lf 1286173)) (node (lf 639047) (lf 1071934784021995534) (lf 639047) (lf 639047)) (node (lf 1990819) (lf 1071933684510507020) (lf 1990819) (lf 1990819)) (node (lf 3539313) (lf 945863679390810162) (lf 3539313) (lf 3539313))) (node (node (lf 127555698294953) (lf 9298077834343338311710) (lf 127555698294953) (lf 127555698294953)) (node (lf 114912858267791) (lf 127550328438817) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107241) (lf 8707745986390446866446) (lf 132507192107241) (lf 132507192107241)) (lf 734173611149213724))) (node (node (node (lf 42334217707533) (lf 1116991674574110772) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 8855419039062914973748) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068439) (lf 639585915622244360) (lf 135804653068439) (lf 135804653068439)) (node (lf 1135045111048913114) (lf 127550328553498) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 14295441555) (lf 702640715162943504) (lf 14295441555) (lf 14295441555)) (node (lf 516143) (lf 141304022384673) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 8781596009781667708936) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 1107993268392067108) (lf 3359007) (lf 3359007))) (node (node (lf 52228882882575) (lf 8855148809891132719132) (lf 52228882882575) (lf 52228882882575)) (node (lf 15638143173) (lf 1157560354231730198) (lf 15638143173) (lf 15638143173)) (node (lf 16846282987) (lf 8560235083095773691916) (lf 16846282987) (lf 16846282987)) (node (lf 3408255) (lf 1098993765584617522) (lf 3408255) (lf 3408255))) (node (node (lf 129754989985965) (lf 9298275992726942973982) (lf 129754989985965) (lf 129754989985965)) (node (lf 7583965261) (lf 141302814277670) (lf 7583965261) (lf 7583965261)) (node (lf 66528305913909) (lf 891795194289274902) (lf 66528305913909) (lf 66528305913909)) (lf 89620667678748))) (node (node (node (lf 918828892453732493) (lf 981896879892283468) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655833) (lf 9298086866831360507980) (lf 3825655833) (lf 3825655833)) (node (lf 1777879) (lf 8781325793804024987656) (lf 1777879) (lf 1777879)) (node (lf 139105067245789) (lf 1062958370958917658) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 47832447000599) (lf 7600842263873569800208) (lf 47832447000599) (lf 47832447000599)) (node (lf 499761) (lf 1157507577001721868) (lf 499761) (lf 499761)) (node (lf 778333) (lf 76968230076428) (lf 778333) (lf 778333)) (node (lf 3391803) (lf 107756703334438) (lf 3391803) (lf 3391803))) (node (node (lf 270361) (lf 8855355975473992138780) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 108862456250394) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 945833992576516110) (lf 139104127393965) (lf 139104127393965)) (node (lf 927831143100301328) (lf 9224317900536851087428) (lf 927831143100301328) (lf 927831143100301328))) (node (node (lf 131403519221903) (lf 7527082324569524437036) (lf 131403519221903) (lf 131403519221903)) (node (lf 6040485971) (lf 135247849472033) (lf 6040485971) (lf 6040485971)) (node (lf 1117027414004367540) (lf 882787994900414486) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 1134996726899245086))) (node (node (node (lf 113811198828687) (lf 116559172321364) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622825) (lf 1117005965742243918) (lf 16711622825) (lf 16711622825)) (node (lf 8255135771) (lf 74770146426888) (lf 8255135771) (lf 8255135771)) (node (lf 2105473) (lf 1071986461069115418) (lf 2105473) (lf 2105473))) (node (node (lf 48929945346057) (lf 9297861658262689251352) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515681) (lf 1157560353560641548) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 1071933684510392332) (lf 2105567) (lf 2105567)) (node (lf 3424599) (lf 1044943972181000230) (lf 3424599) (lf 3424599))) (node (node (lf 26940786663461) (lf 8043555122140730982430) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472298815684) (lf 137447611514906) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 131957436268750) (lf 891790796242862094) (lf 131957436268750) (lf 131957436268750)) (node (lf 783715955561054232) (lf 9076861061328427384936) (lf 783715955561054232) (lf 783715955561054232))) (node (node (lf 7583703081) (lf 8855364991469339918380) (lf 7583703081) (lf 7583703081)) (node (lf 14564368595) (lf 1157560357452955718) (lf 14564368595) (lf 14564368595)) (node (lf 136356019716278) (lf 9224254824853300346902) (lf 136356019716278) (lf 136356019716278)) (lf 810742501865848876)))) (node (node (node (node (lf 1677860873) (lf 1080959579020197934) (lf 1677860873) (lf 1677860873)) (node (lf 64325255864357) (lf 9150512897748741242926) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 1126030756914511905) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641107641) (lf 107756703236122) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 97316511015053) (lf 138549404876924) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107765) (lf 1117024657439916144) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1062924286098292744) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 108856349179940) (lf 3375385) (lf 3375385))) (node (node (lf 10478164998020239958042) (lf 9298275989428408090648) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117661570228418) (lf 1157560353694859278) (lf 117661570228418) (lf 117661570228418)) (node (lf 66528037642281) (lf 7305793435686459179020) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473785) (lf 1098986069003108402) (lf 3473785) (lf 3473785))) (node (node (lf 1044936280432255112) (lf 927828393113272350) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 131405532684431) (lf 130852689133604) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464106941382832) (lf 9076689875064563744782) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 783715955829489692))) (node (node (node (lf 112709673787531) (lf 927841589735833654) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407757334) (lf 918834387998048310) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 7231763262812585050120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135045111048913114) (lf 135247849472026) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 12147990681) (lf 6641539514444890226704) (lf 12147990681) (lf 12147990681)) (node (lf 4228309023) (lf 88519813054472) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 9076842994153359736840) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 1062958370958917668) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550765582) (lf 8043537106642709839900) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15638143113) (lf 17247272986) (lf 15638143113) (lf 15638143113)) (node (lf 62129722466349) (lf 8707908114877520871436) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539327) (lf 1071984262045827122) (lf 3539327) (lf 3539327))) (node (node (lf 1062952877965025420) (lf 7600842277067709333544) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712335) (lf 134148203528225) (lf 1712335) (lf 1712335)) (node (lf 65978550091828) (lf 1071939182068449302) (lf 65978550091828) (lf 65978550091828)) (lf 783715955963707422))) (node (node (node (lf 43433863553039) (lf 112161125810252) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 8855419052257054507084) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 74769341038600) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345131228) (lf 1126008766681628698) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87421443301523) (lf 927820696531877904) (lf 87421443301523) (lf 87421443301523)) (node (lf 401441) (lf 76968230133772) (lf 401441) (lf 401441)) (node (lf 761945) (lf 945832893064888332) (lf 761945) (lf 761945)) (node (lf 3408193) (lf 129749620244518) (lf 3408193) (lf 3408193))) (node (node (lf 1319065) (lf 7896161312436369653788) (lf 1319065) (lf 1319065)) (node (lf 5167947789) (lf 127554154201114) (lf 5167947789) (lf 5167947789)) (node (lf 1135037413930401964) (lf 1125977980355690510) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 981891930814890000) (lf 8781596043866528170054) (lf 981891930814890000) (lf 981891930814890000))) (node (node (lf 130853696299150) (lf 8043591158634331406380) (lf 130853696299150) (lf 130853696299150)) (node (lf 8929206034056162730178) (lf 1157540566109143108) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827109511255) (lf 1071939182068547606) (lf 69827109511255) (lf 69827109511255)) (lf 810740302842593320))) (node (node (node (lf 927837191354318991) (lf 1117010366271782998) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8254890011) (lf 981901275455766612) (lf 8254890011) (lf 8254890011)) (node (lf 1126021967399051474) (lf 1044909887320260616) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056881) (lf 1099009158747635738) (lf 1056881) (lf 1056881))) (node (node (lf 10330573028833030774792) (lf 6420178589958019465240) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105505) (lf 78073982828558) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 882782497342275596) (lf 2105565) (lf 2105565)) (node (lf 3408225) (lf 1062964968028782630) (lf 3408225) (lf 3408225))) (node (node (lf 26940786663433) (lf 7600842271570151194654) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 8657354788) (lf 1695823) (lf 1695823)) (node (lf 131407344681134) (lf 1098956382188912654) (lf 131407344681134) (lf 131407344681134)) (node (lf 918823944382414872) (lf 9224471044914414518380) (lf 918823944382414872) (lf 918823944382414872))) (node (node (lf 11879702673) (lf 963864886713696300) (lf 11879702673) (lf 11879702673)) (node (lf 14295916741) (lf 1157555960211685458) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 9224434968838395494422) (lf 2039929) (lf 2039929)) (lf 927836092177694764))))) (node (node (node (node (node (lf 1335443) (lf 1080958479508570156) (lf 1335443) (lf 1335443)) (node (lf 11879653521) (lf 1080958477025542188) (lf 11879653521) (lf 11879653521)) (node (lf 16443416773) (lf 1157559260223012968) (lf 16443416773) (lf 16443416773)) (node (lf 66528440295481) (lf 3355738138) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 26939175854089) (lf 1080983770423492698) (lf 26939175854089) (lf 26939175854089)) (node (lf 1007667) (lf 9150666042126304673878) (lf 1007667) (lf 1007667)) (node (lf 137453853434066) (lf 882780298319020040) (lf 137453853434066) (lf 137453853434066)) (node (lf 3416479) (lf 1126035154961088538) (lf 3416479) (lf 3416479))) (node (node (lf 12416393353) (lf 774702707247513624) (lf 12416393353) (lf 12416393353)) (node (lf 1613893) (lf 78073982926862) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 1071933684510408716) (lf 2105553) (lf 2105553)) (node (lf 3539297) (lf 1108015258624950310) (lf 3539297) (lf 3539297))) (node (node (lf 57728185999397) (lf 7896017198347805163550) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302181903) (lf 107756703219745) (lf 5302181903) (lf 5302181903)) (node (lf 62129722695761) (lf 1044913185855258638) (lf 62129722695761) (lf 62129722695761)) (lf 963877532842246168))) (node (node (node (lf 11342651529) (lf 918833290969448500) (lf 11342651529) (lf 11342651529)) (node (lf 134153036562613) (lf 1080959576537169966) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976631495) (lf 5239505895649074839560) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854496202495295672) (lf 130849265991706) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7674638256168252850312) (lf 6420151563962208682000) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058205) (lf 10805583898) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 7748515291257270468616) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 135247849472036) (lf 3522841) (lf 3522841))) (node (node (lf 990895282853224588) (lf 6641539521041959993372) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 15638077639) (lf 141297310810134) (lf 15638077639) (lf 15638077639)) (node (lf 16712081641) (lf 9002893890470824935436) (lf 16712081641) (lf 16712081641)) (node (lf 3416479) (lf 1062958370958917682) (lf 3416479) (lf 3416479))) (node (node (lf 7315267629) (lf 8855419026968287068190) (lf 7315267629) (lf 7315267629)) (node (lf 1071978771065200782) (lf 17247387686) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16846348531) (lf 9003083042754686468110) (lf 16846348531) (lf 16846348531)) (lf 954852741669879836))) (node (node (node (lf 112710479126669) (lf 1080963977066709046) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974287310998) (lf 981884782781349942) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973401685) (lf 9224011622776840503304) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366077) (lf 1062957271447273498) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 116558702772370) (lf 711647914417700880) (lf 116558702772370) (lf 116558702772370)) (node (lf 12819292335) (lf 1044909887320236040) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 639588115450806284) (lf 8523603999) (lf 8523603999)) (node (lf 3457327) (lf 1098993765584617508) (lf 3457327) (lf 3457327))) (node (node (lf 999887088878010510) (lf 9297933718055750565916) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1044953874766020744) (lf 10804936730) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 68177036410924) (lf 9076870017950147264524) (lf 68177036410924) (lf 68177036410924)) (node (lf 878288798419763216) (lf 1126034055449444402) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 4228243495) (lf 1134999473530830888) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 115459526115378) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 82466727821334) (lf 134706483601589) (lf 134706483601589)) (lf 954852741804097566))) (node (node (node (lf 96216999387275) (lf 1080977171206242382) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639145) (lf 9298239989218691383372) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 1044909887320178696) (lf 1794139) (lf 1794139)) (node (lf 69826975227999) (lf 1108000964973576218) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 118209782161559) (lf 1134986279391297552) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564833) (lf 1157533965281181708) (lf 1564833) (lf 1564833)) (node (lf 729121) (lf 76968364376076) (lf 729121) (lf 729121)) (node (lf 3547567) (lf 891820483057057830) (lf 3547567) (lf 3547567))) (node (node (lf 28590255439909) (lf 981870489130188828) (lf 28590255439909) (lf 28590255439909)) (node (lf 130306155323589) (lf 141303216979994) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856700463) (lf 945833992576598030) (lf 62129856700463) (lf 62129856700463)) (node (lf 734172511369134104) (lf 9076870049835984470086) (lf 734172511369134104) (lf 734172511369134104))) (node (node (lf 3288719401) (lf 819749698637578284) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 1157562556342026308) (lf 1744981) (lf 1744981)) (node (lf 69277286588470) (lf 945838390623223830) (lf 69277286588470) (lf 69277286588470)) (lf 981877088682983464)))) (node (node (node (node (lf 303113) (lf 810743601377476654) (lf 303113) (lf 303113)) (node (lf 3624304691) (lf 8855256906177794457646) (lf 3624304691) (lf 3624304691)) (node (lf 48934106587159) (lf 1157555961956515948) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 127550328438810) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44533509398537) (lf 119857707204698) (lf 44533509398537) (lf 44533509398537)) (node (lf 1548349) (lf 1135024762298269782) (lf 1548349) (lf 1548349)) (node (lf 8389369947) (lf 1071931485487153160) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 115454224154660) (lf 3547567) (lf 3547567))) (node (node (lf 50029859676187) (lf 819738703521300504) (lf 50029859676187) (lf 50029859676187)) (node (lf 116561924366530) (lf 1157540562485264398) (lf 116561924366530) (lf 116561924366530)) (node (lf 1925315) (lf 945832893065084940) (lf 1925315) (lf 1925315)) (node (lf 3457393) (lf 1108019656671526950) (lf 3457393) (lf 3457393))) (node (node (lf 89464347826477860678565896) (lf 819742002056183838) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61029271330831) (lf 108860308766756) (lf 61029271330831) (lf 61029271330831)) (node (lf 111225898279995991998988336) (lf 1125977980355887118) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 1116982327987077144))) (node (node (node (lf 1155085) (lf 981883685752750132) (lf 1155085) (lf 1155085)) (node (lf 65424767508519) (lf 7896026217641687826484) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 7748263089678137262088) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615707) (lf 107756703334426) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 6420169578360718196752) (lf 14161207443) (lf 14161207443)) (node (lf 16980091037) (lf 141303216980001) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 8560181037701221892104) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 1044942872669356068) (lf 3473693) (lf 3473693))) (node (node (lf 52228882915351) (lf 7822131141761518780444) (lf 52228882915351) (lf 52228882915351)) (node (lf 15637995657) (lf 1157554856673509398) (lf 15637995657) (lf 15637995657)) (node (lf 136355549880488) (lf 8781541968785162420236) (lf 136355549880488) (lf 136355549880488)) (node (lf 3539325) (lf 1044950569250865202) (lf 3539325) (lf 3539325))) (node (node (lf 7315234829) (lf 9150666011339979096094) (lf 7315234829) (lf 7315234829)) (node (lf 5436465229) (lf 141300532297766) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 82465922433046) (lf 2007157) (lf 2007157)) (lf 1080953531236483100))) (node (node (node (lf 918820095555379338) (lf 107214598553654) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1515577) (lf 1116992771602710582) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 675614714251886600) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 1126007667169984538) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 8043555114444149587984) (lf 1237015) (lf 1237015)) (node (lf 516145) (lf 1125988426656464904) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 675616913275142156) (lf 14967038159) (lf 14967038159)) (node (lf 3359031) (lf 1108015258624950308) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 8043600157037493141532) (lf 1318945) (lf 1318945)) (node (lf 639052) (lf 107762944606234) (lf 639052) (lf 639052)) (node (lf 139104396091597) (lf 78067875921934) (lf 139104396091597) (lf 139104396091597)) (node (lf 810737552788455440) (lf 9224263857341322543172) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 7449468943) (lf 9297942734051098345516) (lf 7449468943) (lf 7449468943)) (node (lf 1728595) (lf 141303082745906) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 1071939182068531222) (lf 139104664330421) (lf 139104664330421)) (lf 981891931754414110))) (node (node (node (lf 96217938911371) (lf 981901277938794580) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622745) (lf 1135019264740130892) (lf 12416622745) (lf 12416622745)) (node (lf 8255135827) (lf 1107960283042889736) (lf 8255135827) (lf 8255135827)) (node (lf 115457138711704186634616894) (lf 1099005860212703258) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 963857191877664914) (lf 7526974227183351070744) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548449) (lf 1157554856002420748) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 945832893064970252) (lf 1827037) (lf 1827037)) (node (lf 3375445) (lf 1071964470836232230) (lf 3375445) (lf 3375445))) (node (node (lf 3624206375) (lf 8043537107742221467678) (lf 3624206375) (lf 3624206375)) (node (lf 121509793800333) (lf 141303753916442) (lf 121509793800333) (lf 121509793800333)) (node (lf 69276682272814) (lf 1125977980355772430) (lf 69276682272814) (lf 69276682272814)) (node (lf 756694357796782104) (lf 9003074072938827055186) (lf 756694357796782104) (lf 756694357796782104))) (node (node (lf 3288702993) (lf 9150503889449974857772) (lf 3288702993) (lf 3288702993)) (node (lf 12544308436063486623812) (lf 1071965573770756166) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775308983) (lf 1107967979624480790) (lf 136905775308983) (lf 136905775308983)) (lf 1134999476013858856)))) (node (node (node (node (lf 565285) (lf 927848737299611694) (lf 565285) (lf 565285)) (node (lf 33538661834789) (lf 918829989951537198) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003799) (lf 1157562559026380908) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775456441) (lf 135247849357338) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82209907429036952849072136) (lf 131954482593904) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1024061) (lf 9298276025712291807322) (lf 1024061) (lf 1024061)) (node (lf 6241820701) (lf 891787497708077064) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 135247849373732) (lf 3440913) (lf 3440913))) (node (node (lf 51129237069837) (lf 981868290106933272) (lf 51129237069837) (lf 51129237069837)) (node (lf 704583) (lf 1071934785297694734) (lf 704583) (lf 704583)) (node (lf 1597603) (lf 1098955282677383180) (lf 1597603) (lf 1597603)) (node (lf 3408249) (lf 1044942872669356082) (lf 3408249) (lf 3408249))) (node (node (lf 127555161366664) (lf 8043708244528061857822) (lf 127555161366664) (lf 127555161366664)) (node (lf 131405666967695) (lf 127554154201124) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107217) (lf 8781532962685419290638) (lf 132507192107217) (lf 132507192107217)) (lf 878288799225069596))) (node (node (node (lf 42334217805837) (lf 1135006073083625524) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 9298140896832749518900) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 639585916293333000) (lf 135804116066455) (lf 135804116066455)) (node (lf 138555311407338) (lf 129749620244506) (lf 138555311407338) (lf 138555311407338))) (node (node (lf 12147990675) (lf 6198817656675055681552) (lf 12147990675) (lf 12147990675)) (node (lf 516127) (lf 137449759055994) (lf 516127) (lf 516127)) (node (lf 6376087639) (lf 9224317867551502254088) (lf 6376087639) (lf 6376087639)) (node (lf 3408159) (lf 1126007667169984548) (lf 3408159) (lf 3408159))) (node (node (lf 52231030431767) (lf 9150296715071022415900) (lf 52231030431767) (lf 52231030431767)) (node (lf 14564237449) (lf 1157562553255018518) (lf 14564237449) (lf 14564237449)) (node (lf 1941613) (lf 8707809035685718540300) (lf 1941613) (lf 1941613)) (node (lf 3441023) (lf 1108000964973576242) (lf 3441023) (lf 3441023))) (node (node (lf 129754184654988) (lf 1134993975972691998) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436448785) (lf 141303082745894) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 945838390623027222) (lf 68727329169461) (lf 68727329169461)) (lf 756694358199435294))) (node (node (node (lf 1171471) (lf 981896882039767116) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 927853681880711244) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 9002686722688942260232) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 1071965570347876378) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 47832447049751) (lf 819734305474789392) (lf 47832447049751) (lf 47832447049751)) (node (lf 499745) (lf 76968028749836) (lf 499745) (lf 499745)) (node (lf 778329) (lf 76968364294156) (lf 778329) (lf 778329)) (node (lf 3506491) (lf 108856349179942) (lf 3506491) (lf 3506491))) (node (node (lf 270353) (lf 9298077833243826683932) (lf 270353) (lf 270353)) (node (lf 5436448837) (lf 141300532297754) (lf 5436448837) (lf 5436448837)) (node (lf 1135039063399416012) (lf 1062927584632979470) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 963859940119330832) (lf 8781695121958818873412) (lf 963859940119330832) (lf 963859940119330832))) (node (node (lf 131404458745999) (lf 7600869300864496861228) (lf 131404458745999) (lf 131404458745999)) (node (lf 6040502355) (lf 141303753916466) (lf 6040502355) (lf 6040502355)) (node (lf 1135041812513849524) (lf 891795194289373206) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 89620801896478))) (node (node (node (lf 783713206245908618) (lf 981902377450422358) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622809) (lf 1135020364251758670) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 882780298319003656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056895) (lf 1099008059235991578) (lf 1056895) (lf 1056895))) (node (node (lf 10330428900450345598984) (lf 702645113209454616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2105529) (lf 1157562552583929868) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 1098955282677268492) (lf 1826977) (lf 1826977)) (node (lf 3359067) (lf 1062958370958917670) (lf 3359067) (lf 3359067))) (node (node (lf 31338833174565) (lf 8855211861385427648542) (lf 31338833174565) (lf 31338833174565)) (node (lf 990906280989720716) (lf 141304022384666) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131957436268718) (lf 945833992576614414) (lf 131957436268718) (lf 131957436268718)) (node (lf 878297595049787416) (lf 9224435013918372233320) (lf 878297595049787416) (lf 878297595049787416))) (node (node (lf 7583703057) (lf 927836089694666796) (lf 7583703057) (lf 7583703057)) (node (lf 121510330785989) (lf 1157562556476244038) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028513516011702) (lf 9076689879462610255894) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 878300894926897196)))) (node (node (node (node (lf 22541666230281) (lf 1116988376039227438) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325524299813) (lf 9298086850338686091310) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441748167) (lf 1157562559160598638) (lf 119311441748167) (lf 119311441748167)) (node (lf 136904835801273) (lf 108856349081626) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 97316511015049) (lf 138551552360572) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094009373) (lf 1135039055949430896) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 1071931485487251464) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 115454224252964) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280076) (lf 1134990677437808664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027382981) (lf 1157562552718147598) (lf 14027382981) (lf 14027382981)) (node (lf 8053981289) (lf 7748515293456293724172) (lf 8053981289) (lf 8053981289)) (node (lf 3506553) (lf 1107993268392067122) (lf 3506553) (lf 3506553))) (node (node (lf 385069) (lf 7896161313535881281566) (lf 385069) (lf 385069)) (node (lf 131406606491791) (lf 141303216980004) (lf 131406606491791) (lf 131406606491791)) (node (lf 9445818463007429755056) (lf 8781596013080202592270) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 810737553593761820))) (node (node (node (lf 95118293049483) (lf 954863187500105782) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802102669463) (lf 927841587252805686) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 7305550239107557474312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138004951548122) (lf 137447141163034) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 14295474329) (lf 7526983229984559317008) (lf 14295474329) (lf 14295474329)) (node (lf 8523341879) (lf 74769206878216) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 9003083039456151584776) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 1071965570347876388) (lf 3522847) (lf 3522847))) (node (node (lf 122606218043535) (lf 756690507761254428) (lf 122606218043535) (lf 122606218043535)) (node (lf 1044953874766020804) (lf 2550407194) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 68726792233005) (lf 9076842996352382992396) (lf 68726792233005) (lf 68726792233005)) (node (lf 734170311808974864) (lf 1108013059601662002) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 1433647) (lf 819747499614322728) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 141303753916454) (lf 16174948559) (lf 16174948559)) (node (lf 68177573347380) (lf 1098960780235325462) (lf 68177573347380) (lf 68177573347380)) (lf 810737553727979550))) (node (node (node (lf 43433863667727) (lf 112163273293900) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825541145) (lf 9150566957436944203852) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 74770146344968) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345000124) (lf 1044950569250865178) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100615582834835) (lf 7896161305839299887120) (lf 100615582834835) (lf 100615582834835)) (node (lf 96718788214909369626001440) (lf 88520081571852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761937) (lf 1062926485121351692) (lf 761937) (lf 761937)) (node (lf 3440961) (lf 130849266090022) (lf 3440961) (lf 3440961))) (node (node (lf 1319057) (lf 8043735265026314502172) (lf 1319057) (lf 1319057)) (node (lf 7315628109) (lf 141302814277658) (lf 7315628109) (lf 7315628109)) (node (lf 1135039063399170220) (lf 78067876003854) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 1080953530431176720) (lf 9076743949046417866822) (lf 1080953530431176720) (lf 1080953530431176720))) (node (node (lf 1071961176731410574) (lf 8855247897879028072492) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8043744303020015894674) (lf 1157554859760517188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69827109511223) (lf 1098960780235423766) (lf 69827109511223) (lf 69827109511223)) (lf 819747502097350696))) (node (node (node (lf 927837191354310794) (lf 1135024764781297750) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 516147) (lf 1080980467258097748) (lf 516147) (lf 516147)) (node (lf 122060556427474) (lf 1071931485487136776) (lf 122060556427474) (lf 122060556427474)) (node (lf 2105597) (lf 1108016358136594458) (lf 2105597) (lf 2105597))) (node (node (lf 10268893321) (lf 6641539518842936737816) (lf 10268893321) (lf 10268893321)) (node (lf 9445588753034933305504) (lf 141296773840910) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 891789696731234316) (lf 1810593) (lf 1810593)) (node (lf 3440993) (lf 1071972167417741350) (lf 3440993) (lf 3440993))) (node (node (lf 57727649128487) (lf 8855220868584682405918) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465223) (lf 17247289380) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 1125977980355788814) (lf 1974385) (lf 1974385)) (lf 918841536568459288)) (node (node (lf 16174686383) (lf 8855419034664868462636) (lf 16174686383) (lf 16174686383)) (node (lf 16443416787) (lf 1157560358258262098) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393833) (lf 9076870023447705403414) (lf 66528440393833) (lf 66528440393833)) (lf 954857689941966892))))))
set_option maxRecDepth 524288 in
private def p29863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x292c33f8a51061a28f429c8ac90672300a38fc3b901311536523854d0a6e1a045278683149619fc52886750a0613f427a85590aae2e8438f84dd09c61124226845114862904487830d081216bc05f80c112a2174c15185a10ca210f439280ff0d0e40fc38588d703ee164a38fcba10d0619fc2a685570d02293c528850309fa1c7c2d785b114820c34204471f948e14dc3408a4f0d06292c33f8a510cea141c17e82fb0e3e25440a9849d0546413c32882d904c2098c392872d137e243c343868d0e161ac42c98121077200bc46b802701511c7e341867f0a9a155c2ac8a470a6e1a045278a4b0cea414430887170e321c7c34386890d1a1c9438686a520aa243c0aa80fd003640fc46b905783ee0ee42c950558cfe294433a80bf017a2904518849520a70a74328505184c6097448780bd1461413e151849d0c221944826c71720971c9c39250498182243a81fc50705fa0bec02480a89f371a04341852e97a716947cd4ba18d0619fc2a685590d02293c528884d109e0bdc81f8ba0948f1534426884f148e2f4c81fc5a50a312f4e52386830d02293c2a6867f14a2213442782f70ab22e867ee8a310b6614642d58bd28d4f1a3c3534a47948e1a0c3408a4f0a9a14dc33f8a510cea0bdc2ac85571fba28c42d9829d17420c1c1868a41089a125432887290d121bcc1f84ba18d02293c3418a4b0a3a26fc28d85070a0613f42048349004e03340259042948f153429b884d109e291c28c8681149e1a0c525851d137e141c28d85030692009c487845104c6009446b83b903ee055c00d85af0cfe294433a84fd05fa0bc45d085c714620a7407e869f0d421a1c34487250d2e194404c849d005e2f8e093895097431a04527845104c61a0c52583b903ee055c2d7867f14a2290424a80fd0d3e1a8434386890de21a5c1f880150131291e341867f0a9a155c5258681149e14744df851b0cea140c27e84f505f60bdc183830d0ba229042d085a308fa06745238025064a235c21c815707720fac52146cd979a0a1c606454d8a66143429b8681149e19fc5288675209228c42e985b3053a09746108ba10a9a28f424c86510e521a24366828704412e863408a4f0cfe29445f19049146216cc28685d30d06157c1b88ba097c7143434186810cfe141c27e82fb05e206cc2af837717c6101c2e84be397c640fa824c50d0d0219fc17b82f12092174411350498a6619fc52884fd09ea030c4a88483148e0444823c62f16ed2f8e3408a4f0cfe294417b82f1208d2f4e610828717a52e865f180171741411e2d982271461411657781a91735410e27e82fd05e2049a820c0ab029140fe57982fb05e22e840d981a913cd2a465fb8385183d297e341868114be14e4548503d8d0619fc2988556a07708cc0b85039885a40ca81bc4a5024d40d62948626928f0a5c1498946a0670c0c18e501d87864072818d003024140be17484f5029540ae276902b0cdd40b62768fcd20571cc437d4ae582b612945725029858e07ec0ec5027858e090a812d00f08fd408e179902185c6076280fc5a30a314076186834095cb132c285459f8d060f242cf4ae395c62b9417f501b861a129c1bb50198d06167a80bc49f09420c3a80ac6dd05bd404e0df81a0a02316042b6500f87be0f842d584829fef3fdc16f500d8b4217d20a3c159028d402e2d385f2a0131a3c38350078ac2077a802c6890e31400e27686ab0e4e1bf21f5c48b07d540067ec811887d712dc1f54fff82b612bc025812687d7111c1e884ed07d61bf47fec7270de11c0e346870309d93fee093803f00153fe612885e305be3f347fbc6db0e631ccc3984ff588e23b227f9c7270d953fc623086249fdf11341f84fed8a6615727f5c407044d3fa629686269fcf080415281b297472e8c5d282fe9fcb05747e8850305fd3f8e09082230d5a3f8638d86cc9fbf169c28c4fdd854a089a0a2c15902893f6e29985189fb31ac416f868d0dc53f5e1428ed49f830c047e04fd5834606827e9c3010015042e0ae846302153f460ae810a9f970a8c7e54fcf8e661b4a339c677098619ca7e6c6770ce53f2e33c849d05be048436e8fc98e4e1aaa7e3c67d0b223f1616f870f0e221b827e1c6790cfa150a7e0c3fd07c53efe39986ec9f7b07240b64fbb8d0619fc53b856514e53ee628382fd05f601240524fb78bc20c5a7dac37d06a53ece1c38352941f283c29a867f0c76283c29a867f09fa13d47d2847e9f6314d47d3c6830ae9283e33f8a0f1f4e18ea7d7c3e907a93e9e7d384fd09ea11fa7d6c1cb03413eae055800a9f5307440b84fa7941e19fc7d2c5ab0c6d3e8e11a8f9e9f4305ec0b74f9f84662cd27cec0b700153e6e340867f07fe17427c4c3051f113e5e015807a9f130ff41874a25870a0d4a4e7c6830cfe28944e74a1186b60d42507c67f0a1a14cc31c84fd09ea11fc23382e905f6076c287850d1f12303c0e583530d060bdc174837d070a2fb47cc831d182610b4597824b0476283c2b18a109f13119c17482fb03b60d447cd81cb1f2e3e227cdca2503413e66340842b0be53e5e1428bd09f2b00ac7c9c09b00f53e4660d823517a13e3e1868374944b1a0c33f853d0a7e28924e7c9cf0a7227327c6c5110a1e3e2e015800a9f13072c5b34f8796ce11c45fe4f858a7a14fc5494f83839630127c0c2fb05ee06527bfc31b067d) (q (ReplayFast.packedGroup 6 0x14ba519c6830cfe28cc51f8a9e955b005c5cd4a6d85ee0bec0c9447388e6005c5d28b9314d311bc1eb447397ba2d4c5f3847307ad1bc65e78c1305ee0ba43784a638a0e140c1a44a5b8cfe296c29c853d0d86283252dc6830cfe2a7c3618a3294af0d6c5f24a4f8d0219fc05f80bd0bb1292e5208539153a291e2f08a8a94831a0433f8aa10bc22a3a061c6810cfe174c06185d0947f14f45064a338d0628ca51ecbd71f3e2efa519c5390a7e281a518c6810cfe02e405b85d893e7141c281834090bf101c18746cd8cfe29bc366868314d2217c29d86c313e5217e3668b9b10be28c41878a3294631b345cd8a311467005c5ef4a318d9a1a04536867f14de270451985b3080e30424e0c2f705e23faa4c7c2fb0d9a19fc537868314d20bc40de89f30a764112488c15703ee0ee404c8451121f098c38f48d982a63f8a38cc45101f91bc65db8245046a0d92366c68114da1a0c534867f0abe1c6437885570a663f9c29789c10a3a1b32378c67f0d061a045368a6f146625642d985570a661bc461048d78cfe1a0c375855e8e331a0c3408a6d14d200bc38c801b131e243c46b8a3304ba25646038ab10a3a2704012802711b224440fb83b908a2290a4acc6830d0219fc2e9850d0aad235e017867f0d061c6400d898f0a6e1a0450b85570a1a14cc2e888d70186256250bc2f7137f0bc4113498f8d0229b433f8a6f0b6616c45198a5b018603044ac891102a61274151812108a2098c07e89518d561c9c34f47198d0229b433f8a6f12a216cc38c8a3292a319fc341868114da29a417d82f7121e06744e0851d0aae14cc3788c0c921f19fc341855f005e14dc53486750a0e13d417d82e90a36155c81e853311ae256402288d902ae07dc1dc85930e261a3434d809500ae077c1d38a1700ba295a46bc67f14de19d427e84f502a6127415186510e5a1a34358811f09060444531484f8d161c3a38cc67f14de1a0453685b114b6030c4ac82a30a6e127433a8153005e0484358868d0e5a193c378c6290cfe29bc27e84f5090618bc53146eb85f60bc40d946e98d061a04013852e8d870bec17881b48a9b1a3c36143658a9a1a0c525867f14a2213c38c86f1147a14e41b2830f00222f7a1b2c5070e32006c281898f068e146c48783070d06292c3788a3d076a19fc528853909321a04527884d109e19d417e82fb12a200bc1b286e90dd61a1c345870b0e56164c16a81f70ca2235c2d980a7146202ec7c5498f921e15343418a4b0cfe29443788a3d0a721c6400d8681149e0bec17b8323180614740cd89be92a31bc451e87190036141c17e82fb12a1243e3788a3d0e32006c28382fd05f6243c4a8c0a9148e235a487c7190036140c2838341121e1a0c525867f14a21bc451e85390e32006c2a6850705fa0bec000802b205e2d8c0538b13131e235c095805b165e28fc18d80f2921f1c6400d85030a0e0d2428d8683149619fc52886f1147a14e43408a4f109a213c005890f017616cc51846f18e32006c34186810a0e140c4a886f1061a14bc1a446f18d06292c3408a4f12a226fc28e82610a9a19fc52886750a0e13f452085b1089a125430887170d0e1bc41f8830706e92546556854d174230444a8854d0d0219fc2ec821117c7083c5e749518a9a141c27e8f8e921f1a04527867f14a221344278675121e002c05d80b91462254412e904e974315343408a4f0cfe294428384fd0b623e3c5204aad8a9a141c27e8aad06e92b2605d800a921f1a04527884d109e114448780b500152ab633f8a5115921a045278675060e0c3452085b1089a1254556851b0c221c5c34386f107e12ab638c801b13cf0bec17b819c8e331a04527868314960bec17b87190a3614744df89e70339291e3418a4b0cfe294429c854d05f60bc45778035207d279e3418a4b0d02293c38c851d137e009446b8027121e2ab45d084fd05fa0bc4523904920a2279c0188be2a0a3153417d82f10379412633f8a510a9a1a0c52582fb05e22bbc29d903f837a279a523c68314960ee43408a4f08a205540178a4381321c7e34b86890d4203f238cc54d0d06292c33f8a510a0e13f4521853b0a72279c51e8ac90e32291c1bd802f0092012c46b895102ae07dc24e82a30e3e1a5434386ab02412b263418a4b0cfe294429c8a3d0a76279c2a68681149e2134427850305f60bdc1788263155a243c7e881bd0156010c00547198d02293c520844d0cfe29442d886831496290c29c8a3d0a76279c2a6867505f60bc430887190d121a5c824903f11ae07dc56450498d02293c520844d0cfe29442d886750c221c6434486970d06292c5218539147a14ec4f3854d05f60bc45d08ac9837a1c7e017804911ae055c38f4a438a9a1a045278683149619fc52886751592300c19783391742414438686890e322ab45218a410b6211343084a438d02293c2a68ac9155a300c19783390d06292c5d090510e1a1a243608bdf148611444878027137e005c0c74aad84c2098c4df8027121d290e2a68ac918060cbc19c868314962e84828870d0d121c643508aad0d02293c33f8a510cea184430785b3148628c407d9048a0a315343418a4b0cea141c27e84f50b2616341da83b10772158451e8a3f11ae0dec04d83a8974307d40fb89bf004a235a521c0cf0bb6153428184f518060cbc5f684410836290a523c54d0d06) (ReplayFast.packedGroup 6 0x39c4d9836504ae0af416f80e101fe03040548a7f11c611340f986110bb32714043c51b13cd020e36e86b70d3e19fc3418a9f0546054c0598681153a19d428382fd05f616cc12e86911236176426b8449089a2a2c53f86cb01ca039c4d98365057a0b7c09e8057014a238c04180868d9702cc46c8b3281071a0c28182f7059e07cc04189c5027a009c4d980e51fa1021e3418681153a17642248a8b09ae1a7c348891b04ba1b7435b867f153e0a8c0a980b30cea2b5407280e713660d9415e82df027a07cc04389c5004e2ae22ecc6810d062a7412e867f153e16cc33a87170c221a7c348891b0d9619fc3418a9f0d022a742d982110166225c59985d911b302ec2038be4912f146c3418211022a02cc28382fd05f603fc05580a911c600cc4c785070a060d2418680ca8d97146c3408683153a097433f8a9f0b660a8c24e80b305f60bdc56a88d901fe2ae40ce818913891a4612e815308a203e2059c67f0d062a7c3408a9d005e02cc48d815508a2098c3488a430d2219fc3418a9f0d022a744df8a390b66225444b8b6f001602ac5188b328d2319fc3418a9f0d022a744df8a390b661a444d980b31236098c228802f0cea0bdc17480cf01a20d9412385db0c1a1c5c34386ab16d61b2c4b44b6b82aa12747f146cb8d021a0c54e80b31236098c22886750cfe2a7c4df8a390b66033c34889b301a20d9417b82e9048e176c30687170d0e1c94365829d112a225c1108b6f001628c405c8b6b14fe1254144864c96df19fc3418a9f0d022a744df8a390b6600fc0208a070abe1b3405d8c10964b043c8234a3f82aa28fa4dfc2f7137e1a0c34889b30d022a74059891b04c611440aa867f153e19d417b82e90b5e02ec5b7900d164a03441b282470bb6168430687170d0e030c4b4849d05464122592cb25002e2caa806c6830d2226cc059891b0d0219fc17b82e913822a542e885a1048e0d940688a4696df02ec2d786810d062a74059891b04c611440aa88950cfe2a7c44b80cf015603e4005869f00821a1c4b480c7093a0a8c203904895631a048064a478d021a0c54e850309ea2cd421e8a46952b1a0433f83fb0b4a1742527c2df01f61b7c350c71b0d411a4634c8683112a225c348800a948725a424e8fe312a203e2513c6df05bd1a6617e86988d2313d417e82e92081037e0aa8a42816b1a8438d8696816700bc05980df019e1a0c44a867f153e225c3408a9d0cea141c27e82fd001600ac05a902f12d226cc0a9849d05463f8c35686b10d121a34379872d01c21a44513865106ca02ec29b80e706ea2a2c183840708920fc453f40e18cfe1a0c54f8681153a16c42d98a7f018228e206fc6830d022a7406e80b101c2037c4d9896915160d942fc85e1021a2dba35ac1cf17751a4633f8683153e0a8c24e81530cea13f427a82bd021a047c35486b10d221a3435a872d0272193425d862909062a52367c7330d9d289e34182fd205e26cc0868b6a81670bec17b82f105d202cc7f240b58cfe1a0c54f8681149e2a72059c02f0d06225444b8a2700160bf433f8683153e1a0454e867509fa13d417480ad016a02cc058814914fe28e42ec8969136612542d8829d15623f8c5b586b1021e1a3454a872d090218a43264a2785fa19fc3418a9f0d022a7427a82e9005605344d98a2712d2293e05f8a4f008200fc53f86cd0abe281c2d88c118a7e3042513c151005e19fc3418a9f0d022a7433a849d05463f8c35586870dba289c5038027138a09840f682b705bd289e33f8683153e12740a8802f1fc61aac34386950056006c17d82f105d200ec02188e30d9a0edc04c81e9144e077c81e81b4a007054c08784bb2006047a824c6750a0e13f435587251fc61944017853706f540fe38286a49ff707ac2c94f839f062ed27f5c5310ae93f8e15181209f4702b41f04f9f8b66414a609c68d02aa1a9407e4c038d061a0433f85d10a1a15625f2c50709fa0dda5f1c6a10e361bfa34cc02b205d1a2e34586988df31a3c37c4bdd8e122f5e39986b4978b140c27a80ad015610ea5dfc0ab018d2e862988576965f06cc2ac430f86020c3a52dc67f18221a045508a810b6a292e50b8a3a947f03f44a88120817702ec33f868116c61a0c2e8850d0aae2ab4341867f01761a042e8850d0aae296c36640bb8d9a1a0c33f850309ea0f9c1ff80bb0606143c44b889f0aae14e45f68bfb12b210e460984131105256634085a10be6102c1e945c78d02298a239cb2f179e0bdc1748247182608dc1b240bb88e60ffc5b18a3f0d9a1a0c33f84fd05fa0bc45c283650176143428a85a10b8e155c3788a3312b203fc0558ffb0189256628184f5087a292c51e40bb88e62e141b283ff0d9a1a0c33f85070a0613d45df8ba1087a28f452586f112b2155c81e88d701763e341d39032977f1a042fa4ba188e62e145b18a3f01fe02ac07686cd0d0619fc17e8ba10aae235c7c6902e9743296c3784b858d020bdc1748243048a1684531c4370be511ce1ff8b630d9a1a0433f8a630b4217cc2fa85d3081608a410884730d8628cc5f144738d0619fc2ab853308e5298e5b18a3f07fe140c27a82f705d210e412283651736298c00b8b851f462dfa5cdc0ff015603c2525c6830d02292a531cbc514c62f92556caad17bd2d8e180885e96a72fb45fd84131825298e11b8b2a947f298c341868114da))) (q (q (ReplayFast.packedGroup 6 0x6c33f870f0e220fac48f80ff0d550fae351871d15562fac33f8681154219d428184f504c6114430780fb0bb6106c06783ea8753020c33f81f503ee271c01288e6871b19fc28384f50ac20e341d48a7683c3141c27a82fb05d20782374cb050cfe1b0c50681ab16251ac602c81d914591aae33f84f505d20bf40a689b716222cb40958b5e83c30ea40f0867f14ee020c51685670cfe29dc3418a2d0af6017458c468d8e261a26382869a88e707dc1dc809487d71104547411b8d0217ca061c5a10be502ee1308263138e009c48f40b397f22cb420a8a8e80872f4c344868d008602cc33f850309ea0bdc17480bb0b421ba421c8245123e29445cd89be81771a3428d867f113e02ec1f58be5005e227434084fd09ea11cc0618699007a25b423f89b711ce046c54c468d80860fac05985878a0e140c19f43eb8d12010c059867f01061a0433a850309fa13d41838a95080e2a0460185d10b46168419c848108722a6454783d116a62aa45fc858707d51a2602180b30cfe2834340850309fa13d44f98a95080e2a0460185d10b46168421c8a8f16a6120454c83d1148d010e02186ea88e7174c56485d0808719fc05d804b12da010c33f889d113e11cc005411b81060ee40fb81570cfe19d428384f50922043c08d86b10d561c1439387130d2a164404a85610716015c1d38a7688e719fc34082fd09fa13d417480ad015611fc0a48a99136e043c53f8a3316b510662838503068d02ce05d80b3005e106434c8041007a11cc34480bb0a0e13f4191837512a2263c48d46898cfe26dc4b68689021a2d7a344c67f0d022a8405d80830a0e13f417d82f70a3a271c0ce832506ea2364343c533123511ce2d780830d0219d417d82f708e625ac4a488b503e20a8429d81570772225c39286870d2a1c2c04c90570036146c28e819d127d11ce05d85af01061a0433a850709fa054c24e82a3024228e435685370a761a241ba8a0b0de60c1c2038fef13f5106620c83030b5e02cc017867f0cea13f427a82fd05d2002c51880ad015605245208473141a25241518153093a0484358868d0e5a1934314848111c511ce17484f505fa0524041867f08e614ec4b689b714fe16845214a7f8cfe1a04550850309ea0bdc174843d048e2a3c1b285e101ae2cd2521c67f05d213d417e8149010614ec4db86810be6102c5218a4783562e4a521ca4303562cf2521c10f07ad2906340867f18062364564850d0ba511ce340867f08e62fec519c5a1146528e624e8fe31406194220cc0830cfe144444e880d170a236429d84188bb31a0c33f85d90d9926fe33f8a41137e2a3a519c95907ce1742503c49d0546194408e8a038e5a279e38286b0938b168428c49bf81aa2cd2365c6cb12ce044c49d498f8cfe168c31c491b92360a2c1428bda92d3044c5bb49518cfe13f427a848308fe14cc7d2468f8d1e1afa48dcb77050e2d2a471c67f141a25ec5928a0291b31a0c33f855881c31a0c33f86cd0abe28cc07048978cfe25b433a84fd09ea1944325848f0c52120c4b346f19f8a164a365c111021a26b220ccab10de1038617d82f115de06e407088b5006e234a070c033006a2522059c50709fa0bec17880bb06f20ddc20381b31805020e34184fd05fa0bc40598083024e25a2041c0b30cfe1a0c54f8681153a141c17e82fb05ee0bc41748083019e03840548fe511c6246c20c86cd00662ae400f89c501762bcc2d98a391fce17662af8a3315dd10663408683153a141c059867f153e10642d8901b14fd106620c8507016613f41bc85370d021a0c54e82fb05d20bc417b8083019e03847f2891b04c6114417e80a911c619fc54f8675159a413c00f85d88833141c05984fd06ee0de429b86810d062a7417d82e905e20bdc04180cf01c23f9448d826308a20bf405488e30cfe2a7c151849d02a619d428184f50b5e2a5432887250d0e1bf438b860d0bb610f4545841708322bac562808d09d9038633f8683153e0a8c24e8681153a006c44b80e112361144365469186c22b6a12bc1530d21038644b867f0d062a7c151849d02a602cc33a850709fa0bec17880e1023a1ac4346872d0ca214dc0de8256912f020c067868309ea0bf41748149021a26ca1f6c68907d91b7622686cb82a6098c348c0fd12a204721f6c6f307d90226151849d0c9a413430640838cfe1a0c54f849d01061a1c33a8681153a1c9404485371f3e28e415186510b5e285a044c0830d0e1aac04486910d0602cc17882fb037a06bc50346918d0602cc17882fb037a4114503425786f228cc36640898d0619fc54f808785461274042c1530241020e34181530d022a7434f80831236114413180f881071a0c0418a390e2e1a0454e867f05ee0ba404280e101822ccc53f844d010e095c1b282470b421742043c2f701c22ccc17486810d062a7433a860d0bb6091c1b28bd3148d021605986830a0e0bf417d808511c603fc05440858d021a0c54e86911516112437e86b70cfe2a7c24e8153016619d404382cd04ae0d9407180ff13661304276813d0112021455c40878e2e1a0c3408a9d0d222a2c22480870dba19fc54f82a302a619d416f80e10c1a17841b280e3056e26ca043c68305b207cc4e286810d062a7433a80e101fe021c30846918d06020c51c87170dba19fc54f82a302a602cc3408a9d0cea141c17e82fb01ca) (ReplayFast.packedGroup 6 0x381a52fc6db05bd29162058413063a3a7200cc019148a297611a86ee94b70b7c37386e494ab08d47d04a45850a384200cc2350dde291400c8a51850a383200cc2350032067c0b84a4b8056026c0284019850a08d43778e13034206fc00c8a4788ce1bb629a863b0c82150c2bf85768d0b382c18ec303063900660e483d706a20d4c2088413075e0d841ad83910dda1ccc342816f0306006218ec39d0639291611a86ef050a383a377c16f02ca083a1d5c35107ae0d4c1d583af0822104c1c88fbf0ddd0eae1a883d707aa0d7c1ad840d07e10e960e58d7883c70eac27983a483bb077417281e2948713f4283837516262c2c1ad87188d8b1c2439986c49483102c1eb4a3d82f62e8a51dc0830d0619fc3168a728ccb2fc45fa8beb17ee285c33280829467086c0b34a2d845205c250cc41b0631285e5f8858117d928362ff85e8937b1a0c34089bd143a147450d49c3810629d428e89c2939b273460d49e997ee27a46124a0b87160e1c5f849f38d0619fc50d853b143d1ad60e486b493d3104c60049cd97e2104c5fe49cb91ce19fc1b2862d1489271e341867f010618b4549491f91ce247a4dfc47506a5247e33f891e933b2eec5e882331661263e53a8a1d0aca29c24bec37d037e15ea4b5c96b164e28f411b8ba692db102c18c496b947a08d411d8b2892d319fc5108a1f127f18ac1a9491f950618b4542490f846a05c2473c6310c5e010a471ca5f152d236e7ea85588e3f27342b189ca85fb0bec02b82e903be13f427a848305fa015c817867f112e073c1c5871f1442287c50c862d12d123665788361181d235e57b8361182d227e2b485670105225e5b3828b183d1c9601b88b28e3f1a0c4ce89990aca25f238eca6114ba14ec4f547198d9a1a0c33f8a530ac627a429d8a548d331a64341867f14362664539805911b600f401d8a530a7e27d2387c3710aad170e2e18518868b080c0524343868614041a2470b8786128428545918cfa164237cc3cb01491bae33f82710b96188a374c2a30c9d1afe27784f306f11ac622a84cf077a142a34dc5310af91766089862f041a38fa271c153052a044408e4419827211dc37c86be8753112c06980f88243055c019849b024103860a9829f0062048205dc679092a16dc32840b384c611442768be301f1010e0598043005619fc44e889f05fa13f427a82e9001602ac0568149136e246c53f85a708fe18e2059c4fd0a0e02cc1bb867f05fa13f417d82f114de235c0dc8a0d0bb200dc093896c816719fc27e804301760bc417e802b024e25b428382fb0d021a0c05983390152239c041815300ae19d428d80e10a6e415c38987050d3611cc0188a0d006629bc00083230a0614bc80e8fe70195038628384fd05f60bc40dc837901c1046e0e38fc6817719fc44e889f001602cc191867f05fa13d417480ab015a2f140a489b714fe046c2d3891a8167010c02b867f0d022a8404185070a0602ec2718a81089a02cc28e89c7068e0094013801b0752239c48f81570772243c04b40b3883202ec33f889d113e2fac059800a89c702ec27186b1083219fc44e889f00151ac65f5867f016702ac0568bc50165138e05d804300ae19fc3408aa10106141c281851d138e0d1c186802500360ea40138a6f11ce247c1da838d82ae0e3220cc0bb0086015c33f86811542020c17e85070a0613f4178802b024e25b40a984190a3a271c1a3802500360ea401388e7123e0ee41c6c26308a21c7c04b40bb864a19fc3408aa101060bec17b819d138e147420c40438cfe1a04550808305f60bdc05d84e300860c8c588851d138e0c940ce404389c602ec021867f0d022a8417e850705f60e340f083eb0d62239c19780a68d63138c55280830cea146c35886e9005e14dc239868d20ad0e362718b0b00862c6c33f850309fa0e3458746b189c62b4c33f82fd0a0e13f4178812712da00cc1bb8a6e8d4b06cc1bb855e89c70bf427a82e9029602ec271832f05fa19fc28382fb014e239c17486b1136d138e33f86811542020c20c851d1f02271a20cc043180e2e6433f82f705e2089c5e6821b14750fae58d8b110bfe2c721c6c40907d22a020f0c5a91f3102ee17d80bb08321a0c34082f7032614ba05dc67f0d022a84041801b017614744e383a9004e009448f88e704c611441dc80df005e020c33f8681154202ec28e89c7004a239c01385070a06146c19f804303c2285c82180cc83c300bc33f82fb05e20c3453780350366283205dc67f0d022a8405d838d0cfe0fac47381570036078438286a50d022a8427189c7004e1c6448f44e382e63e6a0f0c67f07d6239c27183a9010619d438985910ac207821f5c38d0672006c021867f0d022a8417e850705f602940128023005e271c48f826108a21bac1f58a810e162834022896d0d560a6c525470b8cfe29bc02180830d06068c29e855f14b50fae33f86eb14de1a045508451005e010c44e889f0a0613f420480ad001600e401d896d141a126c1f546eb8cfe1a045508451005e010c44e889f0a0613f401e8049008e002c506896d053e1aac54080ad08111aae24b8a3e89c7006c33f86811542020c17e850705f6138c26f83b9076a239c53780a5004a008c0248047005e271c48f8a0d12da09841f5c29f147d0e361d480830cfe19d428384f516222fac1c683eb0b220ec41d18a7687d7)) (q (ReplayFast.packedGroup 6 0x2e647cfd0331f330df41ce8c0f1ac52e0e18c83ab06fa15f40df8171046a08e41178b8314df2e045374ef797962fd41918ef716260eac18b8e0a8daf018c0b88353057a08d411d846b051a04e435e86d69f0307240b84ef78646104c5898535067231e40e3c41317162e3c208840d08161a140d381ad177a06061af83591bd205c40b781c703021b926f4c239045e1b92342cb8b171e15840d08a4503920d7c1ac8d650dc63efc1c8835308e21a12643c1bf0af930460078c3c948f0df4523835297eb30445fa8c869af3303c18c8ee6993b0d2c1eb4c878756321a644c00f1911321e18b8e1e98232fac5e54c0f86b60d3a603c46707ad300e1978bfb802231ca5facbcb08262fac562cac51dad2fae197832317cb2f8c63980111d152f8e00b800f190d2f4610d820e9797158429b8bcb04592f360c1816c9797158429b83cf179318a400c4bc7860614625e2ceab06b62ef61a884711c152ece1ad8e088db706bc1b086db174f119c1a84b998392068236dc6db0a8d2e4e2388b8586a20f545b7c35507ce0c3a5b5cfc909c52d7e1aa8b3d967a0c3a2dec5ff0b792d2e1c3834e967b0f9c1e94b358a6a18fa599c46501911c5e38b904b0c990dbe1b7830e9653100c1874b259d7e104c5924b2788e2384a592c3ab1c252c4e0d585218a420682588c3ab14c30d4c2058a60948b06841a78545037e2912585c5a30caa18f2369c1bf0da52b4e180901e959b0fa41e94ac5850a387a55cc0ff018d29fe381873a94ef147c2bf857494c30df481945b98bfe16e429c851e845b08b4702847107560d4c205841306fa40cc746485fa0661b261be834e845b08b442f840b08263bdc819837d0d920d4a290c1bf14ed08b60d5822d034206fc53083ab0a42389a53bc5350dda15f42338fb494c3104c76b8017001e3b541928c84875711c41eb422d845a0eaa42fc3d70d9311c471245e5870e0c621d5c2851c4908c601180a6845b06ac0d083ab045a08c411b81ab037e3f0c106827902ce079c00b800f10be29841eb846708d629dc2f28fb70d920c0c1808ee694ef3f0c31486710dda1cf45dc8a5a8d933f0c28e85ff0c0a1b242a24a618452102c209840d0822178453f8a6119122e6c6eb4a61860629841be8a76875706ac1d581a095630afc7fc441982a21062555c15320612aa60a99000811319e404440b382aa02ca51cc1531471281e24890028e67099c8134727860a403a355c44f0d551b7624b86dc8e37054c503471182a63f2a1d4c15507511ba633c86e88e0f19f47fd47058d0240d2380c26704851b9e3408fe88c2319ec308460f8cf6183a08fc153023d04760a9811c8233054c08c466f8cee19ba338c6770ce119ae33b866a8cdb19dc336409182ae0242049c1570125183633d860c8c9719e4325409982ae026204ac1570129163633e858c8b1719f42c545938cfa164a07ec15501f903e60aa80f881ef055407b40fb82aa03ea326c6790c99194633c86508c9319e4324464f8cf2193a2c7c67d0b1d1ace37386b28d7b1c1435e46c78e221b1a37ac71b0de91bce38d86f28da31c6c36846d58e4e1b5237bc7330ded13b638384ec8dff1c0427646fd8dfe13b237dc6fd09d91b8e37d84ec85bf1b8c16f46e18dc20b7a552c3011f1504e60a881388277054409d409782ae025a09ec15102792a863408ff0868b057c1a246f982be1be205dc29d017511ce0ab847289c712442714a9f8cfa415a54ec3051f452a661809016952f116c80e4a8f82b640da545c3c320352a161368fdc9507227c7dd40a982be02a2053c15f014d02960af80a4824f056c093414d82b205320a4c15902911676341859c8b371a0c2cd43e1860a0f821efc30507bd0f7618283dc87c70c141f143e5860a0f92331c67f0cc5189e34086268c4b1a0431246238d02188a310c6810c41052e0ac814a8cc319fc330465f8cfe197a32ec67f0cb92a061558ffe94ff37745cd8c8e94c314d45304a7786a60d3c1e885bd0d9129862bc857f0a3d217e5d88bb30dbf063416f86df0d831c6c36046db8c8218f2364c35f10bd0eae0df81ab04f209fc142820f0426086c24985210db6102c2088413081a2ecc77a86c9060635e41d59033038611a41be885f069d124e1428e2687570f541a883ab0926070c42f46db837e06ac29a8a470db529162bf837d0af1217e1aa835906b6217c372c2df09da4024372485f9752217c5de46db837e0d4c1be81650a461b4e2bf85788d930c7470f4521948e0f5a00cc0190a423cec7518f3102f605bc114823b1bd6003c64e8b9b08160f5c2388e368a4314847978bc717923a7c0bd81ab03423e840b381bf039208a411d8013001e08446c28de71a1e1b2464c45218a421b4c36cc1ab03411b4e5c08b830342069c0d68171047208bc16f86db0dca1ccc37386d30e0e0a3423883d707aa0d44208840d09260d642764521837e071c0e48a4503562984114822f047605a40b38013001e08442908bcb179a361c6f48d1119361b2605580ff0056026c5cd80c500f6048c3584521852229dc1eb846b08e20a3436c86d30dce1ccc39e86c9044217fc29085e50cfa19c253bc5e10a4929c6238835294c307240df8fa102de361c0bc8a61193529be16f828d1f9e1b6a530c01700263c5c688802b013601ec192837d062a3c92522c1c91d4a358452283d708e2) (ReplayFast.packedGroup 6 0x14d436d8a0f060614dc1918521069e0d441be846720720c945238b7d14ee0c3428c800707c52df66668c2904762dee0c1816e94ef2ef431d45218a6a0c8c1aa8a47064a2dec53b85ff0a4214f42918183171232025bdc53506fa0c6c1a98b2788ce2c9a523ca0f172e18ea1c0c17d07023ab228fc09d02fa3a3c74985ab0a3e3a2c1ad835108ce286618583e717551bb605683f907c5147e0be8e8f16fe2dec2d5853506463a4436d8ce70a42147c1a7837d20660c8418f84270a160fdc1b7451f86aa14f428f85ff17123a5231dc5ab015a0ff454e83e3083e0c7c5e5409d802e0272302c235189d071e2338fc0813b05f45be809d0c7606ac52381a1037e072400986050dda071c6928d971e9a3e541be831906a6286420584671be602bc56946ed8356068400981c9037e003c376846706a60df46808c8a8c0b06ac7c483550c092e3e5e58bc8948f05f45be809d0c76291c6084b4b86723222523c5ab035606840df8a47171d18ee0d581a1037e18ec5c58f4b001e329c0098d1f1f2a2c4e1be83148c7718ec007833914ba326231dc339170d02765be809d0b562c4c0078c55169618ec23c847b141e0ff454e840b08aa0c5c5f78cb30666142a31dc1ab1f120d5431d854698ab06ac0d081c9037e16ac29a86db18aa31dc233835306fa3274680cd011f2a336c6bcc2851a1534066a98ca9850a360264ec00f191731841428c94971f14d45c7863698ef06ac0d086ed837e1bb262ac535141e06fc29b8c5508ce0d4c1be85790b56167c1e482f917960fcc22a8a9c98ab14d45e44b139626304671382851dbd2f2e23c847b0a152f262d5863e977b0be4177815b02be06d402a4a47837e291a593c5ab060a2b4c0038518813b2df40be8b270a6e18a400c809d1de52e3e320857b0afe150a04ec1ab034214d429b8a4506c234040df831506fa0e1c2bc8d770b3e02747cb4b7d96fa05f45c78b13177a10b41918eef1be608ec3778f1a977b0c8c7a94bab815a0f8a5d4cfd71c392e3e5be8b13164e10b45a58b8f064a003c62a8cb9172b08ec7d04b8f801e0c946474b87801e322a5bec1ab02fa40cc1de8b7d06462e3a5bed03306fa0d4c2338b7d02fa14dc3148b86971f0cac19781c7034214d41cc839d171616ac5c78bab175a142c23c83dd095218f25c7c1c918212e2e77481c91b252e261fd830e970f00645c1ce21050a3b625bec5ab015a0f925afc5ab0a312d2e78d8eef14aa3d5a593c17d0a6e18a400c8efe95a716ac1f24a6f8a6a407a36bc01118e91b161c2834e8b070efc2cd441184020142117c53515a507362c08522838f003c65441ad8c4614ba0d3c23717a1060623883d482fb05f40c081cd0b0618a40e386c5039610441d58351069e068423381a7035a2c9433e85630bd608d411c822f14dd1046205885f16f905f60e681c70302160c36286d706b62e1c5c481cb082610342088eab0cd23abc197817d18ed1b16759835b164e0d42303c23b01b5160e0d585830c0b0d445a585468b0706ac0e681a1039607240df800f0302071c1b0835b1a4a365c654802b013601ec1be835308e239220e6c181039a3a2c1ad86c4839b06040e381ab039a06845e2835b0b063b9c1c284131af1160e0d5835b1f86160c1d58e1c8b070d6c5d48b5f081a19a4775832f17c9073600b8eee8303071c0e686070c0a160c0c086d716fb0d3c1c28bbc8303160c2098181177915062c083510a822d2e233863a8303104c5c78b8b082210340e586691d760ce463c817d82da05f40d081ad0301160e2c183ab0dae0d442338b250b020c8c7074b258a8218ee32086398c76143431c46d78396068429e8c9d0ad9160e0e581a1034e06b41918411081a2c9433e85810b0614f45ca86d706a12c962b585e302e1181630386051649181e1e781ab0342072c5a5800f1706181c18b8b7c970706ac0078b4b0342072c1e784130c0e2df619c8cb296970f3c1918607835606840e58537179118161e783818a6e18a41918018845b073c0d041cd838e08b40e68e8d08260eac70241cd838e08b40e683231d2107360e38e9316be2df45bc8581039a18145a58669034e06b41a78351070211a43034b5f88d60e241a946058c0a147a334c581169607340d381ad0cd11b161a884711c0919a61af86c4839b0734334856a969716040d085430a8a0ad40e28499052e1b161ac86078dca181c28f422d970606ac5e581a1056a08b428d8b5f1df20f5c6f4834f0a8a2d2c1bf81eb0b221b140e94de986960c4a116c537045a0eac70f8bf5870a0c4a5e5cb83064606ac0d08537045a2d7e5af8bc5869e159c2a24b8388262b14205903306fa0c941a98471001e317236bc4691bd205c20e3cbcb17ea3bdc0e34685847605c20e3c6d7038e1a140d681a7162614d431483ab178a2e0c7054bc587560cbc0b88235047208bc1468fcf178a3e4e0088c5a978b2e245c38a5e8daf071c34281ad1626104c20586d71f3e2f1236bc413081618a40b882350dae0df48198e9c8daf0d4c23886d697671af416f41c78a6a2c4c34281af038e0c5c29a8b130d0a06bc0e381c9037e0eac70585351f3215f20e3c1c9037e102c2098f9f19da3aac6b2802b181e071c1be8f9318f11a165898bb30d093e8e23383529767104c5d94685962614d43428bb38a6a0eac5d98a448d0b102c20684110d0a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a047c8899d086e17e20cdc2f705d2091a040c70f17422c6433f86830a1a155c2ac8fb90a0e071427e82fb05ee1a9446a8af106ee0c94565819b180a1ad404088c891ab1a0c33f850d0aae2e84283850306e20d2446a8b9e8e1f19fc341850d0aae0d54364870e91ab07145d0832513a11c3e0e290330cfe1a0c28685571742141c27a82fb05d22eec352870f06e20c94054807d141e05244a88c1f01d6272a387c5070a0613f41a48f9506ed1a9617d82f71f360cbc0c941c5838a235435283390e1e2e84578800d159523563878ba1038a2fc446a8b190d021a0c297850709ea0e847ca8a6c91ab282c18a471f86aa0d3a387c6830a0e2e8427a83a10cfe0bec178870f0366157c2c383550d8a2e440d48ae68e1f1a0434181c50a5e05cc60881c50d061a042978a6d0a0e2e8427a83a11f2a2ebc1c28b09039e25a45158bc085fb0bf458f45878d061c7a0e2c587038a1616341867f0a221c3c2c2489786aa157a1c6c84f0e7107160e285871742225c180867f0a6614642d585a717fa27341f983d6838b071444f838507191616341867f05f60bc42888b2e871b2e845ab8a2b05162a420e2c5870d0619fc17d82f1038a14cc2ab855906e206ca0e2c5850396141c5d084f507422a0c28183470d0207147c18bc1127e270a0e2c1cf038a141c5d084f507422a0c00d8025004e235449f8681010629d446e891307720e3246ac1cf00360bec17889f5163e15947ca8af703662e940d489f68b0b141c2818ba109ea0e841a3801b0d061a0433f86751442286c50f8a1d194e26f42c28025004e2354484815704c6114414b82b91827304c16f4ca78a0e2e8427a83a112d228ac60649f58d060bec1788ad1039e2c7c7ca8af703662e940d489f494571a0c33f853311b5288e44f86830d02288c2b18a2a942b158c50a49d1802e2f82352c6830cfe141c27e82fb05e21a9238fcc9d0e3e274264ec89f0d0627d42b289f6980b2b2c602818317752e863418ba0991702c40054c8984d61892643c127054e032263dc49f0905255e4ca810d12ad31e6165814a8a8b16042a24c77858e315613482449853072c4874c11839605b2601c64d17f7412c80a4bef882e0f4a5e2c38b039e05f60be81a0977b004464f4b8f9f120d545c74ba9846a05ba5c7c35108ce02b42d58fc0970f08ec0b74b5b861e0f9c2df4b598476352a5a5c305164f14d45af4aeb870e303a574caeb15d20bfa592cb5b16b20bfa588c5ff0a492b4e2e7863c94ef08d4107416b846a05aa1e2c3c5203119a60d781a08c0f0d841ad8d0a8ad70df47ca447b8252036a1fbc4170c0d0e96209831687133fdc338423988e22c420e3c01118f105f61a7853d0ad9006600c81c702fa08e40d08389069e0e145ce43898a7a15b41c28b8f1d19071e0e3817d00320e241d2834f06a2119c1fb8541164a158c2b5847b15a6102c21685eb047608d46e3456b9d16300c74843f7869e0e2c1be81bf03962f146af8e8b035e339c7ca8bfa874b0e240be835b0b710e2600c817d04720e242a083231d2205c411a8ea08713006411c81a1035e071c0be853d0ada15ac1c48677074a0fdc23dc0af0d0a11ea1fbc32306aa071c0be853714ee33c40be8537038e0d5453b8ae115ba2b7c00c8669088a0c7c1fb4a77977a0c8418f8a0f07ef2df41fb8b26874b05f428f4239803205f40e5851e838f29dc0bec01902fa06ac0d08bc506b6072c5d4417d82fa00645c380ad035606840e581c716960e141a9846715a6102c5fa41c78b5606ac5e28361039e072c0df81c7047216042a18641074a0e145e4c3f306a50e966ba8cff1f2a3e341be8fa30c7908e677a8d03074a0e147c68238838f16ac6448385038e0d4a5c3c019035606840e58325001e31741428c8482fb00640d581a1178a0d6c0be8bc9003205f45c38bab1ca20a147914bc99e2a0a147214bab870a0c525c3c019035606840e5817d064a2e1a5c6c42d20720ef45c64b9d9c160a1474e4b8d95a60cac5e54b7d8b560f8c1f0841f17952c9e5e5850b084e2b4a50cc26b0c451b6e5be804e849b0e1c18a42499082027612682e30491006600c835b06a2119c59385ab1431006604e8b27003216e670482851d35006604e80191c260a1475243f388ce18e200cc6db013a0fcc00c447b9b5a0a146e343f3815a283c522847b15be16ac18b840b07c22b4c1f383f307f6119c5e58cf706a20cc42dc8cf088f714dc29a8a0f0b560c1411c831706fa102c1f08ad307ee0fcc186847b177a1464285800307920f2c2bc8051009e07e45bec2ab0369006636d8019013a02b45228ced0a6a2df475d8b8d141e176c5ce8dcb047605bc0b88183037e072463c8d65066e0ccc7ca8bcb073e11045694b9d971a2e5c6b2802b1d3a08d40b7817102e6060c0df8c79066e0ccc04d8bcb00ee00a40728ad2972f07245c7c171046a3a725becb8d141e0cd41988b8e948b14d40d7836114892c9e04e8a7782fa291e5288e9e8db7027428f452188160c5a28fce05050a3a2211cc31306a6102c5934019813a147c11c835b06a2119c0be8537061600441f38019070316ac5d540198c5231ec19780188473147c04e838104723acc5cf8b9d0c7508e60be86290a6a148411c90391b92106611d8c8702e108e61be8f99069e0d4c0e4835f02e2018c11c823b022612ec20c45218b56) (ReplayFast.packedGroup 6 0x14ec06183030cea02240208a81008e20344bd890711a6002c0a8812b025a098c0fb8473016e1a244f1829d05bd022628384fd01022704366837501061a1c0618089152a217c48b85ff0b02308450e8c18922f217c061850709fa02044e086cd06ea0c8c34380191819217e06181e1079e141c27e808113821b341ba832301061a1c6128c090b0228741894089808613f427a847f10be02242d889c30a0e13f404089c10d9a0dd4238830d14f9217e4e08585019e030c28184f50bb610f442f408989fa13d423f80430d0e022423889c28113259c48b826308a202224e1c0c30a0e13f404089c10d9a0dd419180830d0e30045fc8a1d0b022ff24e0c0810d0e288c60b46cd8b0a1b3238ec6830cfe1c744f58a010a7227fa38ec1a30d0619fc7c2871c869b0d341be8a412065030e061891a937b164434680968187283c061499d95a2003c5d240c381862ed434186810a5e0bec17b8b7f03260ce400b8bac931f08cc10745f98d020bdc17482430bf125f6086896492d310b41f249598102270460b47198e32299248fc47506a11c76341867f0e39239e17d82f705e20ba4473836115c60d6c473c08117be0d7457748d98812032246bc563069d1c66340867f14d614ec4f7466984c21842332c539069d182634186810cfe0bec1788a6b14ca14ec0da89ee8b0b020c29c80428abf13d4174814887e70ffc1f04313983607845fe40c38a361a0c18980c307e6157c30485750a6a19941aa85850cd2093458f4669849a263c0d58b048ccb1a0c2ba85350af606fc4ce8bc105f60bdc17882e9147a05b2304cb130abd161601580810a0e140c17d82f111ce0d1a2afc3f301860c4c28d85070a0613d42c28355068e157c1be83a3005629b404d8bf700a2068c4c7455f8d0615d429a8bf70abe263a2c2c0c30d061b242ba8535133a2fda1f9c0c306260fcc1be834f06c216145368af68b0b02042c243f381021a0c2bd8575037e14d41f988d70b0b27444c743f38cd2267457b40c381860c4c040850709fa13d41d083f306f21614332836115cd161617d82f1010206e430483850b0a1c62304c2fb05e202040dc86810cfe19d457888d9155e0d3c0d786cd06fe0e0c4f8860913dd0fce28384f507420c4c28d850307e60d1a304c6430c8a17fc3048a7f0cd50fce040868305f60ba41f9835512b2285c5f8891f161a077c1c589c2923f020417d82f1123d25661aa808105f60bc42c28315070e2c6448fc02b11cf026c0da80508b0b1a0c33f85848ccb0204341867f142e2fc45338a530c86150454843f387e62fc4597855f83562e421f9c6c5069e0e1c58c8f95037e06840d58b9e8187030c2af851b0a0e140c1a380c317e60c4c341867f09ea0d541b08af307e60e8460c85858b020e14539853f161240421f9cbf30cfe15841268b1b0056026c02881a3137a25f41f98c208abf2fcc341834f06fa0e1460c899d0aea14d4610447d81563e2a189c5030a0e146c19f80810d022f3c189840b08fa2d4c2f985a7050e305a23ec4fd09ea0ff405687268627020418b8bec818702041898bed08fa2a5418b80810d02102c0618b5288fb0c4c0408aac8627146c283850306262a5419f43138d0219fc189855f0ba20f9c23e85f30816256418b8be888fb0c4c2af86810cfe17442af83e70a361a0c33f85070a0613d423e83a10cca16042c28a730a7e0cfc1868a528ccb2ff44e683d28b0b06ac1c28b9088fb13f427a858506fa3e9c29a847d0cca239c4ce853d138d199660089e907a516162c2853512d1161627a850308721a0c33f85848abf1a0c33f850309ea14342d085a30b4a10e42af857506fa16161a783530a7a14fc47389e91511157e27e84f508fa146c0408507074219942af8581070a2fd451d89e88abf13d428184390abd0c4e34185070a0613f427a83130a1a16842d185a5087211f40d081bf0aee0e84597855f939a247c60f431397a61a0433f85d107ce1a0c2c2898f034225f40df84670af618e41be8bf7069e0c4c4e0855f13d11616340867f0ba20f9c28384f507422cbc2c28be106b60c2a597c1a11613020417d82f1036a3272570c019183529d629a8fa706fa29b633f8bc8945708dc2f44a238102288a50ec6830a6a28742ba4a23941e2eda510c67f0c71287e19289c0943b1a0c17d82e9073a14d40ec85769437020417d82f705e20ba460b81ab1745282e2ed866e93eb169c21e49d1a08a06ac0d78ae0939713f4178802b024d15ce28384f50ae601cc1d349c3839e286a2afca950abd27061ad8be6937b263c60c499d91ce0d424c7c8e712fb1a0c0d0897d06a525a633f8636927f05ec0b6455f92b23002040c081037e1a0c33f81a10346157c1aa834f06fa24fc3418fea92a314c428c493f85f60ba40ed4913871a163a44bc1d102d9071641185631039020633f81c50a66020431a8467112e244a0e2c1c50d0e2f9c00b8ba4912f1a0c33f835306a2227c44b49138d0e02045d0867f183e24262998636912f06840d1889691bb2a7c346847291b7120c1f246878c52246a2c2c6810cfe17444e085d2838b071418180810b0a1a1c28c48d59802102c1d58b769193288c3418681131d1c3e0e581708d4b0c3406445f18be2066a040c67f0d0614342ab80810d4a227c38f46b59fa20322352c67f0d06143446d4081974207140408bbb0452)) (q (ReplayFast.packedGroup 6 0x19d407a8133135e03443328a490bb6066a332c4c7058a40aa323c08306aa010c4e086870d0219fc27e84f512b20c3c1fe8b770906300423888e2881f1a0c340867f123214e448e42cf858a19c20f0c9c1010616140f085e30bb6010c06786810cfe0bdc17482cf0a72091c52642cf9382020c2c281e10bc6176c02180cf0d061a0417b82e9048e29220f0c40b0106010c06789c10d0e030c34186810a060bdc167844b081e19940f08a57184a0c8c192864718123f442c089188ccb30043328bfe859f1a1c2058697018640cc4e080830b0a12fc1af836106b2010c340867f0cea141c27a87030dfe1cec345866b0cde158416782c505860e9c02b80950d8614e4514806d11c91b0e3418681135e01ac4704697956a2acc332c6812015191e06183cf143a191a1edc67f09fa13d405b83db1441182e28184f50b5627d2304c5610086141c27a82fb05d20e9c0ef88c8837b0e2c38f408380861a1c06180810d02141c27e82fb05ee0bc43048375064606d40418a1b064a06740de89ba8107033c12580828bf3141c27a85f88497000c003812c8107030c28384fd010218241ba82fb05e2010c04181b504960c6c1898fb105f60ba455281df141e23245dd45f9954a29d41d3424b8086033c4e082f705d217e4125896b0d061a0433f8a49149a14ec4f24609808627040408608837b303456881891749020e4e080810d061a0428384fd05f60bc41bc81bd0e31010e0678043025a02b4041412d81860c0c340867f05ee0ba4096800b0a2a090c42585f512d5020e041891a8bd71cc4338458792a604344c84313815a020e27e867f09ea02da021c0830266010c189857385f60bc404081b90a0e13f41bc89c10cfe13d431c846708fe161c2d988e70ae60c3a2d9c5b30d0619fc4ab853b132604344aa45b3928604344b9458793821a441a8457387fa239a189c68715ee020427e84f509062ddc283837913820bec17881b90e3a06bc08983ea8087020c09986870d0613f427a802b008629d45bb8483163e04ac18985730af606fc7ea8a1b07d515ce3438a7513821a0c33f837d0ae62f040e489810cca25fa1f5c923022225d2189c6830aee3e9c0df837d00c50bf62d580b6808700ac4e080c305fa0fac021831287d70bf427a867f09fa0f3c05b42fd8a0e13d41d3868705f9010e0618507005613d41d390330d0219fc02185a30ba218e427e84f5026f0f6423f40438056010c04086c305f60ba40ef850709ea0e9c4e080c3010213f42c381370c160e2c1ba8b0f064607841f5413785f60ba40ef850709ea0e9c4e089f3150614fc1a740838266010c4e080c30102141c27e84f505f60bc41748083026e272c5108a8f008200fc23f83cf143a0e9c0ef85b320660f6418786470b0e182c2f58a428c17227c4e7860a8c8f2704061831380320c4a305c683113e28522f5c67f02561a6429d899a8b670bec17481df0a0e13d41d389c115fe2d9c1c581cf13e6161a09bc1370105162633f855f8a22145431b413781860c0c33f84fd09ea18e423f80ad0b56002c2888636816f11fc31c4083810613f427a848305e2049c3438b770266270433f855f0b1202dc09b802b00822c7c09589790a7a265205bc6870cfe02b405b8a3118022f6c6108471174a086c51b45898abe13f427a848305e2049c3438b770266033c4e085390a76162409680ad146202e46008c2108e216c44fc45898056010458f812b12e5157e27e84f509060bc4093868716ee04cc06789c10d0619fc2af802b00822c7c09589b1132614fc4bb455f8d0e1a0c33f855f152604dc23880ad1801157e3438683025a02b405b8a311802308423885b3146904de34380c3060619fc00580831436202a09ac0810a0e13f41bc8aa506e904ce067855e825b270406183030d061a0417b82e90016020c28a82430bea25ac3fc853b108d02264f3811c810702043614043819e13d417480830292010a041c50709fa02044e086cd06ea030c17d82f705e20ba41928fe48087020428384fd13821b341bc802f0106010c29d86870cea02240968137120623dc48381510546127408f80490d5e279c7e488a90d161cb40fb83b908e61934099813505be182c37d4137825a0224040850709fa27043668379005e0dd404180430a761a1c33a815504c6114409b85eb026604d432386970546127408f89e71f920b7c2c486fa8d2f252402488b48c8f27042c285f180b60d3a2f5c02f12760a8c24e811f13ce1cb4186864d0b62268a09bc12d0112020428384fd13821b341bc802f0106010c29d813712f624ec02482a3093a231c1b2c11f08e61a2c357413788a2098c0aa850709fa02044e086cd06f200bc0418043019e19d406880d306ca17c4024885f03ee0ee423986970d16401409b85eb0c1904de32386450dc204dc37f485f88a2098c28384fd010227043668379005e010c06188b50546127408f819b0d5a176c0f090050c1a270c2d883d28be3141c27e808113821b341bc802f0106010c29d868701860c0c40689490546127408f86af13ce1a2c39684730c9a234c2d885b3007a27ec56489e2825b141c27e808113821b341ba83790106010c29d80cf01861a0433f80410096011c4bd890711a60344069836513fa17c418d830d0ba227dc03c89fb00b616c458d40898a0e13f404089c10d9a0de401780830086) (ReplayFast.packedGroup 6 0x53c0ad82ef09fe19d44b182cd04aa098c12d898d1352262449189a707721b2c33385db0bde269425f866f0e761c0c4ab85cb0cc5199e0ac815b021a1b2c0af88c307720a5428282f5029e1bac3128a1912ae26ac31c851b0b5e308c326872b0e5a213c38186670885258e1408495021a057c0ac88c312c607dc4b3c949134d259632689aa92c7125408681591202057c461814f0cea0a5451386a1003a03f24a4c50905f2252233ac1590cfa19ec4d38923135119160ad815d0ce912560ad82ef09fe057424a89650cc61914390c5cb0b920332336c01f03e6304a322c15b02be22cc17c8509092a2594480896304c61144322901912c207dc33d815912660adc4aa814f0d96131c13d8a5b0e7a19c42b183528c8b056c4b1867b09fe0bbc33086630b5e056449982b702be22cc3d687ab029e142417c851b14de18442cd872112c207dc52d8293036a251224ac15902b624cc15b89010c820a5c24a896304c6114431c867902b6057c4598159126625540a7850905f2305436584c70c8a146c80c896103ee16041c4464582b2056c49984c70cf2057c459814f0cda25840fb83b914b61b9439086450c2119b60ac815b1266131c33c815f1166053c28482f90b36158433887370e761cf48028a5b0c2207a4322894b0e0615c41d9895a892b0a5c33c864102b2056c49982b702be22cc48089550a0a0bd40a7850905f218e43658c1512ce40643128627181625842ed85af0b0207dc33687350e7a412c52d864d04b612544a6896b8b9a257a4b3c95502b6057c4598967159e007c296893c92cf057c0ae852d005125664b1810d1351255e086849d135524060ac815b02ba240408688f292ab13fc17786290cc205640ad891b0d95252629590189247142417c8529203124760688255176604f248dc15902b618c4316807092332b641b08b60922f1284585490791c60d22481c15302ae054401188aa91cf132421d48e591ca2b1c0bd8ac091cb05e40c48bb091c70ef481940d982560362470c2ad11af07e40d948d58b4e14cc31f48d38a66168c329863c919312841bc48b5836e1fea454c3e90b79227e0af815b009d217e20a83d68e3b057c0ac80788a8f190c2a34719823a04e45eb86a88e1705640ae80ef16411bfe3508a268dcf131c162813a8d9b0a8c32646c3856a0b7a33ac3e7019906ee1e08674826f127c2648136836f06dc17681ba8d6300a422a83cb01851a66002820703f601ea221c1f70772164205ac26308a203ec05a8096887f110c278843e8d2f0c0418184f909f60cfa348c301060613cc278833e8d0f0c04256865306e91a0e24284830996109c8194681808a031233fc67f07160e1c794467f9b160e146c1467583fa01b405246658c7218fc2d186628c8f15d42be81ff2031171e26485c68c7711bc1ea460b87921672304c271019117e623783528bdb132c26783e48b8f115409945c587160d4a2d9cc890bda14622c4c4d30af9161620a83188ae712b432f450b89a2051a283c57500da15da281c4570c490f6622983d9087913f626e84e509ce18b415c8c02885f02bc21785a907c113d613a86e6881f0acc128901487b712748258fc90c9e0a2c08f435f841602a21acc45508c603c2189c6610a6a407c33142ff886e40ca17ec4650c4d0bee2e282a90a3214d433042f78b2a15d2178c5950af10ba625084a707c5092e27c812307f2032c063826f1fa107862ca855a8087010c31d41bd80862e320cdc04316f904d60218bca8267010c385412d80861ac207ac04315c9030e021850a816f010c17f4083835628ca040c12b046e262a038c97d1355010e06180710d0e010c4e08a1f1339010e021868700e22cdc061834f06fa40cc81c88d480e319fc2af80f5062627040618303010213f427a82fb05ee0bc4174800b016e00ac0dc807106c21a44473830f07fa11fc57484710e3901c606183030626002c05b8a7505f60bc4040802b0372272c4e080f50d9a020c341812d207201c42d98adb16ce06bc09a412d8106030c1898303001602dc09985c714ea0bec1788081005606e44e080f50d9a1a0c27e84f508fe1c747c38135035e04b209ac8d713d904ce33f84fd09ea0bf205bca75016d04b64e0801915e902de06180830a0e13d41d390390cfe13f405b40f581060c4c53a80f50b1204d207ac0c30a0e270427a83a701ea40cc21b8019163903d60618507138213d41d381bd206610dc57040838626010c125812d14ea2cc407a8083026a06f457c40f5808629d459889c101860bec174836106b62b54595802b064617e457c81df165a0e2c2c086988107010c189812d14ea2cc428384f505f60ba4041802b15f20e9c0ef838b039e284a041c4f505d2052427e82f1024e15ca021c6810cfe033c02181e10c8e03d4546808307b604b2041c04301ea1a0433f8133136a030c32382fb05e202044e080830d062a6c29e8a0903722874174802b007618240ef88e51632016451440f58c8e07844e0808306b6010c06780c306060204341868105f60bc429c853f11222a1c502860b0372287428c80f5064a2f8430483db1f1903d606180cf0c8e1a0402181e10d06020c4e08539150e0bec17880810a7e28140dc8a1d11220d6c28182f71fa2103c07a8ac3159618241ed8aa481eb0554067868100861a0c04189c10a720d7c1ac85850d0e))) (q (q (ReplayFast.packedGroup 6 0x6e615c866e811f04344a6406182b2056c4ac400180e606e429980010b4e18f432088d305de0bd45b48b3b168e089c10d86450b7d000604781b90b5601cc0ad806115b214cc31e800107c60f9c32088d316d2057406282110b7d00060af815b000201342aa804e811f0bd428280730372234c3118b6d05de0be41738b2506f20e045908417011e0d9459e8b4e86cb05640ad8073037201844698b69154e141427f815d060e0d942048a59122a29ec4cf8a7912ba0d5c2288295140d023e17382ef02b2056c17a82f9164a0de41c08b2116da105c28280730372234c311806115b22da4553815f09fe05741b883d7169e1024234846b06ca29ec46f899f12ba24543018601056e0a5412b8aab011e2aa21c0c15b00c22b64039815f019e0e0402783711676005c5a7438180021c2a1bcc50509ee10f428284f70872056c03981b911a62db45b484ff02ba0de42048bbe86f30c941918abd16ba2cec2ff81890a490d9617a82ef05f20b9c1f383e907022c92030c061069e2d0425d837d02be05645cc81a115f606fc03e4061968200bc17782f906ba2d3c03084bb06f20d2c0d98364897706a459d437986460de2030c15902be01840d18b9903422bec0df81cb00fa2d941be84ba80c3056c03981b906aa14cc0af850905f2156c2ce806106960d9401a872486cb057c0ad88cf00662512030c15902be018457d8365034206fc03e84bb873a0de618a8b5486cb057c0ad8035006e22c40cf8571115d01860e48061006a2e6217dc5310b2a15da0f4c1f70b1d06e60dc8b7280e707a45b084d905de0be40da807283730a1c5a34073837200bc1b281e902b601cc0af8055119e22b41aa82b70976170c2488295023e1aa45eb813b05f618445b241b986ca07a45b0815f05de142427f82f915b206e40d78379123223322e1c15f05de13fc3308b730c5e23421b2c1e900e60d941aa815f02b6246402a81a3009e00ac57d805903410d960ad81e916c201cc0af8365034606bc56c85c300990d960f480730a1213fc2e683790be20d9457d45cd83d2056c03982ef05f217340dc894313d6124425d82b7052a17c409d82cd859a1ada2e6c89f0b8700ac2f88afa89fb184c29744d983562cea1b2c02b0d921c7217dc38b069d09ee4f384e280e705640f4807309b21844177827b02be0be4173829509fa124417d88c70b86077c02b8365005e00c40dc897a8b87056417782f91306067c0da897a85f72d8417d8b6489fb2d845b2815905f626b226cc15903d22dcc236815903d22dcc27f82ef0cc213f2039c1e902b20bbc27f80730cc22dcc26c84fd935618c44db44d980e607a45b9815908db18bc31689ac8113022416f407388da07a40ac84f702be0bbc28482f90c22166c4cc83a700e625fc03b819f005606e44bb407382be056c039834f06aa013c48c446d83d2056428484ff05f20b9c1be86110b362d944d389b30ad225fc1a581df13260de4015871c86271bec166cfc9023909ee0f4815902b6142417c879512661e5c16689350b360c4c13d8938859b05640ad81e916c20b345b2893b05f715942b1817c859b056c0ac82cd127213fc17786610a6a198c0ad81590f2e05743ca82fb09b10b360ac815b126607a4320827b8c5e18e45b941e98a0a0bd40af8159029e056c17784ff02ba25541668113022223a445581e9126a19f40fb83b908da09ec2b086cb0c220ae4330867112721cd439c8731091e0a5c825884f0dc619342c884510b5e146c313893684f711b40ad82cd0226057c0ac8111115607a449a83b903ee19f40ae88e912aa0bbc28484ff04f6198c49c848f052e1b2c31c82b9182a14e449584fd089e3e3c49744fd82b205740ad88e90a0a053c37186e50e620954131866f125224dc2ed8a1884f711b40ad82cd0226057c0ac8111115607a449a83b903ee19f40ae88e912aa053c2d7827b1272123c14b864d0e5a1c0c2278451125e24dc2e689270d96096c27e427b88da056c166811302be056408888ab03d224d41dc81f70cfa0574474814f0b86172c2e78937125e098c228848b0e061b2c15c827b05bd170e27f82ef08da056c166811302be056408888ab03d224d40fb867d02ba23a44aa814f0a120be417389270522096c36582b905be296c344873d0ce2159449281df00ae11cc0178379037224ac01a83ea89b3170c06641e9859a05640ad866d059a044c08884d903d205640ad87970f2a142417c859b062624e42478679029e13b435384d902b2056c0af88ab02ba23a43328949126e2484131801f01f913660ac815d02b623a42288665126d07a60ac82cd022604440ad87970f2a142417c859b062624e414b86790ac2057c455815d11d225540a784d9076624b42b886650d96249449b82b903d2098c1c4446d88da0b32336c4b90d95199628482f90a4e4062308c2ef09fe14d433242cf898e0b3a272c7170c210c4e17784ff0625125633b86ca859b25540af8159029e056c4808495021a0a5446182cd09ae139426e844f08a226844d4866d0d9619d44918a5b03e607dc4b3896e924714140ac825f04b625bc4c485cd09e919d628282f502b21cf4397866f0bb6188c2d785c912c919b60ac815b05721b2a166c159092a04340ad82cd12de1b2c480825f02be056408688c3052a053c33b82b90cd90b360ac8495021a057c461890112aa) (ReplayFast.packedGroup 6 0x296c1db83b903de24ac49a855307d5007615c8061097218c40388001022205640ae815b022623a4131815f115619ec03985370a0a053c284801d091a122c495892f0a9e155449a83eb03ee0a4c2e18a5b0a361cf4338866f061a158c2ee833f125a0c6c498401d80e6000403081110226045c15c84b90c6201c40ac815d02b623a4131845102be22ac33d82f5029e0b9c37184ed0e621a9c33785db0bbe24a400e80fb019e091a08bc15b02be056445583b7077224ac2a7893480e30184000811100c2000408b82f50a0a018423486270a3601c42ed800102b2056c089812f097605640ad800100c2044c0af88ab00e614dc54f87090e621b2c31881b8825f0184000815902b619b208bc15902b6044c49b407180c2141417a84690c45018600080730a0a0bd40af815b022e1eb43d588b3025e07cc0fb893d06f201c403087050a5208443124071822e04bc000815b02be22cc0fb8379033a07cc49e82d902b224cc0ae88f305ce114403880fb019e0344380894e80e3045c09785bf00e2056c0af88b303de2514039800103ee0de42a9895309320b5429b869f209613a4327419d82b6057c45981f3127a0bd417c801b026314ac0ce412f82b2056c08b893302ba23cc00081df025e04ac12d82d3052225341c7806108a203e40ad8117025e015c0ac893302be22cc02c894b00021b2c13e8131056e1a74398836484b705640ad8001022e077c09789330d9619dc13e813102560adc0ae88f30a0a0bd40a7838107b6018412d8a5f144e1cc4350866f01f6176c22786230b92257a1edc45104c6293a1c0c15b022e057c459815d003a23ca1b2c2f905ce401c338427d82b6057c08b88b302b224cc09780010256077c15b815d11e6053c17784ff0c5209f432f86cb0cee0e04030845104c6289c350801d01f504be0ef83db02b6045c000815912660adc0ae88f302be22cc0a782ef09fe04bc314827d0cbe1b2c33b838100c2098c370868b003a025a097c15d02b6045c479815f116600740ef83db02b6045c0ac8933056e057c45980730a0a0bd40a780970d1204bc1b280610c46096c37588d3129a2adc14882de86cb056c0af811711660f6c0ac893302ba23cc17a82e7016a033c0688247129d04be0ad815f022e22cc1ed80970d261cc4344815912660adc0ae88f30002176c1b28061016a04bc33786ca86cb077c0ad811702b224cc15b814f04b611b416f829106c911b60ad800102b2125212dc15d02b6045c479825b06cb0e3c4a641df87b6056c08b800102b224cc15b815f11660d9426a846d0d96077c2b880970d2615243988a0a8ae305740ad88f302be0074459454988da056c08b8071052e19e40ac8933056e057447980730a6e141417a814f0d2a1a2482582df0c96098c2d7862300c1077e0ac815b022e24cc0af88b305f20b9c02b80591296077c08b815b02b224cc0af88b300b6256c02c894b00021b2c23683db00e614dc2b08571059e244c1bc446d851600021b2c15b00e20564000836508d913a60ac815b00020d94038446d82b6045c14b867907b6056449982b702ba23cc00080730a6e141417a814f0c9e1c8c396872f0e62296c131825b00c2253436584c70cde1c0c2ed844f12d6188a1edc15b022e056449982b702ba23cc0af88b30f561eb400080730a6e14140a784e909be0edc1dc858706f2154c2a4854f00e2251c1ed864f0e5e296c12f825504c624f44a780610a5216ca1edc00102b2056c1b2c62d0d95045e000836507b60a0408b43db82be0564000810d118601cc0ad867d0cf20de44d5854f0aa2264402a803315450d960af81590002043446181f706f201cc0ad81ef07d6154c4c8855112ae01c414a853708da1ba439689e70241045e0ac8001021a0a54480814f02b60bbc27f811709ae137422784511342018449186cb14b619d4314891b0b92197a08bc1590002043448080730a6e056c08b825504c6096c4c6806113121b2c1c7807112ae246c374872d0e461cc41ed84bf134a17bc1b2866706f10f6e0af815900020434461814f0e060ee433783790bb60d921c7c0730a0a0bbc27f86eb0b96235432f411782be0564000810d11860a5448080730a6e14140a7815b0a121b8452d901505be213c3978fc9207e0f6c08b838f0dca255c24d84970b0e03f44d0854f00360c341bc83490a36170a1c7c001021a056414a80730a6e13541c7858f06f217c40af815900020434461807302b6154407083ea871f015c0ac8001021a13dc2848561071e0e9c4cb4117829e0a5480a83db14b61cbc370868b02be0564000810d118601cc29b815b022e025426a803100660fac2c385550be301c4236864e87b7057c0ac8001021a230c14a80730a6e056c1db83b90b0e0de42a7855300e20fac01883da822f1b84372868b022e02522e6c5a71fb5170e0fb83b90de116fe0ad815f1166000403981ef03ee25142a8837889b3123c324446980e616bc00085370a0a0bd40af815902b6044408988ab0d9618c425c82b908d224e414b864b0e461cac398884f0cde176c312851b153e12ee293893488d305740ad8720870305640ad80010d9624cc15b89010b5e053c13e891b0512172c4a6825b202a3fcc110437982b2056c4b0810d134d0d9628282f50a4e1892108c50905f2168430989510b390186030800080e300040ac815b00e1)) (q (ReplayFast.packedGroup 6 0x22dc2db80bb02c21ca47f0822289c30b6c16b815702a2049c05e80bf095e12c445e88c1117e231429f85b701761ca47f0822302c2009c45b4221807e00ac0aa815702a2138445188b905560882270c03f0056027c27084e7855606ca270c15502a2008c47d403f931e008c01f40d98f721eec005403f807e263c11480ff017a009c0a88157117a22e40aa88b702c22ce458080d9164500fe4c782ab1322088401f815702a21d1c3a28c8a8443055c0a88a8f024e02f405f88c3096222f446088c50b6e139c27082db05ae18bc32687291fc21bcc11083f1050a005456b498f82aa055c0a888a3131e26461558045068a13ec093498f82ae05440aa88a311f6067c47e82c703fa07624c6c16116720a145c04345808a0d124b7c04712dd262604d8988931700a413388f493130b240a2898781d2002a4c2c1611301248e164892291eb0aac05b8201040600a22eac15502a623cc47a862b11ed11061ff89670b4a0f8446384c90baa1102274c0c5019212ac09344bb897613a24c1c98308e211d47aa49839c9e11bc7214981930238642378e0c930311d47fa497f9e1a11d4713497d92fa3c0c23a8e2092fb11bc2388e2c92f7373c769841b1d7d25e670886431c2925de13780ec92eb115421e46c980ee1b2403d496b852225aa4b9c3cd0b3925be257812692d7096452f496981fe03ba4b3c5a507c5259616381ff016d258e230862092c316544afc55b0aae0ab4254865e92bb16941fd83e092b714d431a4959893e114c26480c292af001c06445d5966617524aac35d06a1254e09184b2929f0b24122494d861e171c1f1453b903a1fcc29d882087d70af41f543db897e0f6a125c0ad04950e0633c838080e30ec4038494b839235aa4a4c3031f15251e26785fa928b04ac3e749438ca63fb249ec0ab1bc91b9618480170cba005c18486e50c02382a49dc13f00f124e62d086130ba124d620a8bf4861311c418483d492670e1453846e5879e1b9248dc6530aad1b961fb8935047224e448e8e3f123624cc71e86e51c7524e61a68e36926f0f2c1a4493587ee08e438543f7802e0fdc52846cd802e1b32491c26704890fde00b8935124624dc49c83f7124624e449b8417069a38441438e191266192a49cc2391c2d24de11c865c926b08e400b8e049267002400389318a66407a497c2351f5124b611a8f809257072c73a4929802231ba493c47f0001248e1428923124b005c70649238472248a2fcc37d0bf1248e00b89231236247470c4923869a384248ec46f123924860bc816e923b2984534491b8012001c2e64919850e370a48ac2030b7d244e04d8c5886e708dc1b9490d815a398a485c2871ce50d3600b834c87ef105c1fb811307ad24060558dee91bf02ac6f648d18156370238ec01118b90d361a6871d1c09231e2d088c6919f3f34466c13d0d1f1a3c39e48c78c261752455c4050bad1b961f48bee869b1b94455871d06b60d342378e191c26002400383791167006470b48b18c2617ca372c8ab11620d6c372834c91631c742438e068e3b22ac1ad871c915f102c18e48ad850e38b2455c0ad148d140e2eb85d104e2140a1b9cdc1046638aa030c25300c10dae1b58372872b0e6c1ca80c2913f10c41cd903286130c241a847ad894611fa3cbc2e503691c9650182d88adb0e2c2b647238136013a390c64d1406021a38ec47106991c6e16381d88e2f11fc31f470b815636c2384c26b0c4d18461be86111aa11b2e05686ca8e0b0d545254701815636ba378c41507551bae0568e208dd302b472146e588e21972367c0ad0d9d1b3605686cc83030fa40c046cf815637ea366c0ab1b991b2e0558de68d93134c0a446a786fa25b234fc0ad1e5d1a760558de28d2b1be4014468d815a3c5233ac1c9207519b62fe85248ccf393c1428f208c9305ec3244665813600a232ec0ab1b59192e5668e148c9308cc0b74645815636e2320cea103063a2231cc4ef09f60e82308c1bf1f29180e16581488c03105418b45f189de13e421d437386e6030a2e1c4cb18f516fe15281b48b67089c15380c68b0f056c0af804c8ae309bc06345558246031a2a4c3730246014a282c5ff1455023e047892702222622047c113011d13d6165857c89d328bc4c280d3121512ee25d898701a2243225dc0d701aa23fa24ec04f0556014224cc123019512566c5821b1b4d123e251865c891b072c342448b839624fa243c2330e1d121610d8a7688db0fd41f044698436263a207c1ff03b10fae0aa891c87b719dc55843d982aa0f6a039c2b300e50076129801c80c3055c030438f8522103a059c67b01650e061518a3882b307dc0ac407183d601c21bcc5351fbd0d9633c871a83d30ee40f44199893a1b320cbc19905e6065a1afc5350ae90bf6057896885e314c417842f789920f6217ac53105ed0b9e2d385fa85b3127437442d584ea1c12169c46109e909f613b82fc84b70f341af421188ce102c1f241df878202920dcc5950a5d067617282f3048505661dc80950d1a07a2097c48709de121208bc41b062d01ce14882510dc101c62b38590803b0b0c22580d50bc605a407d823d0d9e1a72000c15902b6000400e86ca80c30a4c0f78a5a803b01c40008061022205640ae815b022623a4131845102be22ac33d80730a6e053c31884b90572007449c848f052e193c396872f0e06) (ReplayFast.packedGroup 6 0x12bc250836d012e043c00380c70a2a0ba408883650fde21cc410819d109606ee0b481ba86af12dc1e8844707da1bf20ddc515000e0ba4288891712f9067641087630006067407380e310fe01dc3ea83d100b2355204bc4fb09f213bc3d587b30e861e743d7862f07721364395868b109e163c38385610ace146c3d28349074e006c02b8096821f144425384a903760d5c017810f036e0a9421ec557040a06ca1abc43d080a0d5a21ec4ab094e14dc39283d38e6606da1abc0c1093e0d5c0dd84ab0952129c28883d30aba3f7454282e3049e09c4132843d0ece183c3c487470f211d9e44488990e8f021c3a0c9e70e5a18bc16c460f8912145428884510c1e1fbc31e888d130225f414a8179147d183e27780870d5a279c350872d01f20b6406781490c5e211406887cc887b12243d587b30ece1ec43d0862f087a1ca414b864e887b114427d84f909de401435080fd01f2006c06780d50f520d2421e851b0bb6183a1e9c4ab094e0f4c399c003009e245402943578a2a1bb20ddc4fb09de0b6a087c35709561e6c25387fb00661d2c392849f10061444254855d0006014c1ae834b1dda1ff40dd87f30392365403587b9021e391a392c4ab06ae12a424f84a70ff6000c02984fb09de101416d836110161454288835b1a4e190c31a8d2886af000c25584a700a6127c25483e709f613bc244840505b60fe40608357035e06ac6778ceb19ee060466a43578a221574001805306ae1e8c1e986c383520d7475843578a2215740018053053e0d5c1e9803710aa06a4762847108de1c9408e43d39a260a1466f4357853e054c42d888d0f2200dc5768d231a6e1b0c1ab846b07a63f2422586fa8dff06a44c046f38f6614fc3d146c39a260a1408f46b1991a32f411a8c9a8077146c01d88e516f2060c55f45d583d61b0a2e3c1f7012d000605683fd0001170e81988e30996030a2c3c0ab12d1146665d8c7d0436326a284c5a7166913fe1f085c307c9056e182815a89ef39a41438e3289b70ca4061400187c200044a642db80020b6a058c00101610e56000896486ef00044ac436b80020daa17cc00107290bbe00086b085bb00042e340438002010a0dec0010379066e000819a826b000409a4133800204ca096c0010259030e00080c2816f000405b415f88de0d420aec677057e289a02ac2c700f90006000815d05dd000628484ff00aa0ddc1ba82dd09b60be4000415b8b563f6a02ac05517860a145a74055802e005456f815f02b60152275c46712a913860e487f289b7000c2c342f9800a161a0aec0ad02b9059e0bd816680ab0b7402a415d82b605741fe80c685df13dc27f892685bb0b7417c82ef036606d40af815b009e000c0028001800214cc28c800109ee13fc2d58926800313dc27f848300010e362d3895a85bb0d545d3800085b7100420180c285af117459942d188b2117c1f0425588aa3dfa111c2070151053e6bd83851ae903a60a880d104aa1bfc07b40d9851602ee1438e068163114c25480c2813f0b240788146807b03c40a4403b807609a401e82c901b101be27582dd05a2136c2b18591071a19c201fc1fd0af500f601d803f120500ee01f815502a6054447482c900de051401f806f02a605540a888e905921d9c0ab88a10ed203a4005803d11d6080c01d8772807b05540a9803f00de055c45083cb007a02940fe819f11d900f60a9815502ae00fc45087670ed2054447480e900de002c164803d029623bc26684d311e60d2c478406f82a6055401f876702ae22840a888e90ed201944c3815302aa00fc0ab88a102a223a403488ed00de067c475406f82a605540ab803f1142026c03782eb05ad01be0a98155007e054447482c902ae228404f814f016e0ab404d8247036e05240a9815502a223a40ab88a100d623c403488ed099a235447b85d50d3615a460e403f807e0b24058806f01d20524277812705d6090a037c03f059202c403782a7029e099405b80bb013e052c27781268177088c01f82a702aa055c164814f04ca02dc39988f509c101be3a386f305b6088c01f82c902aa055c12180bb0e821cfc270806f1f5502ee16d8223017600fa3a3c2db044602c401f82c902aa055c3a382ed0e3613843b9c0a50edb13cc0a54747844602c4274473383f600a2379c2db044602c401f82f304ce1a5401480bb80d201940aa80bb0442002a270c8a7033e229216dc223016200fc164814f055623d416bc2f30365088e01f80e304d20b2412140b1807e0b24058826901b3038c12140b1807e0b240aa81570162026c015874100521cfc00580e90292134c3998f94816300fc16481550162011401c80a1008e052c26684d3044626243b8871b01b1088e0aa877f0f160d2c3c142218ee203660cf877481771dcc0cf8776816300fc1648155029e055c4c58029114a40a40cf88a680cf080c0d9403f80ce02ec01f81510162036411082ab040601140d9403f817600fc0aa815702a2228c47d8045013e139a05dc06702aa054405d80bd0ed61db47ce40bb80ce02ec05880230443055c0a887450e8e002a05dc06702a205540cf88fd11fe1db43b58fab0e66263447c4067807e05540ab8151044202ec4518067033e23f205dc023044200fc015815702a2138415782a7118a02ec0d581af15b902ee0a88157033e22ec45e82db05ae03fc05f87331182))))) (q (q (q (ReplayFast.packedGroup 6 0x33ca030c097021e019c25784a50246144428a863d0a2a001c1f185110aba0c3c030880b03de0382030c5110aba145400383e3061e018407080890d861bfc42a40618a2a001c1f1830f04c2200a026c09700ce043c2448515000e144402682a7095e129409180bd044e15741f1824f04e209b431e80611016200c3b887ff10121f644be89810c5e113c14b85b102f61392030c5110a2a18f400383e3061e03840f7806101121ca436186a110a621543be87e112fa2604227817901f907be42d888d0d8606c44c040e1896614e4070885b111a0d6c4c140e18a7e0382030c29300c20224361864f01c318bc42a4089836214fc4c0885480c30a4c25984fd0c8614e2026c0970a2a144431b83d100c2043c00380c704de089c14782ed05c2025c0338489009a2a641b7830f06da2234401867901121d6c01880e10966279c29c872d0a9101361e88061021e001c063826f044e0a3c17682e1012e019c27c84ef0a2a000c25b82e909422234401886f03de0dac02682530f9a043427b835712f20a7c1f486431c8d094e27d84f909de05240a5806b01fe0394819834083df19e4277848901121d6c01881ef01c2279c39684fd09b204343e6814901fe038c0c988450fce0acc129871089b3336c1f48cdc8113054c27d84ef091202a407f8021048605243f388450f9a07b41598253021a022225bc0670006014c25b84d9035e14e40d5828719d1152632184fc8a7306ac67c44fd8c9a0a1c68b44d9896e144403380970aba0f440878007018e09bc113828f05da13ec24487fb10161ffc29c88072032146c26c80850d5a40140ce85270fb2202422685b10cd113661b087fa896f144403380970aba000c02983d1021e001c063826f044e0bb427d84b70ff612cc019874b004602a225bc51100ce025c2ae800300a6043c1e88007018e09bc11382ed05c213ec27784b3006200dc3a980a907a603fc08681490f8512ce6a282871a250f46030810f012e019c00185110f361eac3d384a11532014c2ae87a30de612cc1e883d289672a6423c86c31a86348c1f48d3687a706ec70843d18f461b0c6a282891a2501860878007018e09bc113828f05da0b8404b806709f613bc24485150006144423383e3096618f41e885370a920db44c0898307a61e6c3d987a7096e19e431781130c9e1e54397814901fe038c0c980a90f421e643a182b300c10f4e28a810f000e119c1f18511012e18f429b843d07a512de15283e90352337221ec11106360fa427b43d390e61d0427143d1800e043c063826f044e119c2888515012e18f417682e100ce13bc1e883d30ffe21cc088862f06ad0f4e2888515012e119c31e8067087a202c08883d2887b144428a809708ce18f40878515000e119c1f18111063618bc27b8e1907d2393c1b7801319c90f4600384670a22145431e83e3018e1e6c3d987a70c5e0d5c0898795029203fc07281930f521e641e88f031d9205e465b43d386ae0e9e318889c86af39ec0d58e188637044474282871c750a96732846f1d090a7e0d58e76812f043c00382a90962025c2b88226812f1454087800709460f8c256830f0caa122403382a9096216bc2e58225018e025c130c983002e26020ddc1a90356337a04bc803111221bc42a87ab053e113401b8153010a1ab435789e7200a213c04b867b05620b940ce87e703da098416f419d804e064a04bc0b703ca025c13087e7040e009c10481fb0eb6065c442881b076e146c29e8706812f19ec16f860d0566176c1228844810f00c401987fa80cf021c03384ad0962196c1e94087854a043c0038fdd05e609bc2aa81b280cf0a9408783a708ce019c4a983ec80cf0a9427c84ef00ce16fc1b581b280cf019c1d385af033a080c04b80870ec5025e087819d074e10f4033820303f2080404b81530b5e06ec043c08713ce1cb431781988377043c1b78515000e119c1f185af09f613e4277848910e6224c33e83b906ae21fc0dd8255063613f421c41bb9042224c288857910d63e5c02e85671ad6005c6cb4097840207e410181530a2a001c23383e30b5e12240db853706da0e0443988930ec6208433e83b906ae21fc0dd84fb012e09520ddc8210ec6224c00185110af221ac03d805d0ace332a04bc89309f213bc28d84fd11ba10e402e831b10d5019e21e84af074e119c2d782a509f213bc0dd853706d60db403381b303ca07e404b41bb895e10f43d787b30cf2043c3d385150ba209c41d384670b5e12240db85bf06de012417281f904021d0c317879d0f32055c1dc83570f5212dc27e824503761e8225bc79d0e8613ec27c85150a22189412a85ef0f4a3e5c3d0863500ba05a46bf443d840a154c2df43a7874e10f425784a10f5510f61528515021e174400380030a220c3c1f681230e66013c21e80c6874f0a9428a810f0ba216bc00380030a22045406383a7111a128454c83ed0e66013c21ec55709f613e4011852706910fb6288843d036d0e9e08a819d09de0e0404385370d5e06dc2df868b0e660b9410181f9040a12843ad881b110a11cc02b805902961f320cec2a50912144401781b700ce06cc29b81e505e607e410282270b5e196c2ab84af09420db404b819d110a22343ad881b05460ee4328872b109e163c2b2888e833b0a940178fe700ce06dc29b81b303ca07e410282f3044e16bc32d85110aae) (q (ReplayFast.packedGroup 6 0xc6e79b82e9850a399a16cc3871f4506c60d88d8c8333144416c81c90396066216dc46f10bd0b662888815070e0e140cc42a18a2a001c15042d58a2a001c23642a58206030a151c511030215f2150c45b08aa0f8214bc26501910a0e1c980c285030dc418741b1850a356a0ccc57d1b51060600380ef18ee03ca092cdd1000601e4009800f1226334a04fc515000e109c81984cb07c9025e6f78089850a3702033c01b003e1f74296819680c3027c0a5404d8a220134254849f00c2145431e80d8809b01340038283009a001c0658061095e0c3c2dc80670a2a001c25283e30a2212bc02685d700c20a8409283ed0aba3b1476681811c21019e28a8007094a0f8c257804d0bae019c030835b10b6215442985b71d8e11c470a4067852e01840268515000e14440448097094a20bc1f18066812f0134044809681b30364070cea9050a3862044c061009a1454288849f09560a0431e8285050e3862033c63d1301018602685150a220184044806701c2066424f84a7104e18f4142828706b6100c727419980c214dc033804d03561fd415081b681c3019c0308537009a12b425480e1104e0c3c0db87f50362094a033c04d000e019c0cc82a100c214dc0cc80e10a2a144424f863d002e1014044821b08063d6c1458e4a8543013400384988333018429b81b7035622d404482971016085c10d804d091209841ad82a1093e12ac401879b010a279c39681990c562032150c515061e175c6934297809a001c14b4089809a001c044829789520a0e25880ca80cf12bc03342818f3e20dc28a8511105e18f4088862f1c7d098629b81b106c222d2070c0030962014c02782ad01c10226030804d000e02240658123024a12bc1f6830f0c0e06ac3fd40898112127c253806109f613bc20282db07f20984321885b111a0d6c2378f1484c33c7479a835b08de2152044c061093e13ec27782db0111081600b8f1481c3080c0da40898356005c76a8f211f5a006478d838d1e3d01862888061095e12c404485570aba081409184e68113018425784a50a2a12ac00383e3061e013425885d70112048c0db828304363dbc6a18e77035211c4401408980c212bc255830f009a048c0db87f503520222030c04d000e032c030826101c20134140849f105e20dc28a85110c7a04443178e7a80c30384030804d0a2a144414b84a70aae082415085d304ea14a40ca42a1809a0a0413080e10a220a5c25380610aba068c24f882f106e05cc28a863d022218bc18d8a331c7d0a5e13080e1009a0a0403085150a22175c1b2882b0546080415081b305d6065414b852b0aad0a5e0268515000e0ba425082968543013441585150bae20dc27c84ef0a2200bc1b5855705aa0a82151c04d050220ac28a826101c2175c41b806109f214442ac87f505aa06a4150c8350b620e0214bc82f0a2a144431e843d13050a06003804d018a0384026851511560a040708061009a13ec2778297012e129c16d82a10506086c7ac8d4303520d7445a42a184e6000c029804f040200840c94297809a001c28880670aad0a0e68981a9052e22d2140c0610412013400382810a560182130c06104c214ac0308261009a08240038281832a09cc0624261809a1e7c28a80070a2203843d982610aae129c17484a10bae1e9c3d585b70c7a0a9431782851e8d0986026879f01c21ecc00380cb080a127c3d582610c5e3d0410d8f7c80c3013400380610952032a0bbc2ad0aa208140da416584fe0a02070c4a901c10186070849f0542013428a85110c7a05943ee87ef0f321f9c088862f1c7e086c030416582ee05d424f804d0912059441b879f05460b6413f85110a2a18f414082830cf20b643d5862f0c9e2f645fd42d98cf2054c80a904b1f920b64145811c85071ecc44681530222138c5a48fd885030a041418e3e86cb0db4187434183f2076a030c28500c10a8602682a10682025c14284051dc10d060268007050a032c27d84ef05b60fe476a81811db10a8628a851101c2127c31e810f9c5a0a1c70d40e1809a025e00380ca80cf129c065404d8a2a144404b80e1094218d402640618fde0d943cc404d86820a2c07084a105420d0431780610f56043c033804d0b5e0e9c29b8364874f00bc0d783d28683019c087827b03520a1475442a1821e018407084a100ce025c3d9888d02222274318827b83523862087c06101c2128404b810f0f66223408883a704f5043e087800700c2038425080670a2a0ba427c84ef0f5618bc13d81ef06d6260414281ab1e8109ee070806709f213bc1ab836b19c9043e08780e1094218bc316888e821f019c150804d0b5e1224390406781c21284030804d0b5e025c033810f1015098628a85110c69043e401879b0c5e066413d872c81c3025c033810f0a220c3c2ae80e10ff60d0413043d187a23d041458e3687a30a1c1b7c2851cf50d061b08297050a0d74723429786ba3c62130c067012e038440580610f360a8c0018053009a16bc24481ef0c521c820f7c1ef1a360a1467241ef85160a1c66c40e18a22019c04b855d00060184029810f061e03843d9885b006e07bc129c1ab06b633aa0f7c1ef07a5038603080970006019c02985110aba03820f7c2851a25038628a85110c6e07bc29f80e10c5a1ed401b84b283df217431680e1035e14e2070c4b303523b42044cd23002e) (ReplayFast.packedGroup 6 0xbcc17183cb079213f428cc57503b513f63a788290006203c03d816900ba30e226cc2f305c6408c0ed80570ac226f20c4c3cb0051053e039826b04ee13640a781bf03120cc427e8179041a004474d44fd841a3a240b081a0831309dc1358073031213620a7c14f0a2215f20a7c27704d601cc26c814f031308340c442bb8eea007c3a6414f84ee09d403982f305c6076c13584d90576000c1e5832700f6053c1a484e7841a19fa0a7c01f0f021dd402e814e89b31dec00f83cb0ea10aee1f68169003e0f2c3a6421989b201cc13582f305c6086415d882301d2076a26cc01d096201cc0b4826b04322132258c4b119090aee426820d074d086600e80730a2209ac13b824f05e60b8c15d8519074e12c40bd817f157e320410c84d9092a13961e4857489b315840ed81cb0eea2044119815d01ef1a8407b44b19922086c63942bb8cee0074039826b04ee093c17982e30a3603a40ed84950962205441e87810576079c0b48155190a324410c86de896315a42b18527103903a628885990ae901ce00e804d04ea09c4135827705e60b8c3ee84d901d2118431084b10fc6139c27984e500e60bbc0ed87db0fe215a424acc7f092a327a273c275096203a400e84610c4209dc3b782710fba09ac3ef804d000e030c29384e70fd61f8c3b787df000e144426887f10aea03b43db856301a237b46ee823508d912c6230827104ea1f7400e826b04ee12c2074c27104ea1f7413b801d04d6186407484b1877a12c2074c619009a03a413b82750796030c3f1861704e209ac28a80070bf610c4264833f0fce0d2c35287e0892b086c65f40e984ea186426c82710fba0074026826b04ee0bcc171802901d2125427e84d10a730f2406144fd8e9200a43f1876f0fbe001c00180ed0f6e01e4068805b186503a63b7800701e203a4274cc4b189e086c62b44d984ea09c43ee801d05e60b8c26c83bd07960f2424ac7eb0e921f8c00185110fe215d42b181db0fb601ec02e84951ad501ce28d876f02aa1f7c2b085990fd619f41e5874903ee110c427807289cb1dbc3ef800709cd136613882750fba09dc3b7826b0fbe007400384d909ca139e07887e501d211b42f187f089cb12dc00e84d90c4209d413b826b04e21f7425887e3009a030c3b787df000e144426880ed0f6e1fc406885270fd615d42b18dff1bda08d46ee44d984d612dc02680c30036185c26c8431068d136628a85fa896301340618515128e12c225bc007096709c416b44b18ede1f7c02680070186134c26787f101da027c3f284a58bc611b66f78dd104363802227c2370466324a201cc53189605ec626434987961d520c4c64102f2062476d401d8806007430d861d000e000c288827104ee0bac17980c9080e17241a483c30792155c0da805109d1103e422820d105d0e9e1d38c748807007430d861d000e09c413b80c9080e24da1d3cc8502f6326a1a2c7db02c21fca0efc4d1087103a63ef80d50fc9027e04f884101a21f2204fc0d301aa1f0200ec61b0c3a09d4138826b04ee00a41e584030b92113c00e8407067d01b60369022803b013401483cb0186006c00382f3081e031408a801d0fb620443ba88210cf20a7404f903309a60e6c0ef87bd074e0af40f680e8813f208428a80030a22133c26484d1086615f431a881b00fe1ef4411859d0c5602941a280d10a76011c2ae8dfc803b045404f85150006144400e84cf0992134431a807f014a0d1424c84a502d211b2252c97d033e200a00ec115013e145428890330996134c1cd81df0c6a007424cc7df07a62614422401d8a22145431a801d08db1fbc3f385d90f6d00760b4897d111e1e2400e8876889f013401483cb0186006c41287790fba103c4078169087a20b400e8838887b203c41b85150a22133c264857d105218d441788390ad218ac786440f8796144417582f305c6408c0ed806d013606cc545855d0c8d10166eb8de108263762201c277000e18221f6c76f02d21dd21e9c7f9008a1e821d3c7f3008a1e721c9c4d101da10fa1c6c27f098e0a14143838182721a3c337431b8cfa07d452f42e98982131c44041998b6a09743064125824a132c0cc42a3850a06c61438e86824b14540038141036240cc1518125099a04fc1f2809d063608cc420884505d2396c2388f5e85d31054174431b8282049409f8096824b06c40a0800300fe060409281b10006050403f8181013a0a8c02b84b504661f0415b8285050e04ec35e873b0cde2132151c14100063a9c15180790026003c68c809b19410a8e28a8511099a18fc16c41b18992066628a85110c7e066416c82851d0d066614382d8828314542888199028213240d881dd0aea07fc38d863f05460c6c1458e5b0866370218dcf6b0866380a151c5150a2218fc15182d99e920a2c71e42a38a2a144431f8233108a213414286311d0d06c60a081990a2215f41518d9d1b1a36a421981cb03610a8e28881410afa06640e4881507163d9c7a184330363025c04e8233102105060cc8511206636740e48141102a0e2c2be8f66828306648198d9d1e56050404e8df7046606c426687c10256396a0d8c515000e14441f288451ebe11bc31f8f6a8333066428a85110816132431f85e51b560a2c6ad41998332145400381b1070e218416c83e510ca0c6c23884151b8205060ee8511054605041b2c40f0ae9))) (q (q (ReplayFast.packedGroup 6 0x19ba033c3b90b8d01160228ebd035e33b2022c1ab035234b200ec27104d609dc0038515003a01cc022806709e613c426584d3099e11b41f285fb0c420354036852701ed01b628a85fb00da027c3b580d70f0901b60368135003e1de43c984a50f0904d63b28757094a1d3a036c01b009a0bcc03680a705f204d40bc81691ba2208c2f18818826b10146e28dd31bbe086c41640f7803614542fd804d0a220bcc3bd884d1082211c04f801f0ea201b4053850710220be42b2840502f2373a06ac06709e2007413580450a2a133c2fd8621000e132c1f2827708da134c13880d5067212da06ac0d5026a12c425d8c4c81ab1dec412809f09d1019e022804d009311841de80c2808b01cc026800704d609dc0a78067008a012406a83a701ee030c30c8457089e03c420140f7808a03540a7801d09e2086206ac049008a019c0a78073003a013413a827104d609dc17582f3005211844b180c30bb612d406a90190b3a158434d902300d2015c04d81b302ba03dc3c0886d0ffa1f1433b829903da0faa07bc24f01ee062c0aa80d10319062e3c987710ed619dc15f8673053207b40a88ff681ef015c02680c308da12d412780f70ee2062c0b08dc681ef055407b818d8fae1ee433b82bf031d03de15e813d01ee1ae20aec779105220e43df82bf0ce6034446640d588da0bcc171829b053a076c0ae8779105220cc407856702d2377406880d50f7e1344416415d8536076c0c6822102ba05a40e78d71043635f20aec81d02ba2052110c221041a3a22110c169038a0f6a0c6c18d1d263a941198dce831b06340bd8f7904363cf20c6c18d1e1101260228067029e01cc00e827504e209ac13b82f305c61dec412883d02aa0124258802912c60884423829b03b620442b38f091d26063610d8ede809309dc135877b02aa20f41388825008a019c0a78073003a013413a824f05d60bcc171818d005211844b180c30442211c14d81db102201240bd829d0ace252a14ec5150a9217ea14dc5110ae908862ed883d049e0bac17990190b3a158434d884d204601a433b809b0f8206cc16287f9031f19cc14c81ed1fed06361388045029e0074026800705ae086406140458a4e011209ac3ed0c0a3162022c29d04ee09ac1388275003a01cc03380450a36144412782eb05e60b8c2ba804d03b60f6c0248169103a07d41d88135031e1b0438685930a6e198c0da853a826b05a44078007068a1a040d94049904a211c40881f500e21c4c38a89e70a9a063c0b087f90366012401783d310760a6c24d8084808b146c033807304d6093c17982e3008a20f4293884703ea0ec40c686c10e1a1644038856103b62042022c29d029e013430f80c30c2e019c00e8515000e1444138826b04ee0bac17982e305760ce41978527026a13242a4857520460294062896f008a156c31f8663087a08844bf84e7081f2054433856510d90886432840f0cfd04d62888519009a030c24c846d000e000c288807f0af2029424a84b7026a197c062896f008a155c110809f1a9237745e28dda896f013400388d8892b013428a8007092912660268515000e1344266849587ca2362236c00701da134407842bb800e029c642844f189a04fc076429d829e013430f80c30c2e019c039801d000609d4138826b04ee00a414e8c850962209427e844f204624ec626429d853a149c15d43ed889e08ec650429d84d601cc811827704ea00a4033801d04e2149c1ed85110af20a7440e8169108d0f6e41e816910290a7614e88251022159c24a429d89fa05a424a815d8ac6208a033c14f00e60074026827504d609dc00d84b701860574033877b0f021cfc10c85270f1a0aec81183ed05390aee001851105e60b8c28c807a853b144481185790576159c02e8d7a80cf053c02684b701860574033801b00e60074003851104d609dc00f87510eaa086430b85270ebe0a7426885490aea1d9407687452046158c06882bb02d2377214ec01f0ea2001c078875701aa11b42f18764843318841a3843120650576179814f0036029c001851104ea09ac13b82e302ba15fc10c877b0aa614fa10cc2f3029e006c053815d0afe152403981f50152019c00e804d0a2a001c288827504d6093c17581550432133403483e50c7e197c148829d0932219443b881b111e159c1ed449992fa05e44c0429d805e2134408884b09320b0c38842198afe000c28882f305c614fa0aec2f3029e006c053801d02ba08620c5c20d0ef5057625a82f3029e006c053805700ce01cc00e804d000609d41358277049e0bac171851b0aa21dec3c0878d0f2619dc15f855300fe1dac0ed81510ac2165433181b50f221dc414e816103da057452f86c10e622f5c0c58673047604f22a9c515000e144426884cd00d20f943c483ed0c7e25f22a8c61705e6053c00d80a700ce007413582770a4e001c423854901e221ec06a846d0bc62252033c01b029e01cc00e804d04e209ac13b82f30ef2019c3a780a708c2030c10c851b0aa2149c4194551896a20a43bc8825000e144417982e30afe07d41d8854901e220b406a8551101e15e40b485671bb9154602b81db00d215843df8591057a2f7409e45498006144417982e309a214fe2ba81db00fd08662308621113e0d1a0a7c27104ee08640a7877900ce0f2c3a7421984ee09c413a8189043209ac41280730a22) (ReplayFast.packedGroup 6 0xf2c19f418b8b6603220aec2ed05e6089a098cc87018d04862d283f2823f0d842a34111897e063a036c4bf00d903f65eb813881f7038c0a640eb8412099c05b40dd8046042a066c677052218c41c440b3898e017c2b488ce813309cc0c9408f8aae23842ad408d8012134c26780ee811716941ff8a9c80d70824295860a80cf149c550403f841600fa019c5c90c4d009e019802705520ab415782eb051e0b8403583bd00ce275a035c94100d6276424b84f3075a13ec0a987f7019a0f244ef867d09da1acc08e84e3021a27744b8814901ba0394812406b93b2140426b844d13c20f0c1de83cb079227544eb88cb13be278c15c856302421aa43578731109e3f3422185db0a361892019c027055a0aa401983c913bd019e26189e28067009c1e1803280a703940a44033855a0aa44ea89e3055a0aa4157894100662774013850105d60ae431884b900a627840c685db0cde2dac39a405389720ab415482af128219f401382eb051e0b840ae8971097218c415c8491075a054c271808b1f9219bc37d85db0bbe11444e9890501c6091a019c027055e0ab4154894100662784035862913c60f0c4ea849b00ce276c04684c300a5023615682a90572009c1578941051e05744b8808b0cde176c2ef82f701d6274a045c7351f9204841e588ca80d7009c27984fb0905019e224867d004e0eb415782ad055225040a982b90bba12fc816856300a70ef44eb4033804e13cc27d848305d6009c280818d055a0aa43fa87f700cd009e15482ad0fea0abc4a087f705d60bb4013848909aa137c24b849b092227644ea89dd13c60ae401989e108ba1724061818d0c4e132c2ed851b13ae014c4ef85631f9a1ce4427858b0a6e123c033c6331fbd014e2a7859b06f2123a019c2ad05520abc4a080270922277424b89d909aa12240d78971099a0662013c2af055a0aa44a0828f004e014c4658033018603ec08e8941018603ec25a86a90e622f5c37b806700d625c415b805b0272275c09684cb13b6278c4ee86310cde105c23b406b896a133426989dd13c6275c15c81b280cf1aa437b8bd70e621acc4a080fb096a054c04789db014a25c426684d313ba278c4eb8677057218c433783b308ee1034276403385520ab402988cb004e0abc4a0828f05da0b84278844508c2115423189e113b62414131808b00ae01ac51f80fd005e00cc35189d50d16019c4ef854f20320cd41bd408b8316047435686a101f20ea4067814d12e101ae15482ad08c6241423089e104c619ec22a89db055e250422284f102a60bac14782ed05c2015c035808b011a026408e810d12e2052406780b3097e278a04cc6ad13ce3f2435082df0df60ea415a84bd12e2272403a89d680d7118c482801f1372006c04286af0d1611cc09889de80a70abc15682a91282054c3fa87f7051e0bb41708099120a014c278844508c211544f089db0cf6098c088801b0152029c01780850d5a279c35986a1075225c4034806b1392275c15a85d5097a0b7c4ef84ed03ce0ebc4dc89d50a56153c1e2411184c619ec12b8a3f021a00bc0c58971015201a40a480251392033c4dc82b503ce0f62029c2a9055a1fdc3fa8099120a009c157828f05da030c02986f90152015c00d80251372097c4a080fb04ae047422586a913b62f5c04740fb821a04444b884cd13b9014e01380c305520ab43fb87f50132241401780530036009404d89b904be0ab4154828f055e250435589d905c2062c08f86a90d5a1cc45eb86a1037625c4268814513b6033c22580fa837712d415682a9056e04e409d80d313b6133c0dd89d680a7009c06182a9055a1fdc3fa809905da014c053408f896a13442648971011e029615b813a80a700ac25a82ad05520abc17580cd00a62a5c44f839b031a275c81989e1014a13444b8409985d60bb4011810b015211f40534027855e0ab4154894105d60a3c25684a909462774088811d0d5e1a2c01380cd00460262013c94113aa232c01983b7019a009c04cc10b0156032a013c01b004e02640f989b8835f0ab4154815d014a275c15789410912125c24889d913ba132c0ccc45b0185057615682a9055e2504279850102ba126c24889d5026627720aec2ad05520abc4a0810d051e0b341d684fb056e043433d8153027606647e486fb0892276c09683cb13ae016c46540a5855a0aa415b82af1282043414782ed02ba276c05281af0d521cc45eb813b00ae016c46580a7003606ec4ec86dd004624120ddc2ad05520adc1bb89dd13c606ce318838b0ce106be15482ad055e25040ccc10d051e04720aec2ad05520adc1578941021a19ec0a9828f05da11240cc86b717ae3f24052811f0dc600bc1d983b1075e232c4ef89d502ba02a2052c2a9055a0abc4a0849713b2116c15682a9055e250424889dd091202940614199827604e402b805b01a6232c1188904814b0ab415482b7055e2504086828f05da13244ed89e3089217740cc86730e6a1cec7e486bd0276015c02d88cb014a0466017811883330ab415482af1282043433d8153051e0bb42b0856313be166c2a789d509360ebc189418f8bba19ba0c6c5c90c45062e086811112e22774266814a82bb12b42a783c506720dea0aac1bb19aa06bc708414f889a066209ac27708ca3f4207bc4a70786030a06ac02b14960aac027407388ca09dc311406d8bc6)) (q (ReplayFast.packedGroup 6 0x27442085df10fa007406e80670f0a141c43d80d10ac637b2036c0210076001c04280bd01e637bc04f80f901ae1e142318111025601b46c6411d879a15d2036cee3009a000c1a2806c822300ec0428e3c81f300ec0108085017a001c0798def1082112c28a80070a2218fc04c8f2b082a3cdc1f08e3d021a02fc3d040bd8076021404e8ea7001e161c650409988c6034a042c03b0a2a0214288863f01320494052c2851c5502660268517000e4092042c02105d200ec28a85110c52021431b8099109a21041d487370e761cf439890050d7a0e3422580c1104a0a44162867702a20a143738057014a093c139902314b6070c08a40a58182209422f818d1092112412e8e170436183204cc5110a2a18fc233863707ce008401d80070c52027406780ef04d2117c122818d05620a1417483810272220444d86b90892029204bc213042e0e22042c0210076001c11480f3010a220406b8088810b0e3406880d704661e1474b80c1105a086c7878407002e3bc2036c125018500863e486290fae00ec05e809d0f820afc036873d0bc602143e386770a2a144431b8097013e1dac06087bf052209441068bd51dc63a9c52d81e5034a05d43dc87b702ee026401087d103ee1d12069c04d0b8502f604287c70fae1f2425f803b0a2a001c2888629019e060407980ef0f7a09a422f82c30c6e18fc0c684670fa6177422481110e6e029637a83d5083902460bb8576810b157c00387c9088e1f5c33b84bf007618a415c80910fa6177408887350e6e1cec7e48ffd200a1a840a787bf010a03bc3b5809d013e098c07c40858552013413780bd044e1e542d7865302a60a5424b8703010a0fc41d6802f06c60c1c1bd87c281231f5c00387c90076007405285e301221f02052c3af0f7e001c28a83e707c21f2401d80a501e61f041068def1e6e027c20a876b1e5602ce1e9832f02690296003801d0076024604e8245030203bc17082e50f7a01cc32981b5033e1ee2038c00705ad00ee01d900b0a2a0134288804900df132c31f403b8a2a144431f900b0abe0ebc28a85fb0bb6000c288862900760ac417082e504820b1c2be807f00de1f243eb87c50f7e1ef425f866f0ad21ce442780710f6e079c1dd8b1503922ee2038c01d032a146c29480710fa101be00e806f0a5a0652037c2e902a214442be83af00de220443688390fe2208c148825903ce017c059896b05be2f5c34480a5027a043406987b50f262a3c09a802f00360244011876481672c0c5838b1702c23eb2037c1510cee0ea439d87310d7a01bc0598115901e1f6c09981f503da20740bb87f28167017c2b480a5050a362a037c8290fc620540f3896a8077157c80583af003a14542fd85db0c52090c067811500760544174806f023a19dc16283a90e761cc435e813d00ae0ab40ee844505820abc05b81e5026602cc4b587e2826725ac3ed411d90721ed43f882b705220abc12c811d02ee0e5408c411d90da05441af889506362f5c09e805700be0774411406f8076157c805801d0c5201bc3da82af016e08040fd8119901a03ae0cf882280df0ba428a85fb003a090c06785db009a0b141d487390e76213c35e813d00ae40a422282af016e03ac2c381e5040e07140cb851b0c26198c29b858d0ebe016c433403ba016157c1d7801d0a2a17ec2ed86290f921f5c3ca87c50f7e0ae425f82af0cde02dc398803b0f6e08040fd87b9033e1ef201dc1e50cee0ae44b58157007601bc3a2820b0fa1045600385150bf6402c00e824301de033c2af83af0bb618a408a8153023219dc20784bf023a043415c866f0e62032c232801d0b9200cc06082d30a4e1efc3db87d103ea25aa08ec6290bb6033c20784bf20660e0414a82b90cde1cd47e48587023a126c24b87c3152e1f1a08cc55f0a2a17ec805801d0486033c00380ef08ca40cc44087d710da130415b8295021a046426e87188233043415b82950a2a17ec805801d0486033c44084c102721adc35d884f1ffa3f2408c885d09361c6208cd00b003a14541e18119016e079409985af116217242068875060e125c1f84133803a013431386630a36149c29b83b11129046614a8659023204ca207c7c9021a0e0617482c50701071620781c50ad2159c44a444f872e030a1d8c3b10b25112e094840b013e035c3bd44458f6a1e7405987a48887168c3298908887b01ec0a5440d88c20cfa201c4a1099611fa1ffc3610a890fd600b8dc487e70c146ec83011baa0c246d743ed8056026c36443eb80f2180c03d43db860a16a44a843d9860a00241818392875f0aa41d742c1907220a43df880f01670b040594209841206521c4c67707110f4e23282770c490f1e0bc817b19710f1610d85ba877719dc15c85eb12d50ede256854b0cc10ebe13885cb044d0ea6162866e82671afc09943a789e6140421d439987f6259a1c7c5a500010d161de83cb00f10c4e23584bf07ad0bde07f80ec85070e6414142cd809a238c1ac80c2857712ac20442ad8a6a0d7c2be81ff0e350a760d190128537241c27c84f107ea1c9a14cc4c909050a3e1e3855a851b0064730426b870e1c7c187425f8856095e1f2819987c240cc47184cb093e0662123c291041a0e3c36a828c8463132c1dd80c284431184311421985c20bb40ec41bb83f640840c941b384ca09141708226835f08d45bd418f8052) (ReplayFast.packedGroup 6 0x4092059c02105921db204ac511077a15d200fc4f30042144400f85770aea0e5c63c401f804214542f9801f017a02540018511079602cc1de81c505960d0402e852f078601442ad80eb066603d47658d3f04c23dd207ac5110ab6000c02880f50b021d7c42c8807006a094a07acecf09163c1a075c8e309e6013428a85110686000438b40dd82f23042060c07503b902d640688070aca1fca059c0b3077a02d2059cf0b1da60b2c0ee834100ba015c2978f7b02f61d243f587d9078602cc3f040b5800601ec05a40bd8592315205ac8e31b523d9c78581c9070e205204ac095017a21f200fc3cb0a2a17cc2798021000e144400f892301e202d419d83bd0aea017406e814d05c60b940ca40b589e614441de857500ba03740a682e305ca064a04ac0c11102177c420405d8596017200fc5150be6238c1d685110c5206241de83c30aea03ac00f87f10e921fac3f287e30fc212fc0fb85dd0ac619ac7b38739070e025200fc189077a03ac29785150be603d444a887b0ebe1e342ee81f3003e02d4641817b192503d60c483bd01d614442ba852f0a2a17cc0fa851d01fa02d43c980f501f21e0205ac01f016903f63b287570692177407cc5631ef503ae28885750a5e226c44887610f1e1fb4434801f0ac603aa07ac7850f2617743c740b5997a02d43b285dd0ead02d66468cbd0d620eb401080f510f62104164809d048a033c26c80b50392206207ac8e3195e13cc1d680210182106c16480b500ae052a075cc7f078e323a06ec00301af0ef403d4037806200dc3cd40d39b2a0d74664403181ae00c406940d78e8600d43d140d3806e1d4a043cd0519e605e46184037810e00dc3a540bf83fe076a059c0350a7a056204cc00702020a5c07840978566091a04ac68b109e02541b081e881230e5c001851100f60f342bc405d83f6076a02dc05b0f7a01743a2405b80be016c3a64073800601dc1e0807e80e310140388efb082a3c02038c41708363bca037c00303b607740fe807880db112c04f876a80cf0f24297403b80ce00ec6b840678392073c76f403b8396362a011cdaf046a3702010c5150a2200ec036806700462204010809d1082177c43e806f105a0ebc31b406f813a210411b82351b8a145400385110436377c0908dd900de301c31a406f8ca600646ed40218042008c44082c500ce0ba401d85150a2218a40678181103218dc142819f0272200435e81770e7621ec2b28670804701b401d8073013a030405e80670a2a144431b83af004621341068838804701b401d8073013a030405e85110a2a18fc0378637075e019c01082e902a2001c31482c50bc620941428091012e16bc2e483e1107e01c44ab81350196026433885610045026622387350e763ff435e8139082e106c1f780171d71008e00181dd068a008c07a8078812f007400382d70c45024604e85111022067c3fc81770aee211c0f58565012e25ea039c06700da0084174803b0a2a001c2888629019e060407980ef04d2091431b82b105c20b940398653036a024408c83af0cee0544142813917ae1af439d86710132067408a40998ac2067c2b485650ffa160c403409181a602442ee80ea8123067c40f40738076001c07980ef04d2091417282b10302033c033806d00420ba40a88073036603e42c38193013219dc2ee881f0fda0a14048409982a2208c44d87f1050a19ec048c1e701fa25aa033c06d00420ba40a8803b000e18a40338091082602640c080f301de08a4134824505c20b9405980d7036602fc2c380dc81f320e42ee883481bb3b6474f8193193203740bc87f0817f001c01d802100da019c048809901e6035c0d980ef04d20914170851502a20ba40c0822905ca02cc31483e10b0e000405f819301f23a2470380dd021a1ed207ccbe302a203743da87f1021a05e462f40dd8bba207c3f68835039607041dd40d7807600840a882e900da019c04880990302001c07780f3045209a412282e105ca02cc28885150c6e104c32981b501a6001c06b81211e61035e00381ab02423a7a069c80d0bba2022059c5110a2a18dc20980070c52119403983af031a194c1f08f31036a3a7c76c81ab101a1fcc3fa81cb03820eec0b740998826106c28a8007013a379c06083e1017a117400e81210c450246033806d004200ec28a85110122027404c80c1017a00740378221016618d4329844b003237aa060c5dd0bc2213205ec89b0bc6212204cc09d0a2a001c6f280bd082e112c4268f230bba0f8442480c107a61104039409180ce01b401d8515000e14440c080f301de09a412286370c7e0b8417280991d3a024441185dd103e01cc3298f27036a06ac3f940919dae013428881cb03923ca46c1857d073e0e5c152406780da00ec28a80070a22019c069818101de206431b863f01323b5c0cf81cb1002024479440d3910214540038511013a21042ef80bd10fa01bc00e8461154218d40c6832f075e1ad205ecde504763b5a037c46101a5019e440806d0076001c033806f010b040c077406f813a21042ef846110f9019e036803b00ce01bc0c0809d108217945ac8d7080df019c440806d00420ba401d8629103201bc1628d7103960b3c39d86bd027a033c11d824880df008440c804d0a2a144402f805910c21d5c1e0806f0185019e18c803b00da220401080030a220df403f80790302)))) (q (q (q (ReplayFast.packedGroup 6 0x5de2d4800082a7238c0a94157979a1b4c0ab41758cce057614582871c5d05666c081c91da9055e0c1852282a70cac061415182f63ef20a7c3fd04d504ee00f837880a7134402941358a620782090c5ff0bcd04660c18c108223003c0098c2a821b11c423a8f388203040408c8d72820307240e78eee81f7134c03040f983a215b2075c4a10d7e120a02cc4cb00b2100c2508726804703ac01140f78a622582075c0cf06e5039e100819481a7168445840b5859203ea053c3bd04a9021e05781bc80b71284118405988b603da01bc6130b42174415488c6806b06dc10086da804b0f2c01240339c6a08cc71140318bf617d42f883a709a2115c061402185960b1c076401f803e115400f804d025a016402d8135004200d401880f90066007c02680c308860f0c0018345009a07743f988151026207429e8153063e0ca406b803680b7013409a853880b30134073851109c900de00180510fb61fcc40980870e99008628881bf020215f402680e7000600cc0df810100fe008401880f908860f0c00180370796014201bc111037e02d401b8333001e0482010c1bf0066007c026851100420164061805b00bf0efc2bb405b8a2215e41e6805a80b3133c2be4021839e015c01880f9003e072402c84cf0992234c0758f050862006401040598392034c0e7803101f200cc02680c308863c140d587b900b2017c1e087fc806b04d401a4025840e009405340eb81a607247828ef903560e1c3fe40d3839e043201ac04d003e04b401a40b5837e044401b813b03521fec1b080d2806b053c01980b5037e01340618073006203e422180eb003e000c06b83c300b6014408880370276159c3fe8349006a214201bcda504c200da0a7c033016a0134061803101f2110c075801f00d606fc039804d0fa2201c096886700be04440a883270652065a05ac13501f2053c0758031006601340618443079602d20a9c153070e0e2c7b1415382a235a205ac073078602d20a8c1510356366a0a8c1ab070a369205ac74d0fe605cc0018051102600d405a815106660cc40cb4151806a094c66488971a09053e0758033009a000c0ee8135023b0d1406140eb803e01340968033009a039c28885750afa013400180eb01d2408c10440eb872e047407e4031826a007c22a804d025a00c428884e5018500c6018801f009a1154073c135018502c60d48fac806300c417580f9009a14442af86630786039a018c0f9003e013428a80070a2200c409a86370c7e198c05882dd01cf0f242ad403181d6053c00f800705c2090c07380310abd053e28a851104ca053c11340eb803e013409680ea8277073c0e58cc6826f06ac7d6413383f6064c17181da821b072474940598f7201643a540eb81f200cc00f804d0a2a001c0018511021a0774037807905c20b8c31b81350c7e198c09980c306ee03aa099c3cd051d04660e58d96822304646b5410d8066007c026813502a6044409a8003006601fc00f804d000e043401d8d510f7a044c40d8133026e11fc1e4819a821b000c019807f01f204340ab87f30f7a205440884c5057a054414982851a9e353457e813b045606945d94157850a072c6a7411182ae000c019807f0221055e09a8033003e01340a9c0d700b5053e154863681af115406b4135803e1454288813482831154061413d88ae11642fa80ed12e903e600f804d0a2a144407c84550796030c09ac4c90c7d04ce33f803b102904860e58c38822b05ec58840f98346157c0bb8115202603e208cc1cb1abd045600f804d025a00cc001807903ba016c2af8177022307146c5810d850a3562080c01f009a04b207ec079073e113a07cc5110aed03d621080c280b7016c3e2875500b22052058c0c3016203ae22c818a8067007c22a8033003e134402680d78796030a019c033003e035c07285110a2a001c06481370c7d02f63fe88070ac6203201bc1b7199602d42708d068067007c268804d08aa030c1e183c9025a000c2888033017a156c0ae8fdd05c6052c03d835f018100ce00f84d1009a115406183c3025a000c0758051006e16fc019814a81d7007c288804d025a134422a80c3079215d400f80d701ca1444001804d025a145400380eb00f603040ae8131026e2b4a075c01f01ae039402684d1000e052c17082e30abe089c09385cf018d021e01a8253010d035e00f84d1009a04b400183eb0a16007a060c2cb03b502ce28884f50291025641e88110ad22132019c003040607e403d402182823c2a00fc0210066007c02680c305aa013401080330a2a144438b40458ca6174a019c5150a22133431f401f8792007a018c2af0189007e1e5855f0042140400f801d0062146c28a86250bf60b2412180e3075e00cc4ab4031878600c201bc2e10f2d00c6010801f012a00742808515016617ec31180bd01ae06dc0758031006e011405accf503563502022c8e3036e00c401b8045016a0ef40e240b583ba030402b83850eaa219c428853d11b900de28a85fb101a200440387f90bc6351c05a856301821ff2018c031006e1fea075c04d0a2a144409386570c6d035e279800300a2013c15581b505ca07e406b814a81670ef405940bd8a22246a059c021012a0b24059834109e6000c21e40b3803e0084164809509e6013428b8515000e000c288855b077a02cc03d81db05da18dc31f86630b92) (ReplayFast.packedGroup 6 0x5c40cb400383e601240df8197000624fc01d801f050a242a001c00302e601240df816d032d000e00f804d0006007403380c3066a084a001c049004201740eb81d5003e013400180b7004601a4059806d01860cc41e18175093a00540f7406d8a2a001c230835908aa17cc4a740238092008402e81d7009a001c00180790796030c0118245048610940424023803e0134011405d8092008400f804d000601740ff80bf01820b1c03c83cd12e6030c011c32b01ae0a8401181bc80bb012402e806f05ca0b8c0fd81970076007c142828701b201cc0ca8e7302f601b2039c01f01b2012402e8003004201e40fd819700e604cc04d80b103dd01ce010804d000614bc072811c80bb07ec02481970076007c28882cb00ba0d0405e806d050a0a1c06c827b06ae05ec0bc81ef0ab639cc638833d06d501b63f587f10ac61f8a024c511009201b42bc81c503f501b603d807f00da008401d801f00e6027c267839b0f7a20644118201037901ce039801f012a02440de4095803e0364010804d05f20c8400b81748123007c01d8285050e036418881e9001e0e840ba833318e101ce03d803b00fe008400f804d01220e7c061848110362604142828703d201cc0ba407f86fa007c28a800700fe06f44b684fe80ff008400f804d0a2a001c17c841f09fd01ee0cb80490a22072c2bb81fa80e70cdc02fc00f18e1012602f80b50006008403f809503ea013403d80730186012404c40b58042013403d80730281017e02f837d012a07d4026802100f601cc0618049003e02d41ce81bd12da026628a85f30206026205ac021012a07d403d8073009202d402680c30206013428a85f30186026600380f1129e116c04c40b5804202540fa804d00f601cc061842307410256026802100f601cc061801f019e03f404a80b5037a0e74195860a812b065c01d8233019e0084001807f016605240fd82c9012902d60268073003e145400380b50816105446d806c816b065c01d823301b604a402fc02100f60124039800300fe01dc02f804d0281017e02680c30a2a001c2f980b505a203bc0fa809d00bd02d628a85f3009a030c010801f000e02d41ce81bd0046021404e40b5809a082c4b98153074101ce010801f000613c404f807f00e60e7c1cd80e103f6065c0de802304521c3a04fc021007614442c484d1027e134c0fd81f5013e03ea024c0210076007402481fb01d202d40a1813f09a6090c0fa80fb812a08cc0cb40b5804201ec02680b480f7000c1df807a81d30124010800300ee082c293897281cb007c0268515000e13c422e845708ca18540a983e101de06f404e802280930084026800301ca01fc1cf804881cb0084048804d0a22162405ac4610185027e04e8515059217cc00e824280e70134001807f00e6133c061406d8076007c0fe405f813e01b43c2402180be00840268007016a07b407280fb01dd03962678181074502d61de802080bf008400385110272134c63c8147016a039416680e900be078a09cc0210406081c09c4213842605d2103c01f0042081c01d84cf000e0a1c0f68d5d01e608a47c04213802e0362103c03b003e22b209cc3bd01d3013423180c281c3145400385ec8043080c00f8021037a00ec143824d1ab900860109033086607b2010c03b050a00ec00f819700420a1c0f68d5d070e06f417f892d1d0d0086026801f090600ec43282030042065c27b827f050e07b46ae80cf039211ac40a81dd18f215843e281390d7a1cec338886c8043013400f8483040621940108515000e144416880c3040e03846ae8e2d039220540ee902301d215d41048e7302f61f8a103c63110d9080e142803a84031054209838c804700ec28a80070bf603cc0fa820110820a1401142018076007c20a81fd850a13da010c1ed03fa001c28881dd00420d920fec5110afa07ec01d801f050a0a1c7168d5d03960e2c40a41fb8076007c0fcc285050e3a020fac03b050a00ec00f891883db065c01d801f050a0a1c6e186751ab9065e00f803b021b0a1445640fd80060b9410586c88077043400f8515000e03f40f681f5032e13fc01d828b1c6100ee28a800707c6114c02682f9050600ec0ee88230c62206a0fac01f009a132c24141ed81fa1454003801f032e1a9c27f4197821a065c7da80fd81fa07a600b81f281fb03f40ae810c81fb03f40f6800f03d107ce00f80d883db04341458c5e832f11bc23a8e3281fb007c28a80fd000204ba07ec19709e2043402685150006000419281e9002607cc7198e3119b211bc4328385070e38e46a8809b01fa04fc26881ed1b6107ce145810c83db105443b41e9821a0a2c7034197809a059619b8196821b007c28a8ea91c7e004c00b800f1a363c846518001064a3cb4086812f02ca3ed44328385070e0e0c1bf8d8f01361d6c04986930e6219c4447406180c203ba0f3c1a9173107962f987090bf501ee1e6807a815301fc03e802b041602a4197859e83c3007c5a541d1835a0ff405684a10996409202cc42d206602bc216830d00b20f7a0e1c4a1094e0f7a0dec1bd050a0a2c79641bd9c620a1c72e41ad87fa06b20dbc3fb0b4a0f720d6c0ad07bd06961e1833e833b169428184ad1711066e0d58b9881eb10c407a41978666030a013c0270cc5064e00f815a831b16ac23c86ec831302a4111825b05e606b20c0c4230185)) (q (ReplayFast.packedGroup 6 0x1b603d802300da027c0018305164e005c722848b1c91027e704809f1c220d6c0598e0b00060c1459386c51c2502ce2d3842b069a095a04fc003060a1732036c06d00f5025658982f480db000c0ad8095060a2c9c036801700990256704800302b638441ad8305164e384c04886c51c1502461978f9280f7249472140739cc204dc731406d802e391a026c1371c91008e0118e2b009a388403683a51c3d01b6011806d00e60252026c0231c5601ec7118e0500da024471680991c3e003c62e804d1c5217fc70d821b034e0f142de8daf0c860f9c0578e25061e0d541b6835102ca119c21483de809b01347154099801e02561928c5c812316ac03f8e25003238aa03dc02300da01cc19c8c5c80e7008c0078e04809b0c5c08b840b1b5e02bc4ae4023804601340d88e3c809b008c036804d00e601ec06b8095013205ec04f8091090a0e9472c409f813e12141928c6c813f0c9462f4095813205ec0d78091962238ea03dc091012a01ec04f80b302f605bc29285e114d102ce6338e53003a18046dc409f874a397204ac32500f6319c52a8c5e80f701ec203830f06aa057a048c323012229a420980950672318a04ac921074a08d4718409180f6021619c8c7080f701a471f407582be2dbc31d4073809a008c036807300ea01ec7d08e3517a239ba03dc2351c6a045471d405980b23e2203ac06d0046013403980751cbe29547194075871e01b2039c32300e602ec001800f0672317c63180ad07fa053c11a8317062a0c3c61a840b070a2a940d680b301d501ce1c78e3300d20212037c00306022542033c3fb12ba0e640ce8298809b02d4011c06d0046027c0268e7100ce3a0c71e84690006004c0a88ce31ab62344552406780060c04117806700de39fa026c06d004601cc0268075074a025203ac06d0046027c0268325013205ec58880e0809b000c180822f00ce013419280e480e7008c036807500f6036403f828d00fe00640018301164e01ca03dc06d0046027c03a832501b2038403d8091010f003c632407b80f62f4404340d98b5602ee73284851c6501d604f802300da2e3c72f817b00e9027e011806d013e003c19c8c6e813f01b401180bb01b20ce404f40e5803201ca04fc0e501c2121404f40e5800608bc19c804d80320132070cc6d00d238ea06cc30100ce035e19c80d9090a035a06cc323074a38c206bc00f18d902ee5c7800f010b0ce46324075800608bc6088e6280e7395473a8bf5070a072c03985e30add013673a80dd18d1008e0368e1700ea383c0268e0d0176382c04285a31c2a381c11a80228177383c7038235064a2dec62d408580fe0212026c5ab00fe22cc70840498092013203fc00306023f6a03ace1700fe3834191807480ff01fc70b406d817601b4066c15d1c9d03062098a68817f0e140e583530c6215ba05ec0031f5502ce0598c6a817701b405bc017016b02ec70c40b382e206fc17d407b846a08ec6d840738e1e39d2036c07b00e601b4058ce05002e387203ac3a51c1501b60368075002e2974717409f803238da04ace59090a38c203ace091c16021420984430c9501b600180751c86056c0364075802e000c03a8e0c80ff000c03ac15b010901ce039807500f60c0c03f8e231c0a387470d809f1c52019c04a409f843622a203fc07f1c8a38240bd8ba91c5d01fe00b807e813338d42428e6e80ff383c703823516720c0c00c820f1c2209fc0338e1500fe04845888faf042a0c4c0bf80cc80eb01d403d4091885a0bf4057819880eb01cc03a8e451c123874374800302a2004c6a9894919b501d603a8090812b006471240879c6a2e546d84075802e000c299830316be3832039c07b00e602540398075010e005c7028e131c2a381c11a8f81159a22bc6a64087810e02567258e091c3a12147174091802e0212043c01700ff38146148e0680eb01d403dce17002e393203ac07b00fe00647128e611cea01d404385351f0236ec6ab839d0831021600c8e1080ff064c706800f065e319203dc07b1c86064c036407b80f600647128e61010e12346dd407b8006064c7108e0d1f5a38cc0d483f7125e33744a48d5480e7000c181806714de01ec0398e7e80f701ec00c8e7480f700647128e1103963eb471b8a7702c205aa03ace251cc208ec0438dba80e7385c715806f826e39e2036c0191c8d01a60bc8ba880cf000c49840658a8e190c1aa8b5a803b000c18080ff1f5602ac203830f15720324153801c80bb101c19a8331061e24e425680c3086a034a02dc003178d00e6001858701fe3eac5cd82c9005206cc1228065018a0bcc01c8694809b06dc5c4832100b640ca024c42b084e107c1fd819d063e030a01dc5a904bd008601d8a690042386201dc40b082a36b401d80491736316a024c415007636b420585af0a360c545d5837d1c2619740788e0504fa055c28685f6807736b42d78229047e38145bd8c5b0cba03fc0c583e7004218ec70c402388262832010c003004238241808bab074a384c1bc8e1680430fa41ea801f86160d2c18a401d895e01040934007885a02bc1ef4003832e00ec00181f5046601240df817080070124010800300ea06fc0cb804d000e04b451680f28007000c114801c8007065c02481bf0076000c81d81f48007000c02481bf032e008401d8007027e03cc21a890f024a065a00ec049037e) (ReplayFast.packedGroup 6 0x105c1d540fb819a03e4191893c81f31b9434e405f99320c0406e8f330276017a066c0cd003e018c07c85ab0002018c00b8013003e033407c830501ae35e207cc00f002603e419c809f185d03e600b82851e29017e64c8f3700be379a077cdeb1a26035601580bc819b007c1428063019a0ce404f8110819b007c0318013002e003c07c80cd08e2342c64a809b17563c6c1a8835306aa0df452580d501de3e540ea81b481f30c8c07bc0d91a15020e0418c1081df0bc414e813481d705ec0b6816f041a067c0b34073839201ca069c013184d018e031801e816724cc05980d281d332841928f1e81c30024794813b1e55034e00488df02762402066cc9706723c4a05bcc43090a3112031c28500c502d6182813a80c7018c00b85ab0002064c0ac86d91e3102c6216858680c7018c05882851b0902ce20983aa81630a14031801717263602031c28501623ecc0e483870226018a058c0b10166003c64c83251e4502ce00b8b8b00e701cc0b640b1816211c47d940b1816208e414281511e4902c611c800f002e02c41428339192d02c61428f12814f3c6c78b817b010d026606282bb0191025e0098c2e812b003c64a408382c63eb2039c163173101be00b868c80db0374656405f82f22e1a02ec355009b2e9c0d640498646012201dcdc11b7228346df4037815a00ea019ce730bfe3a12011c02b004302b4005401f803e043c00f80230b4e00cc03f8e25006e38140108b43167e176c0268e2900ba387c36c82b51c362f440418279030e061451386e10da21b1c11e841517ea17940e9405d803e381404c8032809b169c03f8e2503560384713822d1a9e026470f83850b0a0ffc66b8701013d00de00f8023006605dc7104033803e02c2010c01f1c46008c70280171c3a0c0409d8e2706462eac70f401f80ba00dc011804d00da007c0198021006605ec02f806f050e3a140b6819f146501be0bd8e3f08de05b40df815100260d4c6a8856b19b100ce7078e6f1ce638d410d846f041e08a40198db907ae102c5cd806e803f01b400f8073064a017a039c023003e00dc02e806d00e6381c70c832518b62dec1198dad0bf20bfa039ce0f064a01be0078c6680db0174026801f0046169c03f806d00de00840bd8073010e38c472c80831ca9021e29a816f02da08a40df82e70d4e15f2039c5a700fe18a40bd816d016624ac0bd848b010639f2037c01f0046169c03f805d009a0f3c01b8e0f1cde38d410d820f045200cc6dc80730a6a0b9c2848637086a1eb2036c01f00460c0409d8023003e00dc02685a700fe01b4037832502f6003c63481cd18d501be2d3807f00da0c04037813b1c2501be70881cb1f5a2f145e68541034605546a6870518b501b67078e6f1c6a086c1078229006636e421b82e6809b0174011801f006e16840368087014e02d404a806f00be025c1438b7116ea013473d40979c7e38dc237801302a21b641a9861119b102562d0805f003a025202fc0b700bd021e314807f01c201cc04380970166192400e848b1b7902ce5a48b45009a38da04bc48b001e31aa036c01f0046017401b83250b42025c05380b502f601b40598649123a370a053ce73050e38d204bc3250b4201fc0708073012e05ec05380b30c92312408c8dbc814f10dc336900a812f316c7088e130306073204ac17b0129008670580211c2902560b78229012e29a42058094812f39746e189351d01021e7058e111c26072c042c38502f901ce7078e6b026e39b202ec03700ba01cc7068e5f1ca238cc0bd816f045208cc6db800f18ca14845cd4073804605dc00f405d803e008c053805d064a021a02ec037003e008c024842b0b520c840f2405b99c2035c6ac403780ba01cc011801f00b600dc1918085012e0ce405bc2870167003c62f40979cf638fc74280830db205a45e84085810a0a1c0428e31175638e40af8355012303dc1874085801e021201bc05b060202cc5b18407006e0edc49c405d80e6008c00f80b500b70c042d3813b00fe025c02e8323016e03340488bab00b50336055824d1756356404f801319c102de72b81371ca90176180813b012e0c8c02e80b7067218040078c6280e7007c011807302ee13da013c0271ab9029e0bb8e0c80e70c042d3813b00fe029c0bb8072816f36d45d58dbc814f0c0409d80979c260c8c5d58e0a812b19b42fb406d8cda298a02dce3908d236f200fc01f019a007c05b402781ae339200fc02300da03a404a8e47003e2d345a88629004e3914026c17b035605b40b781c1012e059a013c0951c8e007c0d585a71c5e013429a805b1c96086c28486370946009a02dc05b01a614847204095803e0254722817b1c5e004c0a88cdb1aa619246d98fa102da003c11481bf18c22e6c0538f94812b14cc2d3805b1c8202545d58e4881d3008c0368017003d000e0018fd281cb000c1ed40e1800608ba06cc0031291035e0018f8a8177000c4a840b38006271204fc0031549002e001800a81230a7c7d68e7c803f38240488e0f003e38441ad8011002a316c66a809f1c162bac1a786c51a9a0df47098f9503aa167c1af409f8dca000c708830306f2384c2c081cb01f206846a6894902a9007e05983d5013e007c705409f800614cc2d38bc68123024404f8e0a81670fa42218e14813f027c7088c0f14220e1423385091c25027e04a8bab1c25))) (q (q (ReplayFast.packedGroup 6 0x39c1c380b7050e3adc6078ed0816f0e1c05b40e781ca036e003824d1d1a2e5c76040d9850e3a7205bce9b181e3a8a058cdcd000e372a057c28b1c1901fe03f8ebc81230dc404840a997ea084451240a588c60d1a045c01700263472022c225008902260d48d3c80fb0dc45b1405b81663ce202ac0131a7501265d58ea517560a147094043802a33a201fc0af07fa03fc55c8131095e0c3a01dc6430a8500e606b8cec80430c1401040279d1e005c774400d80aa0912003c0390656009c81c837d001a001c17c4039807200ec0068027015e10b4819832105f2070c7c4403b804e02bc216829a8073009c2169033001a0cb417c837d000f0d4c2338006806f005c00a8ce6804f00dc013403385e6076a001c0ad0005009e0598033004e0c8c19780e8806702cc01980270646378c1978011189d00ce0138033001a00e41ce82f5001a0c742058327073a08ec0b785e902e617f4342852f037e11ec0544039804e02cc0198323007200ec1978bbc807712340194039891a3c6a019cbeb004f00e4013803303c2022a019c0270072078416c8039001a009c0f0808904760c74205839d083214c406d8685025206fc03e857b007e167a013c0390086009c0248033001a0c74205803b1c060a246e040338066010c1514033807201240218027001a0c742058233050e17a414280328093010c08640278072010c18185a501760124006805706060a1c142817507a200541a68026807708d4142803a8087078401cc0430072016c04480a51bda3cf47a1823b02de060c1928c9e814b0b64246808b9b620a2c6f840898116386a021c04303f2016e5c780388087010c61484870111010e01c8043021900e601c805b012b374c6d8828b1be200046e3405b8072016c76f8e3901620004752405b8072016c246800d015a036407b405b80723b54008805b1909022e1458ee480b7003405680d901d500e601c805b050a36f202dc039011230a407c40398072124c0fc800d00ae0f3c18180011d660054142890d00b500e601c808b090e029424685ab001a0f3c04a82851c52388c28286eb081603641f284eb19ad02561428e1c807300e4045c08b090e3c441448e2a811712340864039811600e414289291c9900e624682850071022e0c68095011502c61458f44811f023c2b98558800f0fe4003400d806e003201cc71d1c3900360068043015a00e4006818d0b56095c04ac41f084e136a02cce8b002633f201cc09501f9003601b800d0072003402c80fd001a02dc01cc0af085a0c0c0588b9b0116248c01c40b7801a016404acbe5016e025400b86d6816f02dc4968eb5001e32aa05bc017002224b46414095812a3a6a006c00d064a039c00f80b71ac20a246b740b781ce005c65440679abe005c6b9400d81ce02b400680fd1f120c8c1aa801f00ce043c00780b71875043e48f8d6e81fb03f461b8017187903f600780111ac5003600680fd06423e2412583690d06030c21381ac81fb2f8c6af400d801a034e00780d2801b30dc0068cc481f30fd46ea40f79e3e005468c40eb99f600541928ed481d33c7c0088ca081cf039c0598dc7002e003c6f18325189d039e109832301ce19d40748ea71d4208ec0b78183064a31d2074c323001e0c946508b951935039e10980e71d12003c1928f8906aa007c48f8ca281cf039c1438e9881cf084c024800f050e0c94661823717a23302070c28b003d029e18281d0810702ac17b406f84da039a031c4f10279017e0008a4680472e4c00f400b860a008a000c0830026005c000800b00be018c0378305014e2e3c07440a7815a01be009801701c201bc367408381d6000600080a70016017c34f80ad0106122c799408382f6002409d8b871e6d00060318083060a16ac00b80130002035c68540e981ae3482070cd35013e3d42053c00b0d96029c041830500c6004c06b8cce814f020c00980630b560c1400b80d50002342a041c00b00c6004c687809f0409002e00f8285014e002c02f80831c6a05ec0048b95182238f409d8e388107020c37880a68107029c005808302f62e1c3728009091603dc07080e902760c940078c9e81d3003c07440e1972a038207bc6e500123c6c09d8b951e3d020e053800b00be38d407e808301ed029e07c80eb014d03e6053800b00be0a1432240f780123cfc09d8f3c814f002c07c808797261c2a005c0b30016017c03180a70602004c07b810f02f630445c380d71a32021c68a410f81ae344207bc30101ae004c68683250221029e005805f00c6005c00980f71e2e05ec6088f1702f605bc11d80a6803b0c0c05d400b8026043c0bd801d0016122c031809f1a2a0e940438d18821f002c02f8063013e004c688400b803a0f3c02f8063021e004c00b8d0b0056002c1d28f1f0d221a5c23f848b0a123c6a053c0a71e3d043e02f80171e2d00760318013001e043c00e80d9064a30aa00ec10f0602003c009805f00c6045404f8d2b185a05ec6088d2f003a04ec089411581ae3342089c09f1a6634ac08a8d30821f004c00b806301ef03dc789410388e2007a066c239003d017e02f80b3850a007a037c2330ddd017e05980cd0d9601bc06780ad0672017a07dc0131a1d01be066806f016703ec30080fb019a02cc38540fb819a03ec08183231c620c8c07e808301c1040e06686e51e26003c1978c9481fb) (ReplayFast.packedGroup 6 0x14017802d00b204bc4be8857110e222c3c588710eba0ed40fb803984c6113406f403580de01d2019c02500ce0c1400485130606001427c850109e20e84230803308b600a40c580c908aa0cf400f847f0ba2065403782e50d3201440308687011900ce033830500120c04181850f0142026c22d833d018e182c01c402580120094259802509e213e41828033007a0b8c03380090a260c0c021826d04ca0bbc1ac85f707e6053403880350099010e012800908b60322012c033007a010c012403d85c60024181800501363e5402f807709a618e4096803c80870c14004830104e2022404c40399322011c2ad8038804b0b8c033830500120c041818005008606441368267004a1a4434b81a50192052c23f8409005a007c0768085008a25f2021c067060a01fc179800906020c0c014818f014614bc2cd8043018a03244c884ab008e10244a1812f12fa0192021c2e3003e019c18280090a260c0c112826500aa031c09180c30bea0e4c04080710f0e0fcc0a2804310850156171830500120c04289850f081213bc24f84a9029618f402a808d92fa0212044c301060609d413b861b0c3a063a043c07110f1021602d83f3028a2512040c10505c6002407880ed07b2052a019c2e3006501f604d83050606001407f866500fa11540ef8439011a01e203ecb9b1246161a03ac1a500a101b6289806900be17d2034c27504ee199202ec3050a260c0c002809b07da01dc02e803080cf007c142802080cb20c43f481611009017e13482670cc9017600282c7059201da02dc06700b635dc5c98d4e808301fc02d80170081016e6a78d7100b60a246bf405b815a00340038d750b5607840548d7a80ab09944bb404d819e027476c8e211aee0204780404381a21f2a011c305015a008a020c0031b3100fe75580011e9d008e00b802280770a1c0104039807200d601a8d7b1aea24cc6a74035820600d201ccef31dfa3ba45758d76806b3ecc2e28ef8805b00d4028402b815a02a2011c07f002a00e2010c023002e008c03f802d0056381c18480211d3d00b6021802380063a6c0008174803b0e1c1c58f4c8007000c5c780030046017a006c00100fd000e00e80ad0006027c01d801d07fa02b4003800d005a02dc7c48367014a04c2016c01d005a102c003803e805b3e241e18064801b00ec00e8003071e0cd419881770312010405b80c307fa02b4098802d021604fc21480f3014e0032020c01d0662001c032840b007f0c5c0de403b803a001c00f8f8906aa00ec026840b06a20c5c23a8ec28077007405683010006035c0038f8906aa00fc00f838f00aa017400e402d85d604c4093826f0195000e00e83fd00060a04016400380fe007401d8069000602241b48f88800701a400e803b00fe0ff4056805b018e022400180411f1101a600e8f89003a00b41fe830106aa01b400e805d00fe01a400f406d817a010406c4069803a001c1c780558816247c18b805480bb01747c440659f1223240d6402d805a000a02dc007014900ee03f801d07fa0e3c0bb833900b6001c01d405b800e016c793824d1b11016e03f805b04d632c40348f6480b701fc0078c4080ab3cb47b484691bf1007603a8065004601b400e8055050e02ba02ac05b1ee62eac7b0401d80fa007402a828701f501f603e82871b0a0544797407d80b63d841268da080db008c03a808f00da0c8c03e8085050e0152042cf331e7202fc791407d86020ce406a807d010a121c06e8c50810b003c65a407d9e66037464c406d811e008c03a8085011e008c03a8065067201f4036801f010e0e144df82851e71023e0328331016e02c42ca80e9011d007629880b706020a041b8807d0802257c00e8597068e035c05c80da811f0c0429880bb0b2a023c03e833905f608640dd81b90b82235c2ac408f8b2a14c404882fb0432235c047408586720212043c24d1b3d02160428179012d02166088d9f03ce34e2036c091064601b47ae406580ea034c0328087010a0c04070801302a2039c1438d8901de0b6c79340e786de3d02070cf77050e3cea043c087035603847d08167041a02bc79c40e19eda0a1c797408783560c040cd80e11f42059c009820d01ce06f40f780d70c02021a073c0e71b1d03860cd830101c206f400981ef01ae18045c9864481c3368c1438d8680cb0ce40328074810b3cc41438f7080cb008c0078cb7050e326201dc19b0076003c0e58085187d00ee28d81ab0336003c6218c47157600ec2a380650db20ed40f5821f043a046a069c0cd01c2016a044c0d30112004c66440899732054404440d38336034a00ec31d003a0c7c07a85ac81d30e7c7f540e785163542057c28b1c6501d60738075015d039e7648981170901162d1804480b7001c02d40a7814e3e2206dc02b0e450166299891a806f00dc02c40d981562ae203fc0e700fe03646b3830501b616ac0038d6501760122073c07f01b603646b380071aca01241828d69003204ec6b640db80fe35bc03f82871ac1036603f80d91ac60c246a640d980fe2e4c6a6407f80fe291c12680cd173902de1b68b2881630cd4061407f800e093474680b7079e036403f8ec11d3a0ff42178675016101fe00385ab003201fa06cc24d000e036476140b7800e02dc0248b9c81b3001c06c40b7860a036c09d8007016e3b0c00380d9016f02dc05a80da816f)) (q (ReplayFast.packedGroup 5 0x440598edf0092008c013c001004d004600d80b3003a019c76e801519f62bac02d80110002321200dc0b30035008e024805b039e007436c814f1dd90076015801d0326001c0118f4f00763b9a011c023005702cc0154005800a01fa015c02100563b8c00e8ed5060a093402d8015022e33ec06a8094805700840728edf0b5200aa00ec00301660072016cb8f0049006e003801a8047001c011402980063aaa002cbe5006e00060008004804b38b41428ee4800302cc01486e5004a000474d4025804200a45c98e1a800300840008ed7004200a41e78025064a009a000c0290c020002014c0ad005200b414286ea805b00a4142800300f500a60108ed8800302ac00086e50d99000601480f9005a37246d98001051237d2016c0291bc61b9436540298006374c1428700804f003c64240259db21b9476a401d803a3e241aa8ee5123e386a00ec01d03c23b7a00ec00717563b5a00dc0211dad002671482851dc1001606b850f003a009400280570afa15d40ff81d90e360b2c04180250a26006c182800500ae143c00e857d0aea07fc38d85fb00120764165806300ce0c0c1f988e7003e1424095897d0f9d0016033805b004e00740128f9503aa001404d80790a1e15d4016805f01c619940148194805b143c00e80250aea026c7ca81d7000a01e400d85130bf617d402980690a4e08243324027803a00947ca81d7000a026c03c801b060a144c181806d048600c200dc025003a15840338305060600bc00d802700ae026c01683f3087e0274038886310861d641d980930d261cc47df888309860afc3398671072208dc0608ed8805b01f401340298a5600a2013c067060a016c012801d0606143c2be857503fe1c6c0ec82cb0106007c1f9843f00e204ac3e5402586fa009a00ec067060a144c18180050a1e009407f81070212007404d802d004e0df403c82cb0486052402984cd0c7e17ec4be8086804f019c1828301003e0d4c2388026805b026c1828513060600142878f9500ee18e4269843b00ba11fc038863f12fa21e2012c067004a026c00ec07f002e077418181e300b60c04080801d102d0096019802506020c0c0028029005a06540d28410805b0094019802900d600d4033830506020014287802f003614b401e804f005a12ac2ab84090ca604bc01c403d805214b419d8025006601ac01a8067060a0c0401784a708120dd418285130a1e006c01c812f0ca618da01cc30511a625f4443888b0f1624443ae40358052019c18280090602144c1818005005e006c063818b019200d419d852d0ba200f40258687025e25f4443888b0f1621c4402875d03e20ee401c403d860a) (ReplayFast.packedGroup 3 0xb30042000400280030a3d001603380048003001c5c18009019a0002004c3110012001c5c140098166004c0008cfb1c3611c40138fb300b5000656280090052000400a800c8013000c01d8017007d00065628003000200247554001958a005c0058001001e3292006ccff0006022c676400b80fe01cc6c8400980fe00040e34007800e002c0398007007600240068040800f001c004824d00b5001e0038ac4801701fc004c067003a00240598edc8013007c004828b004900260048019001600445228d08802302d4004c0b30042006c059802319f6004476a838f0012012400e8edd0356047c01640238036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29863 : (runProg 6 (evenMask 217) (s29863,get4 s29863 0) p29863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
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
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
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
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h100 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u10 := (R u74 Z459 74)
  have u93 := (R u29 Z1466 29)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s29863 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4346,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1238 96),Z5501,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2177 74),Z6652,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3055,Z7395,Z3055,Z3055⟩⟩,⟨⟨Z354,(R Z4690 u127 127),Z354,Z354⟩,⟨(R u29 (R u21 Z1480 21) 29),(R Z5852 u127 127),(R u29 (R u21 Z1480 21) 29),(R u29 (R u21 Z1480 21) 29)⟩,⟨(R Z2344 u77 77),(R Z6803 u82 82),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7485 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 Z594 74),Z4932,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6113 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2481 112),(R Z6964 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3761,(R Z7616 u83 83),Z3761,Z3761⟩⟩,⟨⟨Z997,Z5233,Z997,Z997⟩,⟨(R u37 Z1980 37),(R (R Z6357 u82 82) u89 89),(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z2841,(R Z7118 u89 89),Z2841,Z2841⟩,Z4090⟩⟩,⟨⟨⟨Z184,Z4414,Z184,Z184⟩,⟨(R Z1330 u10 10),(R Z5565 u127 127),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2223,Z6708,Z2223,Z2223⟩,⟨Z3099,(R (R Z7416 u77 77) u83 83),Z3099,Z3099⟩⟩,⟨⟨Z391,Z4733,Z391,Z391⟩,⟨(R u32 Z1534 32),(R Z5872 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2376 112),(R Z6837 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,(R (R Z7516 u82 82) u89 89),Z3434,Z3434⟩⟩,⟨⟨(R Z697 u10 10),Z5057,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u100 Z1846 100),(R Z6234 u77 77),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6995,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3864,(R Z7696 u89 89),Z3864,Z3864⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5293,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z2024 u101 101),(R Z6392 u82 82),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u113 Z2921 113),Z7157,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4142⟩⟩,⟨⟨⟨Z282,Z4490,Z282,Z282⟩,⟨Z1405,(R Z5692 u127 127),Z1405,Z1405⟩,⟨Z2240,Z6743,Z2240,Z2240⟩,⟨Z3158,(R Z7444 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z501 74),Z4777,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1580 32),(R Z5977 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),Z6882,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3510,(R Z7537 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z769,Z5089,Z769,Z769⟩,⟨(R u100 Z1866 100),(R (R Z6298 u77 77) u83 83),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7027,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z3976,(R Z7726 u89 89),Z3976,Z3976⟩⟩,⟨⟨(R u21 Z1149 21),(R Z5389 u127 127),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2065 112),(R Z6448 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2973,(R Z7305 u77 77),Z2973,Z2973⟩,Z4206⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4626,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1431 32),Z5809,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z6783 u77 77),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3208,(R Z7469 u77 77),Z3208,Z3208⟩⟩,⟨⟨Z542,Z4898,Z542,Z542⟩,⟨(R u96 Z1643 96),(R Z6048 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2464 48),(R Z6942 u77 77),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3617,(R (R Z7585 u83 83) u89 89),Z3617,Z3617⟩⟩,⟨⟨Z894,Z5183,Z894,Z894⟩,⟨(R u37 Z1934 37),(R Z6330 u77 77),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2787,(R (R Z7084 u82 82) u89 89),Z2787,Z2787⟩,⟨Z4038,Z7781,Z4038,Z4038⟩⟩,⟨⟨(R Z1199 u83 83),Z5440,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2133,Z6556,Z2133,Z2133⟩,⟨Z3009,(R Z7330 u83 83),Z3009,Z3009⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4358,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1245 96),Z5506,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2183,Z6668,Z2183,Z2183⟩,⟨Z3066,(R (R Z7401 u77 77) u82 82),Z3066,Z3066⟩⟩,⟨⟨Z360,Z4698,Z360,Z360⟩,⟨(R u29 Z1485 29),Z5858,(R u29 Z1485 29),(R u29 Z1485 29)⟩,⟨Z2348,(R Z6809 u83 83),Z2348,Z2348⟩,⟨Z3333,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u74 Z606 74),Z4971,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u2 Z1730 2),(R Z6120 u83 83),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2485 112),(R Z6969 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3826,(R Z7627 u83 83),Z3826,Z3826⟩⟩,⟨⟨Z1005,Z5242,Z1005,Z1005⟩,⟨(R u37 Z1991 37),(R Z6363 u82 82),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z2856,(R Z7123 u89 89),Z2856,Z2856⟩,Z4102⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4438,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1360,Z5584,Z1360,Z1360⟩,⟨Z2228,(R Z6717 u82 82),Z2228,Z2228⟩,⟨Z3105,(R (R Z7420 u77 77) u83 83),Z3105,Z3105⟩⟩,⟨⟨Z405,(R Z4750 u127 127),Z405,Z405⟩,⟨(R u96 Z1558 96),Z5926,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),Z6844,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3451,(R (R Z7521 u82 82) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z724,Z5061,Z724,Z724⟩,⟨(R u100 Z1851 100),(R Z6252 u89 89),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2672,Z7000,Z2672,Z2672⟩,⟨Z3876,(R Z7701 u89 89),Z3876,Z3876⟩⟩,⟨⟨(R u21 Z1101 21),Z5304,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2028,(R Z6409 u83 83),Z2028,Z2028⟩,⟨(R u113 Z2933 113),Z7168,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4166⟩⟩,⟨⟨⟨Z289,Z4502,Z289,Z289⟩,⟨(R (R Z1410 u83 83) u89 89),Z5702,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6764 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3179,(R Z7449 u77 77),Z3179,Z3179⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4785,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1604 96),Z6012,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z6896,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3563,(R Z7551 u82 82),Z3563,Z3563⟩⟩,⟨⟨(R Z773 u77 77),(R Z5101 u127 127),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u100 Z1870 100),(R (R Z6307 u77 77) u89 89),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2763,(R Z7055 u83 83),Z2763,Z2763⟩,⟨Z3986,(R Z7732 u89 89),Z3986,Z3986⟩⟩,⟨⟨(R u21 Z1160 21),Z5418,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z6508 u89 89),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z2984,(R Z7310 u82 82),Z2984,Z2984⟩,Z4230⟩⟩,⟨⟨⟨Z334,Z4638,Z334,Z334⟩,⟨(R u96 Z1445 96),(R Z5813 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u37 Z2300 37),(R Z6788 u77 77),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3229,(R Z7473 u77 77),Z3229,Z3229⟩⟩,⟨⟨Z550,Z4904,Z550,Z550⟩,⟨(R u96 Z1647 96),Z6074,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2468 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3672,(R Z7590 u83 83),Z3672,Z3672⟩⟩,⟨⟨Z941,(R Z5189 u127 127),Z941,Z941⟩,⟨Z1963,(R Z6338 u77 77),Z1963,Z1963⟩,⟨Z2807,(R Z7090 u82 82),Z2807,Z2807⟩,⟨Z4052,Z7795,Z4052,Z4052⟩⟩,⟨⟨(R u32 Z1209 32),Z5473,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2144,Z6576,Z2144,Z2144⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7347 u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4374,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1307,(R Z5531 u127 127),Z1307,Z1307⟩,⟨Z2201,Z6680,Z2201,Z2201⟩,⟨Z3078,(R (R Z7406 u77 77) u82 82),Z3078,Z3078⟩⟩,⟨⟨Z374,Z4710,Z374,Z374⟩,⟨(R u32 (R u29 Z1520 29) 32),Z5863,(R u32 (R u29 Z1520 29) 32),(R u32 (R u29 Z1520 29) 32)⟩,⟨(R u48 Z2352 48),(R Z6815 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,(R (R Z7495 u82 82) u83 83),Z3341,Z3341⟩⟩,⟨⟨(R u29 Z628 29),(R Z5028 u127 127),(R u29 Z628 29),(R u29 Z628 29)⟩,⟨Z1765,Z6148,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R Z6986 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3830,(R Z7632 u83 83),Z3830,Z3830⟩⟩,⟨⟨Z1035,Z5280,Z1035,Z1035⟩,⟨Z2002,(R Z6368 u82 82),Z2002,Z2002⟩,⟨Z2865,Z7128,Z2865,Z2865⟩,Z4114⟩⟩,⟨⟨⟨Z261,Z4452,Z261,Z261⟩,⟨Z1373,(R Z5597 u127 127),Z1373,Z1373⟩,⟨Z2232,Z6726,Z2232,Z2232⟩,⟨(R u29 Z3121 29),(R (R Z7435 u77 77) u89 89),(R u29 Z3121 29),(R u29 Z3121 29)⟩⟩,⟨⟨(R u74 Z486 74),Z4760,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1572,Z5942,Z1572,Z1572⟩,⟨(R u112 Z2390 112),Z6851,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3456,(R Z7526 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z739,Z5067,Z739,Z739⟩,⟨(R u100 Z1856 100),Z6280,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2708 113),Z7006,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3880,(R Z7713 u89 89),Z3880,Z3880⟩⟩,⟨⟨Z1114,Z5308,Z1114,Z1114⟩,⟨(R u48 Z2038 48),(R Z6425 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,(R (R Z7296 u77 77) u89 89),Z2958,Z2958⟩,Z4178⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4590,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1414 32),(R Z5707 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2261 48),Z6772,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3184,(R Z7454 u77 77),Z3184,Z3184⟩⟩,⟨⟨Z518,Z4811,Z518,Z518⟩,⟨(R u32 Z1630 32),Z6028,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2434 112),Z6923,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3575,(R Z7560 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5137 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R Z6311 u77 77),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2775,(R (R Z7071 u77 77) u89 89),Z2775,Z2775⟩,⟨Z4002,Z7748,Z4002,Z4002⟩⟩,⟨⟨Z1167,(R Z5430 u127 127),Z1167,Z1167⟩,⟨Z2084,(R Z6520 u89 89),Z2084,Z2084⟩,⟨(R Z2993 u114 114),(R Z7318 u82 82),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4238⟩⟩,⟨⟨⟨Z341,Z4656,Z341,Z341⟩,⟨(R u96 Z1452 96),Z5832,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u37 Z2313 37),(R Z6792 u77 77),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3235,(R Z7477 u77 77),Z3235,Z3235⟩⟩,⟨⟨(R Z562 u67 67),Z4913,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1651 96),Z6088,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),(R Z6953 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3708,(R Z7595 u83 83),Z3708,Z3708⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5209,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1969,(R Z6345 u77 77),Z1969,Z1969⟩,⟨Z2823,(R (R Z7096 u83 83) u89 89),Z2823,Z2823⟩,⟨Z4062,Z7826,Z4062,Z4062⟩⟩,⟨⟨(R u32 Z1216 32),Z5479,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2162 u10 10),Z6588,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3041,(R Z7352 u89 89),Z3041,Z3041⟩,(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u10 10),Z4398,(R (R u2 Z61 2) u10 10),(R (R u2 Z61 2) u10 10)⟩,⟨Z1314,Z5561,Z1314,Z1314⟩,⟨Z2208,Z6692,Z2208,Z2208⟩,⟨Z3088,(R (R Z7410 u77 77) u82 82),Z3088,Z3088⟩⟩,⟨⟨Z379,Z4722,Z379,Z379⟩,⟨(R u32 Z1530 32),(R Z5868 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2362 48),(R Z6832 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,(R (R Z7500 u82 82) u83 83),Z3395,Z3395⟩⟩,⟨⟨(R Z692 u10 10),Z5051,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6156,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6990 u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3860,(R Z7692 u89 89),Z3860,Z3860⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5288,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z2020,(R Z6380 u82 82),Z2020,Z2020⟩,⟨Z2872,Z7136,Z2872,Z2872⟩,Z4126⟩⟩,⟨⟨⟨Z275,(R Z4466 u127 127),Z275,Z275⟩,⟨Z1378,(R Z5649 u127 127),Z1378,Z1378⟩,⟨Z2236,(R Z6735 u83 83),Z2236,Z2236⟩,⟨(R (R Z3154 u93 93) u127 127),(R (R Z7440 u77 77) u89 89),(R (R Z3154 u93 93) u127 127),(R (R Z3154 u93 93) u127 127)⟩⟩,⟨⟨(R u74 Z492 74),Z4769,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 (R u29 Z1576 29) 32),Z5956,(R u32 (R u29 Z1576 29) 32),(R u32 (R u29 Z1576 29) 32)⟩,⟨(R u48 Z2404 48),Z6870,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3463,(R Z7532 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z747,Z5071,Z747,Z747⟩,⟨(R u100 Z1860 100),(R (R Z6293 u77 77) u82 82),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2748,Z7018,Z2748,Z2748⟩,⟨Z3884,(R Z7717 u89 89),Z3884,Z3884⟩⟩,⟨⟨(R Z1145 u85 85),Z5314,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2050 48),(R Z6433 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7301 u77 77),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z4194⟩⟩,⟨⟨⟨Z308,Z4606,Z308,Z308⟩,⟨(R u32 Z1424 32),Z5796,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),Z6777,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3193,(R Z7458 u77 77),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z4875 u127 127),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1636 32),(R Z6042 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),(R (R Z6935 u77 77) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3596,(R (R Z7581 u83 83) u89 89),Z3596,Z3596⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5164 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u37 Z1927 37),(R Z6322 u77 77),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R Z2782 u114 114),(R Z7078 u77 77),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z4028,Z7760,Z4028,Z4028⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5436,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2110,(R Z6529 u89 89),Z2110,Z2110⟩,⟨(R Z2998 u114 114),(R Z7325 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4254⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4676,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u29 (R u21 Z1471 21) 29),Z5838,(R u29 (R u21 Z1471 21) 29),(R u29 (R u21 Z1471 21) 29)⟩,⟨Z2327,(R Z6797 u82 82),Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7481 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z588 u10 10),Z4921,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1655 96),Z6108,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),(R Z6958 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3741,(R Z7601 u83 83),Z3741,Z3741⟩⟩,⟨⟨Z992,Z5220,Z992,Z992⟩,⟨(R Z1974 u101 101),(R (R Z6349 u82 82) u83 83),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R Z2836 u115 115),(R Z7101 u83 83),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z4070,Z7837,Z4070,Z4070⟩⟩,⟨⟨(R u96 Z1229 96),Z5489,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2169 74),Z6632,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3050 u115 115) u127 127),Z7369,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4350,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1241 96),(R Z5502 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2180 74),Z6656,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3056,Z7397,Z3056,Z3056⟩⟩,⟨⟨Z356,(R Z4692 u127 127),Z356,Z356⟩,⟨(R u29 (R u21 Z1481 21) 29),Z5855,(R u29 (R u21 Z1481 21) 29),(R u29 (R u21 Z1481 21) 29)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6804 u82 82),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7486 u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u74 Z595 74),(R Z4936 u127 127),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6115 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2482 112),(R Z6965 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3762,(R Z7617 u83 83),Z3762,Z3762⟩⟩,⟨⟨Z999,(R Z5234 u127 127),Z999,Z999⟩,⟨(R u37 Z1988 37),(R (R Z6359 u82 82) u89 89),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2843,(R Z7119 u89 89),Z2843,Z2843⟩,Z4092⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4418 u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1333 u10 10),Z5581,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2224,Z6710,Z2224,Z2224⟩,⟨Z3101,(R (R Z7417 u77 77) u83 83),Z3101,Z3101⟩⟩,⟨⟨Z392,Z4734,Z392,Z392⟩,⟨(R u32 Z1535 32),Z5879,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2377 112),(R Z6838 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3436,(R (R Z7517 u82 82) u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u74 Z715 74),Z5058,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u100 Z1847 100),(R Z6237 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R (R (R Z2651 u36 36) u50 50) u51 51) u180 180),Z6996,(R (R (R (R Z2651 u36 36) u50 50) u51 51) u180 180),(R (R (R (R Z2651 u36 36) u50 50) u51 51) u180 180)⟩,⟨Z3873,(R Z7698 u89 89),Z3873,Z3873⟩⟩,⟨⟨Z1095,(R Z5297 u127 127),Z1095,Z1095⟩,⟨(R Z2025 u101 101),(R Z6398 u82 82),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u113 Z2924 113),Z7162,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4154⟩⟩,⟨⟨⟨Z283,Z4492,Z283,Z283⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z5697 u127 127),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2241,Z6745,Z2241,Z2241⟩,⟨Z3163,(R Z7446 u77 77),Z3163,Z3163⟩⟩,⟨⟨(R u74 Z504 74),Z4779,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1581 32),Z5992,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2409 48),Z6883,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3515,(R Z7538 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z770,Z5093,Z770,Z770⟩,⟨(R u100 Z1867 100),(R (R Z6299 u77 77) u83 83),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7028,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z3978,(R Z7728 u89 89),Z3978,Z3978⟩⟩,⟨⟨(R u21 Z1151 21),(R Z5396 u127 127),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z6494 u89 89),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z2978,(R Z7306 u77 77),Z2978,Z2978⟩,Z4218⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4628,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1432 32),(R Z5810 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z6784 u77 77),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3210,(R Z7470 u77 77),Z3210,Z3210⟩⟩,⟨⟨Z544,(R Z4900 u127 127),Z544,Z544⟩,⟨(R u96 Z1644 96),Z6062,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),(R Z6944 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3618,(R (R Z7586 u83 83) u89 89),Z3618,Z3618⟩⟩,⟨⟨(R u2 Z895 2),Z5184,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1937,(R Z6332 u77 77),Z1937,Z1937⟩,⟨Z2795,(R Z7085 u82 82),Z2795,Z2795⟩,⟨Z4042,Z7787,Z4042,Z4042⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z5442 u127 127),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2134,Z6560,Z2134,Z2134⟩,⟨Z3018,(R Z7343 u89 89),Z3018,Z3018⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4362,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1247 96),(R Z5507 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,Z6670,Z2189,Z2189⟩,⟨Z3068,(R (R Z7402 u77 77) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z365,Z4700,Z365,Z365⟩,⟨(R u29 (R u21 Z1486 21) 29),(R Z5859 u127 127),(R u29 (R u21 Z1486 21) 29),(R u29 (R u21 Z1486 21) 29)⟩,⟨(R u48 Z2349 48),(R Z6811 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R (R Z7491 u82 82) u83 83),Z3335,Z3335⟩⟩,⟨⟨Z616,Z4979,Z616,Z616⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u50 50) u162 162),Z6132,(R (R (R (R Z1733 u33 33) u36 36) u50 50) u162 162),(R (R (R (R Z1733 u33 33) u36 36) u50 50) u162 162)⟩,⟨(R u112 Z2487 112),(R Z6982 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3827,(R Z7628 u83 83),Z3827,Z3827⟩⟩,⟨⟨Z1011,Z5252,Z1011,Z1011⟩,⟨(R u37 Z1993 37),(R Z6365 u82 82),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2861,(R Z7124 u89 89),Z2861,Z2861⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4442,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,(R Z5585 u127 127),Z1362,Z1362⟩,⟨Z2229,(R Z6720 u89 89),Z2229,Z2229⟩,⟨Z3108,(R (R Z7421 u77 77) u83 83),Z3108,Z3108⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4751,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1559 96),Z5930,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),Z6846,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3452,(R Z7522 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z735,Z5064,Z735,Z735⟩,⟨(R u100 Z1852 100),Z6256,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2673 100),Z7003,(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3877,(R Z7703 u89 89),Z3877,Z3877⟩⟩,⟨⟨(R u21 Z1102 21),Z5305,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2029 u101 101),(R Z6410 u83 83),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u113 Z2936 113),Z7172,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4170⟩⟩,⟨⟨⟨Z293,Z4506,Z293,Z293⟩,⟨(R Z1411 u83 83),(R Z5704 u127 127),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2249 48),(R Z6765 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3180,(R Z7450 u77 77),Z3180,Z3180⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4800,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1606 96),Z6016,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),Z6897,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3564,(R Z7555 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R Z774 u77 77),Z5110,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u37 Z1873 37),(R (R Z6308 u77 77) u89 89),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2768,(R Z7057 u89 89),Z2768,Z2768⟩,⟨Z3990,Z7734,Z3990,Z3990⟩⟩,⟨⟨(R u21 Z1161 21),Z5423,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z6510 u89 89),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z2985,(R Z7311 u82 82),Z2985,Z2985⟩,Z4232⟩⟩,⟨⟨⟨Z335,Z4642,Z335,Z335⟩,⟨(R u96 Z1446 96),Z5814,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u37 Z2306 37),(R Z6789 u77 77),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3232,(R Z7474 u77 77),Z3232,Z3232⟩⟩,⟨⟨Z557,Z4906,Z557,Z557⟩,⟨(R u96 Z1648 96),Z6076,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2469 48),(R Z6949 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3675,(R Z7591 u83 83),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z5191 u127 127),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1966,(R Z6340 u77 77),Z1966,Z1966⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7091 u82 82),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z4054,Z7796,Z4054,Z4054⟩⟩,⟨⟨(R u32 Z1210 32),Z5476,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2158 u10 10),Z6580,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7348 u89 89),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4386,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1309,Z5551,Z1309,Z1309⟩,⟨Z2203,Z6684,Z2203,Z2203⟩,⟨Z3080,(R (R Z7407 u77 77) u82 82),Z3080,Z3080⟩⟩,⟨⟨Z375,Z4714,Z375,Z375⟩,⟨(R u32 (R u29 Z1521 29) 32),Z5864,(R u32 (R u29 Z1521 29) 32),(R u32 (R u29 Z1521 29) 32)⟩,⟨(R u48 Z2359 48),(R Z6816 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3392,(R (R Z7497 u82 82) u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u29 Z634 29),(R Z5035 u127 127),(R u29 Z634 29),(R u29 Z634 29)⟩,⟨(R (R (R (R Z1787 u3 3) u33 33) u36 36) u163 163),Z6152,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u163 163),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u163 163)⟩,⟨(R u113 Z2518 113),(R Z6987 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3831,(R Z7688 u89 89),Z3831,Z3831⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5281,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2009,(R Z6376 u82 82),Z2009,Z2009⟩,⟨Z2866,Z7130,Z2866,Z2866⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨Z262,Z4454,Z262,Z262⟩,⟨Z1374,(R Z5624 u127 127),Z1374,Z1374⟩,⟨Z2233,Z6732,Z2233,Z2233⟩,⟨Z3139,(R (R Z7437 u77 77) u89 89),Z3139,Z3139⟩⟩,⟨⟨(R u74 Z488 74),Z4763,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 (R u29 Z1573 29) 32),Z5946,(R u32 (R u29 Z1573 29) 32),(R u32 (R u29 Z1573 29) 32)⟩,⟨Z2399,Z6852,Z2399,Z2399⟩,⟨Z3458,(R Z7527 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z741,Z5068,Z741,Z741⟩,⟨(R u100 Z1857 100),Z6284,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2712 113),Z7007,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3881,(R Z7714 u89 89),Z3881,Z3881⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5309 u127 127),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2039 48),(R Z6427 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,(R Z7297 u77 77),Z2959,Z2959⟩,Z4182⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4594,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1418 32),Z5792,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2269 112),Z6773,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3189,(R Z7455 u77 77),Z3189,Z3189⟩⟩,⟨⟨Z519,(R Z4812 u127 127),Z519,Z519⟩,⟨(R u32 Z1632 32),Z6032,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2436 112),Z6930,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3589,(R Z7562 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5160,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R Z6312 u77 77),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2776,(R Z7072 u77 77),Z2776,Z2776⟩,⟨Z4014,Z7750,Z4014,Z4014⟩⟩,⟨⟨Z1173,Z5431,Z1173,Z1173⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6524 u89 89),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2994 u114 114),(R (R Z7321 u83 83) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4242⟩⟩,⟨⟨⟨Z342,Z4666,Z342,Z342⟩,⟨(R u96 Z1456 96),Z5833,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2314,(R (R Z6793 u82 82) u83 83),Z2314,Z2314⟩,⟨Z3236,(R Z7478 u77 77),Z3236,Z3236⟩⟩,⟨⟨(R Z564 u67 67),Z4916,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1652 96),Z6092,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),(R Z6954 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3710,(R Z7598 u83 83),Z3710,Z3710⟩⟩,⟨⟨Z989,Z5213,Z989,Z989⟩,⟨Z1970,(R Z6346 u77 77),Z1970,Z1970⟩,⟨Z2829,(R Z7097 u83 83),Z2829,Z2829⟩,⟨Z4064,Z7829,Z4064,Z4064⟩⟩,⟨⟨(R u32 Z1218 32),(R Z5480 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2164,Z6592,Z2164,Z2164⟩,⟨(R (R Z3046 u115 115) u127 127),Z7358,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨Z141,Z4402,Z141,Z141⟩,⟨Z1316,Z5562,Z1316,Z1316⟩,⟨Z2209,Z6696,Z2209,Z2209⟩,⟨Z3093,(R (R (R Z7412 u77 77) u83 83) u89 89),Z3093,Z3093⟩⟩,⟨⟨Z380,(R Z4726 u127 127),Z380,Z380⟩,⟨(R u32 Z1531 32),Z5869,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2363 48),(R Z6833 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3397,(R (R Z7512 u82 82) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R Z693 u10 10),(R Z5053 u127 127),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u100 Z1796 100),Z6160,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2628,(R Z6991 u89 89),Z2628,Z2628⟩,⟨Z3861,(R Z7693 u89 89),Z3861,Z3861⟩⟩,⟨⟨(R Z1040 u83 83),Z5290,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2021,(R Z6384 u82 82),Z2021,Z2021⟩,⟨Z2890,Z7140,Z2890,Z2890⟩,Z4130⟩⟩,⟨⟨⟨Z276,Z4478,Z276,Z276⟩,⟨Z1380,(R Z5652 u127 127),Z1380,Z1380⟩,⟨Z2237,(R Z6737 u89 89),Z2237,Z2237⟩,⟨(R (R Z3155 u93 93) u127 127),(R (R Z7441 u77 77) u89 89),(R (R Z3155 u93 93) u127 127),(R (R Z3155 u93 93) u127 127)⟩⟩,⟨⟨(R u74 Z495 74),Z4770,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1577 32),Z5957,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),Z6871,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3464,(R Z7533 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z748,(R Z5072 u127 127),Z748,Z748⟩,⟨(R u100 Z1863 100),(R (R Z6294 u77 77) u82 82),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2749,Z7021,Z2749,Z2749⟩,⟨Z3885,(R Z7718 u89 89),Z3885,Z3885⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5324,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u112 Z2058 112),(R Z6436 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7302 u77 77),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z4196⟩⟩,⟨⟨⟨Z309,Z4614,Z309,Z309⟩,⟨(R u32 Z1425 32),(R Z5801 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R (R Z6779 u77 77) u82 82),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3201,(R Z7459 u77 77),Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4879,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1637 32),(R Z6044 u77 77),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2460 48),(R Z6936 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3614,(R (R Z7582 u83 83) u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5167,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u37 Z1930 37),(R Z6324 u77 77),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R Z2783 u114 114),(R Z7080 u77 77),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z4030,Z7767,Z4030,Z4030⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5437,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2122,(R Z6532 u89 89),Z2122,Z2122⟩,⟨Z2999,(R Z7327 u83 83),Z2999,Z2999⟩,Z4258⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4678,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u29 (R u21 Z1474 21) 29),Z5840,(R u29 (R u21 Z1474 21) 29),(R u29 (R u21 Z1474 21) 29)⟩,⟨Z2333,(R Z6799 u82 82),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7482 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z590,Z4922,Z590,Z590⟩,⟨(R u96 Z1656 96),(R Z6110 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),(R (R Z6960 u83 83) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3758,(R Z7603 u83 83),Z3758,Z3758⟩⟩,⟨⟨Z993,(R Z5221 u127 127),Z993,Z993⟩,⟨Z1976,(R (R Z6350 u82 82) u83 83),Z1976,Z1976⟩,⟨(R (R Z2838 u115 115) u127 127),(R Z7103 u83 83),(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,⟨Z4074,Z7838,Z4074,Z4074⟩⟩,⟨⟨(R u96 Z1232 96),(R Z5493 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2170,Z6636,Z2170,Z2170⟩,⟨(R (R Z3051 u115 115) u127 127),Z7377,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1242 96),Z5503,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2181 74),Z6660,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3060,(R (R (R Z7398 u77 77) u82 82) u83 83),Z3060,Z3060⟩⟩,⟨⟨Z357,Z4694,Z357,Z357⟩,⟨(R u29 (R u21 Z1483 21) 29),(R Z5856 u127 127),(R u29 (R u21 Z1483 21) 29),(R u29 (R u21 Z1483 21) 29)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z6807 u83 83) u89 89),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3329,(R Z7487 u77 77),Z3329,Z3329⟩⟩,⟨⟨Z599,Z4953,Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6116 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2483 112),(R Z6966 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3763,(R Z7623 u83 83),Z3763,Z3763⟩⟩,⟨⟨Z1002,Z5235,Z1002,Z1002⟩,⟨(R u37 Z1989 37),(R (R Z6360 u82 82) u89 89),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2847,(R Z7121 u89 89),Z2847,Z2847⟩,Z4098⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4422,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u74 Z1349 74),Z5582,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2225,Z6712,Z2225,Z2225⟩,⟨Z3103,(R (R Z7418 u77 77) u83 83),Z3103,Z3103⟩⟩,⟨⟨Z403,Z4736,Z403,Z403⟩,⟨(R u96 Z1556 96),Z5882,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),Z6839,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3437,(R (R Z7518 u82 82) u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u74 Z716 74),Z5059,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u100 Z1848 100),(R Z6240 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R (R Z2652 u36 36) u50 50) u51 51) u180 180),Z6997,(R (R (R (R Z2652 u36 36) u50 50) u51 51) u180 180),(R (R (R (R Z2652 u36 36) u50 50) u51 51) u180 180)⟩,⟨Z3874,(R Z7699 u89 89),Z3874,Z3874⟩⟩,⟨⟨(R u21 Z1096 21),Z5298,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2026 u101 101),(R Z6400 u82 82),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u113 Z2927 113),Z7163,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4158⟩⟩,⟨⟨⟨Z287,Z4494,Z287,Z287⟩,⟨(R (R Z1408 u83 83) u89 89),Z5700,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2242,Z6746,Z2242,Z2242⟩,⟨Z3175,(R Z7447 u77 77),Z3175,Z3175⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4782,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1582 32),Z6004,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),(R Z6887 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3536,(R Z7547 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R Z771 u77 77),Z5097,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u100 Z1868 100),(R (R Z6305 u77 77) u89 89),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7030,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z3982,(R Z7729 u89 89),Z3982,Z3982⟩⟩,⟨⟨(R u21 Z1152 21),(R Z5414 u127 127),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u112 Z2070 112),(R Z6496 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2979,(R (R Z7307 u82 82) u83 83),Z2979,Z2979⟩,Z4222⟩⟩,⟨⟨⟨Z328,Z4630,Z328,Z328⟩,⟨(R u96 Z1440 96),Z5811,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R Z6786 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3222,(R Z7471 u77 77),Z3222,Z3222⟩⟩,⟨⟨Z545,Z4901,Z545,Z545⟩,⟨(R u96 Z1645 96),Z6064,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),(R Z6945 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3619,(R (R Z7587 u83 83) u89 89),Z3619,Z3619⟩⟩,⟨⟨(R u2 Z897 2),Z5185,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1950,(R Z6334 u77 77),Z1950,Z1950⟩,⟨Z2796,(R Z7086 u82 82),Z2796,Z2796⟩,⟨(R Z4046 u127 127),Z7789,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨Z1201,Z5451,Z1201,Z1201⟩,⟨Z2135,Z6564,Z2135,Z2135⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7344 u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z4366 u127 127),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u29 Z1255 29),(R Z5508 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2192,Z6672,Z2192,Z2192⟩,⟨Z3075,(R (R Z7404 u77 77) u82 82),Z3075,Z3075⟩⟩,⟨⟨Z366,Z4702,Z366,Z366⟩,⟨(R u29 Z1489 29),Z5860,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u48 Z2350 48),(R Z6812 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R (R Z7492 u82 82) u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u29 Z621 29),Z4985,(R u29 Z621 29),(R u29 Z621 29)⟩,⟨(R u100 Z1749 100),Z6136,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2515 113),(R Z6983 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3828,(R Z7629 u83 83),Z3828,Z3828⟩⟩,⟨⟨Z1014,Z5253,Z1014,Z1014⟩,⟨Z1996,(R Z6366 u82 82),Z1996,Z1996⟩,⟨Z2862,(R Z7126 u89 89),Z2862,Z2862⟩,Z4106⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z4446,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1364,(R Z5586 u127 127),Z1364,Z1364⟩,⟨Z2230,Z6722,Z2230,Z2230⟩,⟨(R u29 Z3109 29),(R (R Z7422 u77 77) u83 83),(R u29 Z3109 29),(R u29 Z3109 29)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4753,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1560 96),Z5934,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),Z6849,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3454,(R Z7524 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z736,Z5065,Z736,Z736⟩,⟨(R u100 Z1853 100),Z6272,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2674 100),Z7004,(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3878,(R Z7704 u89 89),Z3878,Z3878⟩⟩,⟨⟨(R u21 Z1104 21),(R Z5306 u127 127),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2030,(R Z6412 u83 83),Z2030,Z2030⟩,⟨(R Z2942 u89 89),(R (R Z7293 u77 77) u82 82),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4172⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4510 u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5705,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2254 48),(R Z6766 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R Z7451 u77 77),Z3181,Z3181⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4804,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1628 32),Z6020,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R Z6918 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3566,(R Z7558 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z775,Z5122,Z775,Z775⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R Z6309 u77 77),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨Z2770,(R (R Z7068 u77 77) u82 82),Z2770,Z2770⟩,⟨Z3994,Z7737,Z3994,Z3994⟩⟩,⟨⟨(R u21 Z1163 21),Z5427,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2076 112),(R Z6512 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,(R Z7313 u82 82),Z2988,Z2988⟩,Z4234⟩⟩,⟨⟨⟨Z336,(R Z4646 u127 127),Z336,Z336⟩,⟨(R u96 Z1450 96),(R Z5815 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u37 Z2310 37),(R Z6790 u77 77),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3233,(R Z7475 u77 77),Z3233,Z3233⟩⟩,⟨⟨(R Z559 u67 67),Z4907,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1649 96),Z6083,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),(R Z6950 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3680,(R Z7592 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z5192 u127 127),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1967,(R Z6342 u77 77),Z1967,Z1967⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7093 u82 82),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4056,Z7822,Z4056,Z4056⟩⟩,⟨⟨(R u32 Z1212 32),Z5477,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2159 u10 10),Z6584,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3029,(R Z7349 u89 89),Z3029,Z3029⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4390,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1311,Z5555,Z1311,Z1311⟩,⟨Z2204,Z6686,Z2204,Z2204⟩,⟨Z3086,(R (R Z7408 u77 77) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z377,(R Z4718 u127 127),Z377,Z377⟩,⟨(R u32 (R u29 Z1522 29) 32),(R Z5865 u127 127),(R u32 (R u29 Z1522 29) 32),(R u32 (R u29 Z1522 29) 32)⟩,⟨(R u48 Z2360 48),(R Z6829 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3393,(R (R Z7498 u82 82) u83 83),Z3393,Z3393⟩⟩,⟨⟨Z671,Z5036,Z671,Z671⟩,⟨(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51) u163 163),Z6153,(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51) u163 163),(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51) u163 163)⟩,⟨(R u113 Z2519 113),(R Z6988 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3832,(R Z7690 u89 89),Z3832,Z3832⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5283,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2010,(R Z6377 u82 82),Z2010,Z2010⟩,⟨Z2867,Z7132,Z2867,Z2867⟩,Z4122⟩⟩,⟨⟨⟨Z263,Z4458,Z263,Z263⟩,⟨Z1375,Z5643,Z1375,Z1375⟩,⟨Z2234,(R Z6733 u77 77),Z2234,Z2234⟩,⟨(R Z3152 u127 127),(R (R Z7438 u77 77) u89 89),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4767 u127 127),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 (R u29 Z1574 29) 32),Z5950,(R u32 (R u29 Z1574 29) 32),(R u32 (R u29 Z1574 29) 32)⟩,⟨Z2401,Z6865,Z2401,Z2401⟩,⟨Z3460,(R Z7529 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z742,Z5069,Z742,Z742⟩,⟨(R u100 Z1858 100),Z6288,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2718 113),Z7016,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3882,(R Z7715 u89 89),Z3882,Z3882⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5310,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2044 48),(R Z6428 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2962,(R Z7298 u77 77),Z2962,Z2962⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4602,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1419 32),Z5794,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z6775,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3190,(R Z7456 u77 77),Z3190,Z3190⟩⟩,⟨⟨Z522,Z4818,Z522,Z522⟩,⟨(R u32 Z1633 32),Z6040,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2456 48),(R (R Z6932 u77 77) u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3591,(R (R Z7578 u83 83) u89 89),Z3591,Z3591⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5161,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,(R Z6314 u77 77),Z1924,Z1924⟩,⟨Z2780,(R Z7075 u77 77),Z2780,Z2780⟩,⟨Z4018,Z7753,Z4018,Z4018⟩⟩,⟨⟨Z1184,Z5434,Z1184,Z1184⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6525 u89 89),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2996 u114 114),(R Z7322 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4246⟩⟩,⟨⟨⟨Z346,(R Z4670 u127 127),Z346,Z346⟩,⟨(R u96 Z1457 96),(R Z5836 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u37 Z2315 37),(R (R Z6795 u82 82) u89 89),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3264,(R Z7479 u77 77),Z3264,Z3264⟩⟩,⟨⟨Z574,Z4919,Z574,Z574⟩,⟨(R u96 Z1653 96),Z6096,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),(R Z6955 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3719,(R Z7599 u83 83),Z3719,Z3719⟩⟩,⟨⟨Z990,Z5217,Z990,Z990⟩,⟨(R Z1971 u101 101),(R Z6347 u77 77),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2834 u115 115) u127 127),(R Z7098 u83 83),(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,⟨Z4066,Z7835,Z4066,Z4066⟩⟩,⟨⟨(R u32 Z1219 32),Z5484,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u74 Z2166 74),Z6596,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3047 u115 115) u127 127),Z7361,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4406,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1322,Z5563,Z1322,Z1322⟩,⟨Z2212,Z6697,Z2212,Z2212⟩,⟨Z3094,(R (R Z7413 u77 77) u83 83),Z3094,Z3094⟩⟩,⟨⟨Z382,(R Z4730 u127 127),Z382,Z382⟩,⟨(R u32 Z1532 32),(R Z5870 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),(R Z6834 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3432,(R (R Z7513 u82 82) u89 89),Z3432,Z3432⟩⟩,⟨⟨(R Z694 u10 10),Z5054,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6164,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2646,Z6992,Z2646,Z2646⟩,⟨Z3862,(R Z7694 u89 89),Z3862,Z3862⟩⟩,⟨⟨(R Z1041 u82 82),(R Z5291 u127 127),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2022,(R Z6386 u82 82),Z2022,Z2022⟩,⟨Z2891,Z7143,Z2891,Z2891⟩,Z4134⟩⟩,⟨⟨⟨Z277,Z4482,Z277,Z277⟩,⟨Z1385,(R Z5679 u127 127),Z1385,Z1385⟩,⟨Z2238,Z6738,Z2238,Z2238⟩,⟨(R Z3156 u93 93),(R (R Z7442 u77 77) u89 89),(R Z3156 u93 93),(R Z3156 u93 93)⟩⟩,⟨⟨(R u74 Z497 74),Z4771,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1578 32),(R Z5970 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2406 48),Z6872,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3465,(R Z7534 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z749,Z5083,Z749,Z749⟩,⟨(R u100 Z1864 100),(R (R Z6296 u77 77) u82 82),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2750,Z7022,Z2750,Z2750⟩,⟨Z3886,(R Z7719 u89 89),Z3886,Z3886⟩⟩,⟨⟨(R Z1147 u82 82),Z5332,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z6437 u83 83),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7303 u77 77),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z4198⟩⟩,⟨⟨⟨Z310,(R Z4618 u127 127),Z310,Z310⟩,⟨(R u32 Z1426 32),Z5807,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),(R (R Z6780 u77 77) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3205,(R Z7460 u77 77),Z3205,Z3205⟩⟩,⟨⟨Z539,(R Z4882 u127 127),Z539,Z539⟩,⟨(R u32 Z1639 32),(R Z6045 u82 82),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2461 48),(R Z6939 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3615,(R (R Z7583 u83 83) u89 89),Z3615,Z3615⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5172,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u37 Z1931 37),(R Z6326 u77 77),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R Z2785 u114 114),(R Z7081 u77 77),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z4032,Z7778,Z4032,Z4032⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5438,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2130,Z6544,Z2130,Z2130⟩,⟨Z3005,(R Z7328 u83 83),Z3005,Z3005⟩,Z4262⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4682,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u29 Z1476 29),(R Z5846 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2342 u101 101),(R Z6800 u82 82),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7483 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z591 u10 10),Z4923,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1657 96),(R Z6111 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),(R Z6961 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3759,(R Z7613 u83 83),Z3759,Z3759⟩⟩,⟨⟨Z995,Z5227,Z995,Z995⟩,⟨Z1977,(R (R Z6351 u82 82) u83 83),Z1977,Z1977⟩,⟨(R (R Z2839 u115 115) u127 127),(R Z7104 u83 83),(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,⟨Z4086,Z7847,Z4086,Z4086⟩⟩,⟨⟨(R u96 Z1235 96),(R Z5498 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2171 74),Z6640,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3052,Z7391,Z3052,Z3052⟩,Z4338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4354,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1244 96),(R Z5505 u127 127),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2182 74),Z6664,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3061,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3061,Z3061⟩⟩,⟨⟨Z359,Z4696,Z359,Z359⟩,⟨(R u29 (R u21 Z1484 21) 29),Z5857,(R u29 (R u21 Z1484 21) 29),(R u29 (R u21 Z1484 21) 29)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6808 u83 83),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3331,(R Z7488 u77 77),Z3331,Z3331⟩⟩,⟨⟨(R u74 Z605 74),(R Z4965 u127 127),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1712,(R Z6119 u83 83),Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R Z6967 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3764,(R Z7625 u83 83),Z3764,Z3764⟩⟩,⟨⟨Z1004,Z5241,Z1004,Z1004⟩,⟨(R u37 Z1990 37),(R Z6361 u82 82),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2852,(R Z7122 u89 89),Z2852,Z2852⟩,Z4100⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4434,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z5583 u127 127),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2226,Z6713,Z2226,Z2226⟩,⟨Z3104,(R (R Z7419 u77 77) u83 83),Z3104,Z3104⟩⟩,⟨⟨Z404,Z4737,Z404,Z404⟩,⟨(R u96 Z1557 96),(R Z5895 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),Z6841,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3439,(R (R Z7520 u82 82) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R Z721 u77 77),Z5060,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u100 Z1850 100),(R Z6244 u83 83),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2671 100),Z6998,(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3875,(R Z7700 u89 89),Z3875,Z3875⟩⟩,⟨⟨(R u21 Z1099 21),Z5303,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2027 u101 101),(R (R Z6408 u83 83) u89 89),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u113 Z2930 113),Z7167,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4162⟩⟩,⟨⟨⟨Z288,Z4498,Z288,Z288⟩,⟨(R Z1409 u89 89),(R Z5701 u127 127),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2243 48),Z6747,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3176,(R Z7448 u77 77),Z3176,Z3176⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4783 u127 127),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1603 96),Z6005,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R Z6888 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3540,(R Z7549 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R Z772 u77 77),Z5100,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u100 Z1869 100),(R (R Z6306 u77 77) u89 89),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7032,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z3984,(R Z7731 u89 89),Z3984,Z3984⟩⟩,⟨⟨(R u21 Z1159 21),(R Z5417 u127 127),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2071 112),(R Z6506 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2982,(R (R Z7309 u82 82) u89 89),Z2982,Z2982⟩,Z4226⟩⟩,⟨⟨⟨Z329,Z4634,Z329,Z329⟩,⟨(R u96 Z1444 96),Z5812,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R Z6787 u77 77),Z2295,Z2295⟩,⟨Z3228,(R Z7472 u77 77),Z3228,Z3228⟩⟩,⟨⟨Z548,(R Z4903 u127 127),Z548,Z548⟩,⟨(R u96 Z1646 96),Z6068,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2467 48),(R (R Z6946 u82 82) u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3620,(R Z7588 u83 83),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z5186 u127 127),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1962,(R Z6336 u77 77),Z1962,Z1962⟩,⟨Z2797,(R Z7088 u82 82),Z2797,Z2797⟩,⟨Z4050,Z7792,Z4050,Z4050⟩⟩,⟨⟨(R u32 Z1206 32),(R Z5453 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2136,Z6568,Z2136,Z2136⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7346 u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4370,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5528,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2193,Z6676,Z2193,Z2193⟩,⟨Z3077,(R (R Z7405 u77 77) u82 82),Z3077,Z3077⟩⟩,⟨⟨Z372,(R Z4706 u127 127),Z372,Z372⟩,⟨Z1519,(R Z5862 u127 127),Z1519,Z1519⟩,⟨(R u48 Z2351 48),(R Z6814 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R (R Z7494 u82 82) u83 83),Z3339,Z3339⟩⟩,⟨⟨Z622,(R Z5001 u127 127),Z622,Z622⟩,⟨(R (R Z1763 u66 66) u114 114),Z6144,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u113 Z2516 113),(R Z6985 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3829,(R Z7630 u83 83),Z3829,Z3829⟩⟩,⟨⟨Z1015,(R Z5257 u127 127),Z1015,Z1015⟩,⟨Z1997,(R Z6367 u82 82),Z1997,Z1997⟩,⟨Z2864,(R Z7127 u89 89),Z2864,Z2864⟩,Z4110⟩⟩,⟨⟨⟨Z247,Z4450,Z247,Z247⟩,⟨Z1369,Z5592,Z1369,Z1369⟩,⟨Z2231,Z6724,Z2231,Z2231⟩,⟨(R u29 Z3115 29),(R (R Z7434 u77 77) u89 89),(R u29 Z3115 29),(R u29 Z3115 29)⟩⟩,⟨⟨(R u65 Z447 65),Z4754,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1561 96),Z5938,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2389 112),Z6850,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3455,(R Z7525 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z737,Z5066,Z737,Z737⟩,⟨(R u100 Z1854 100),Z6276,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7005,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3879,(R Z7712 u89 89),Z3879,Z3879⟩⟩,⟨⟨(R u21 Z1105 21),Z5307,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2032 48),(R Z6416 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,(R (R Z7294 u77 77) u83 83),Z2946,Z2946⟩,Z4174⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4512 u127 127),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1413,(R Z5706 u127 127),Z1413,Z1413⟩,⟨(R u48 Z2255 48),(R Z6768 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3182,(R Z7452 u77 77),Z3182,Z3182⟩⟩,⟨⟨Z512,Z4808,Z512,Z512⟩,⟨(R u32 Z1629 32),Z6026,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R Z6921 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3572,(R Z7559 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z777,Z5133,Z777,Z777⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R Z6310 u77 77),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2774,(R (R Z7069 u77 77) u83 83),Z2774,Z2774⟩,⟨Z3998,Z7740,Z3998,Z3998⟩⟩,⟨⟨(R u21 Z1164 21),Z5429,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2083,(R Z6516 u89 89),Z2083,Z2083⟩,⟨Z2991,(R Z7316 u82 82),Z2991,Z2991⟩,Z4236⟩⟩,⟨⟨⟨Z340,Z4654,Z340,Z340⟩,⟨(R u96 Z1451 96),(R Z5816 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u37 Z2312 37),(R Z6791 u77 77),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3234,(R Z7476 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R Z560 u67 67),Z4912,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1650 96),Z6084,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),(R Z6952 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3707,(R Z7593 u83 83),Z3707,Z3707⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5203,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1968,(R Z6344 u77 77),Z1968,Z1968⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7094 u82 82),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4058,Z7824,Z4058,Z4058⟩⟩,⟨⟨(R u32 Z1215 32),Z5478,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2160 u10 10),Z6586,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z3035,(R Z7351 u89 89),Z3035,Z3035⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4392,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1312,(R Z5558 u127 127),Z1312,Z1312⟩,⟨Z2205,Z6688,Z2205,Z2205⟩,⟨Z3087,(R (R Z7409 u77 77) u82 82),Z3087,Z3087⟩⟩,⟨⟨Z378,(R Z4720 u127 127),Z378,Z378⟩,⟨(R u32 (R u29 Z1523 29) 32),Z5866,(R u32 (R u29 Z1523 29) 32),(R u32 (R u29 Z1523 29) 32)⟩,⟨(R u48 Z2361 48),(R Z6830 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,(R (R Z7499 u82 82) u83 83),Z3394,Z3394⟩⟩,⟨⟨Z680,(R Z5050 u127 127),Z680,Z680⟩,⟨(R (R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51) u163 163),Z6155,(R (R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51) u163 163),(R (R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51) u163 163)⟩,⟨(R u113 Z2520 113),(R Z6989 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3859,(R Z7691 u89 89),Z3859,Z3859⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5287,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z2013,(R Z6378 u82 82),Z2013,Z2013⟩,⟨Z2869,Z7133,Z2869,Z2869⟩,Z4124⟩⟩,⟨⟨⟨Z267,Z4462,Z267,Z267⟩,⟨Z1376,Z5645,Z1376,Z1376⟩,⟨Z2235,(R Z6734 u82 82),Z2235,Z2235⟩,⟨(R (R Z3153 u93 93) u127 127),(R (R Z7439 u77 77) u89 89),(R (R Z3153 u93 93) u127 127),(R (R Z3153 u93 93) u127 127)⟩⟩,⟨⟨(R u74 Z491 74),Z4768,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 (R u29 Z1575 29) 32),Z5951,(R u32 (R u29 Z1575 29) 32),(R u32 (R u29 Z1575 29) 32)⟩,⟨(R u48 Z2402 48),Z6868,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3462,(R Z7530 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z743,Z5070,Z743,Z743⟩,⟨(R u100 Z1859 100),Z6292,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2734,Z7017,Z2734,Z2734⟩,⟨Z3883,(R Z7716 u89 89),Z3883,Z3883⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z5312 u127 127),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2045 48),(R Z6432 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,(R Z7300 u77 77),Z2965,Z2965⟩,Z4190⟩⟩,⟨⟨⟨Z300,Z4604,Z300,Z300⟩,⟨(R u32 Z1420 32),(R Z5795 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),Z6776,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3191,(R Z7457 u77 77),Z3191,Z3191⟩⟩,⟨⟨Z531,(R Z4848 u127 127),Z531,Z531⟩,⟨(R u32 Z1634 32),(R Z6041 u77 77),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2457 48),(R (R Z6933 u77 77) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3595,(R (R Z7579 u83 83) u89 89),Z3595,Z3595⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5163,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u37 Z1925 37),(R Z6316 u77 77),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R Z2781 u114 114),(R Z7077 u77 77),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z4026,Z7755,Z4026,Z4026⟩⟩,⟨⟨Z1194,Z5435,Z1194,Z1194⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6528 u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2997 u114 114),(R Z7323 u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4674,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1458 96),(R Z5837 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2318,(R Z6796 u82 82),Z2318,Z2318⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7480 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4920 u127 127),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1654 96),Z6100,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),(R Z6956 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3733,(R Z7600 u83 83),Z3733,Z3733⟩⟩,⟨⟨Z991,Z5218,Z991,Z991⟩,⟨(R Z1972 u101 101),(R Z6348 u77 77),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2835 u115 115) u127 127),(R Z7100 u83 83),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,⟨Z4068,Z7836,Z4068,Z4068⟩⟩,⟨⟨(R u32 Z1221 32),(R Z5487 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2167,Z6600,Z2167,Z2167⟩,⟨(R Z3049 u115 115),Z7368,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨Z158,Z4410,Z158,Z158⟩,⟨Z1325,Z5564,Z1325,Z1325⟩,⟨Z2217,Z6700,Z2217,Z2217⟩,⟨Z3098,(R (R Z7414 u77 77) u83 83),Z3098,Z3098⟩⟩,⟨⟨Z385,(R Z4732 u127 127),Z385,Z385⟩,⟨(R u32 Z1533 32),(R Z5871 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2375 112),(R Z6835 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,(R (R Z7515 u82 82) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z695,(R Z5056 u127 127),Z695,Z695⟩,⟨(R u100 Z1845 100),Z6168,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R (R Z2649 u36 36) u50 50) u51 51) u180 180),Z6994,(R (R (R (R Z2649 u36 36) u50 50) u51 51) u180 180),(R (R (R (R Z2649 u36 36) u50 50) u51 51) u180 180)⟩,⟨Z3863,(R Z7695 u89 89),Z3863,Z3863⟩⟩,⟨⟨(R u29 (R u21 Z1044 21) 29),Z5292,(R u29 (R u21 Z1044 21) 29),(R u29 (R u21 Z1044 21) 29)⟩,⟨Z2023,(R Z6388 u82 82),Z2023,Z2023⟩,⟨Z2892,Z7154,Z2892,Z2892⟩,Z4138⟩⟩,⟨⟨⟨Z281,Z4486,Z281,Z281⟩,⟨Z1396,(R Z5686 u127 127),Z1396,Z1396⟩,⟨Z2239,Z6739,Z2239,Z2239⟩,⟨(R (R Z3157 u93 93) u127 127),(R (R Z7443 u77 77) u89 89),(R (R Z3157 u93 93) u127 127),(R (R Z3157 u93 93) u127 127)⟩⟩,⟨⟨(R u74 Z498 74),Z4775,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1579 32),(R Z5973 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),Z6878,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3467,(R Z7535 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z768,(R Z5087 u127 127),Z768,Z768⟩,⟨(R u100 Z1865 100),(R (R Z6297 u77 77) u83 83),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2754,Z7025,Z2754,Z2754⟩,⟨Z3974,(R Z7721 u89 89),Z3974,Z3974⟩⟩,⟨⟨Z1148,(R Z5362 u127 127),Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R Z6444 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7304 u77 77),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z4202⟩⟩,⟨⟨⟨Z320,(R Z4620 u127 127),Z320,Z320⟩,⟨(R u32 Z1430 32),Z5808,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),(R (R Z6782 u77 77) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3207,(R Z7468 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z541,Z4883,Z541,Z541⟩,⟨(R u32 Z1642 32),(R Z6046 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2462 48),(R Z6941 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3616,(R (R Z7584 u83 83) u89 89),Z3616,Z3616⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5173,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u37 Z1932 37),(R Z6328 u77 77),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R Z2786 u114 114),(R (R Z7082 u82 82) u83 83),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z4034,Z7780,Z4034,Z4034⟩⟩,⟨⟨(R Z1198 u85 85),Z5439,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2131,Z6552,Z2131,Z2131⟩,⟨Z3006,(R Z7329 u83 83),Z3006,Z3006⟩,Z4266⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4686,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u29 (R u21 Z1477 21) 29),(R Z5849 u127 127),(R u29 (R u21 Z1477 21) 29),(R u29 (R u21 Z1477 21) 29)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z6802 u82 82),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7484 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 Z593 74),Z4924,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1658 96),(R Z6112 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),(R Z6962 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3760,(R Z7614 u83 83),Z3760,Z3760⟩⟩,⟨⟨Z996,Z5231,Z996,Z996⟩,⟨(R u37 Z1978 37),(R (R Z6352 u82 82) u83 83),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2840,(R Z7106 u83 83),Z2840,Z2840⟩,Z4088⟩,⟨⟨(R u96 Z1236 96),Z5499,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2172 74),Z6648,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3054,Z7393,Z3054,Z3054⟩,Z4342⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29863 ok29863)
