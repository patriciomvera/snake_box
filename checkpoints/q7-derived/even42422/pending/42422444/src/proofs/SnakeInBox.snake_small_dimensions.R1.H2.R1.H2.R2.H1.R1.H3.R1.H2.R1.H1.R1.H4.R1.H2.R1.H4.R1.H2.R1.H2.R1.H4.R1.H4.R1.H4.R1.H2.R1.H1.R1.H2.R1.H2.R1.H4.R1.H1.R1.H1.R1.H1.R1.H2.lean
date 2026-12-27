import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s21852 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 6641602572536254922782) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424645268) (lf 7305586271203111387150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 1107993268392067114) (lf 5973401673) (lf 5973401673)) (lf 3293463)) (node (node (lf 26939175854093) (lf 9371756731943835041836) (lf 26939175854093) (lf 26939175854093)) (node (lf 8523341871) (lf 882786895388819476) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 9224317903835385970762) (lf 6376054863) (lf 6376054863)) (lf 3293509)) (node (node (lf 32437673631771) (lf 1098966829697499156) (lf 32437673631771) (lf 32437673631771)) (node (lf 1663051) (lf 9002902903167637831702) (lf 1663051) (lf 1663051)) (lf 17114456239) (lf 3375485)) (node (node (lf 828759099802157192) (lf 9002902895471056437256) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16174948557) (lf 90163309264932) (lf 16174948557) (lf 16174948557)) (lf 140204713140443) (lf 7379409281792660979736))) (node (node (node (lf 40134926082057) (lf 8043600158137004769310) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639543) (lf 1098956382188912654) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 1126015363751493674) (lf 16711885001) (lf 16711885001)) (lf 3473695)) (node (node (lf 14161207443) (lf 7822320306140008218676) (lf 14161207443) (lf 14161207443)) (node (lf 1564857) (lf 7453376399873705295892) (lf 1564857) (lf 1564857)) (lf 778333) (lf 3162451)) (node (node (lf 85837127663781805736280084) (lf 108862456250394) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912724082885) (lf 108856349081626) (lf 114912724082885) (lf 114912724082885)) (lf 2056439) (lf 6346364587667236257808)) (node (node (lf 130303739076749) (lf 675616912738271244) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 9002902910864219226148) (lf 1744981) (lf 1744981)) (lf 139105067180221) (lf 6198817663272125448220))) (node (node (node (lf 352271) (lf 8855364983772758523934) (lf 352271) (lf 352271)) (node (lf 67624193450011) (lf 8707754993589701623822) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003542139083) (lf 1126010965704917042) (lf 138003542139083) (lf 138003542139083)) (lf 3457325)) (node (node (lf 7822230220957683957892) (lf 725156514947497992) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 178126521466949) (lf 82466727739414) (lf 178126521466949) (lf 178126521466949)) (lf 1777873) (lf 3318163)) (node (node (lf 999903581619609750) (lf 108862456250410) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 52232104534031) (lf 107756703334426) (lf 52232104534031) (lf 52232104534031)) (lf 139104664330421) (lf 8855148803294062952464)) (node (node (lf 7583703087) (lf 945832893064986636) (lf 7583703087) (lf 7583703087)) (node (lf 9003002018649834406036) (lf 115454224252966) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816703) (lf 8043537106642709839900))) (node (node (node (lf 918828892453707908) (lf 7379517376979811090472) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8389107765) (lf 945837291111399444) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 8707773038774536716358) (lf 6241820701) (lf 6241820701)) (lf 3522871)) (node (node (lf 819742003801809042) (lf 88520081686540) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 44535120453701) (lf 1107967979624382486) (lf 44535120453701) (lf 44535120453701)) (lf 68727060930637) (lf 3178869)) (node (node (lf 160532187676709) (lf 891787497707880456) (lf 160532187676709) (lf 160532187676709)) (node (lf 8191291231262545068174) (lf 945866977925742618) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2039929) (lf 8043618164838932889616)) (node (node (lf 31339638579221) (lf 7748524300655548481548) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 1098993765584617510) (lf 119311441748167) (lf 119311441748167)) (lf 3482023) (lf 8855274910680699322396)))) (node (node (node (node (lf 11074084997) (lf 6641611579735509680158) (lf 11074084997) (lf 11074084997)) (node (lf 30239992635415) (lf 78068144357390) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 1062958370958917674) (lf 8120901717) (lf 8120901717)) (lf 3473689)) (node (node (lf 82208726765350394861289480) (lf 7896107278036934131756) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 17114325175) (lf 1098959680723828756) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 9224471030620763357266) (lf 6375989279) (lf 6375989279)) (lf 3424585)) (node (node (lf 50031738724379) (lf 88520752709654) (lf 50031738724379) (lf 50031738724379)) (node (lf 120410416455883) (lf 9002920917566147346454) (lf 120410416455883) (lf 120410416455883)) (lf 17047339182) (lf 3473789)) (node (node (lf 24741897609229) (lf 9224317867551502254088) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948497) (lf 945846087204552740) (lf 16174948497) (lf 16174948497)) (lf 2072701) (lf 9297870665461944008728))) (node (node (node (lf 110512261177481) (lf 7527109338470707314718) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639513) (lf 891790796242894862) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 945863679390810162) (lf 1794139) (lf 1794139)) (lf 3227941)) (node (node (lf 46731190542357) (lf 8043681238323460374586) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548473) (lf 9076689878363098628116) (lf 1548473) (lf 1548473)) (lf 778273) (lf 3293523)) (node (node (lf 17044242358287) (lf 115459526115354) (lf 17044242358287) (lf 17044242358287)) (node (lf 130305886871749) (lf 134148203528218) (lf 130305886871749) (lf 130305886871749)) (lf 2007157) (lf 6715317483540607893520)) (node (node (lf 1062952877965025420) (lf 882782497342177292) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 64327135043605) (lf 9002920925262728740900) (lf 64327135043605) (lf 64327135043605)) (lf 139104127525053) (lf 6862900449926877265948))) (node (node (node (lf 614443) (lf 8043744273325080887326) (lf 614443) (lf 614443)) (node (lf 67623924883483) (lf 7748542316153569624078) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956933029675210) (lf 7453376426261984362564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211569)) (node (node (lf 47830836387863) (lf 738678858701897736) (lf 47830836387863) (lf 47830836387863)) (node (lf 112163609419908) (lf 1062931982679490582) (lf 112163609419908) (lf 112163609419908)) (lf 974919) (lf 3473761)) (node (node (lf 270367) (lf 137449758998570) (lf 270367) (lf 270367)) (node (lf 114912858300559) (lf 134148203626522) (lf 114912858300559) (lf 114912858300559)) (lf 69827109511255) (lf 6641602564839673528336)) (node (node (lf 7583703057) (lf 882782497342308364) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 1062957271447273510) (lf 1761367) (lf 1761367)) (lf 9445881521099733975230) (lf 7379481341585722294300))) (node (node (node (lf 43432789811215) (lf 7600842279266732589100) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058221) (lf 738671705299648532) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 8707809067571555745862) (lf 14832853205) (lf 14832853205)) (lf 3350935)) (node (node (lf 1253401) (lf 891801246301208588) (lf 1253401) (lf 1253401)) (node (lf 12101460473106039078920) (lf 909809593067323414) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1639378441399271468) (lf 3252619)) (node (node (lf 94569275629700) (lf 7453223270889304653832) (lf 94569275629700) (lf 94569275629700)) (node (lf 7583965263) (lf 1126010965704917018) (lf 7583965263) (lf 7583965263)) (lf 16712130805) (lf 7896107262643771342864)) (node (node (lf 64324987412501) (lf 9224263826554996965388) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609976631495) (lf 108856349179946) (lf 122609976631495) (lf 122609976631495)) (lf 3178761) (lf 8043681221830785957916)))) (node (node (node (node (lf 13221601413) (lf 8855220868584682405918) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407855638) (lf 1098956382188814350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 945866977925742634) (lf 8120901657) (lf 8120901657)) (lf 3391773)) (node (node (lf 82209907429036952849055752) (lf 8043708252224643252268) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 516153) (lf 909808493555761172) (lf 516153) (lf 516153)) (lf 17114587355) (lf 3162443)) (node (node (lf 6107389979) (lf 1125988427595989014) (lf 6107389979) (lf 6107389979)) (node (lf 14631420107) (lf 90162772344858) (lf 14631420107) (lf 14631420107)) (lf 1657395039200477232) (lf 3383707)) (node (node (lf 59926403915789) (lf 7453124193896525578252) (lf 59926403915789) (lf 59926403915789)) (node (lf 185823237144659) (lf 909817289648783396) (lf 185823237144659) (lf 185823237144659)) (lf 68727732019261) (lf 7822194189957278826520))) (node (node (node (lf 900812294115631236) (lf 8043618172535514284062) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416622761) (lf 1107963581577904142) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 945864778902454322) (lf 67626072694859) (lf 67626072694859)) (lf 3162407)) (node (node (lf 1243039680132513813) (lf 8043744288718243676218) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1515681) (lf 9002920916466635718676) (lf 1515681) (lf 1515681)) (lf 106390194915959185433296928) (lf 3539285)) (node (node (lf 52228882915343) (lf 135250735710234) (lf 52228882915343) (lf 52228882915343)) (node (lf 130306155323589) (lf 107756703268890) (lf 130306155323589) (lf 130306155323589)) (lf 1675407238955171892) (lf 8043483056850111528976)) (node (node (lf 26941189349391) (lf 1098955282677186572) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470319301) (lf 108856349114406) (lf 134704470319301) (lf 134704470319301)) (lf 9445872513899808129212) (lf 7822131141761518780444))) (node (node (node (lf 24740957921293) (lf 9371927861033094037534) (lf 24740957921293) (lf 24740957921293)) (node (lf 16778756283) (lf 675621311321653268) (lf 16778756283) (lf 16778756283)) (node (lf 1126020867820241098) (lf 9076689904751377694788) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3227955)) (node (node (lf 1252047979033067543) (lf 725157614727577612) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 47834058006599) (lf 7453223278585886048278) (lf 47834058006599) (lf 47834058006599)) (lf 16712081577) (lf 3244397)) (node (node (lf 1319071) (lf 630578717172793352) (lf 1319071) (lf 1319071)) (node (lf 113813078204559) (lf 945863679390810138) (lf 113813078204559) (lf 113813078204559)) (lf 17114800375) (lf 7895981161854204739600)) (node (node (lf 11879702673) (lf 1062926485121482764) (lf 11879702673) (lf 11879702673)) (node (lf 47834326425623) (lf 945864778902454310) (lf 47834326425623) (lf 47834326425623)) (lf 1056881) (lf 8043591149838238384156))) (node (node (node (lf 113811198713999) (lf 7527082324569524437036) (lf 113811198713999) (lf 113811198713999)) (node (lf 16980091037) (lf 81367216209940) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 9003074066341757288518) (lf 14832804045) (lf 14832804045)) (lf 3473729)) (node (node (lf 84628054252200188107210760) (lf 88520215805966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 110514274869385) (lf 891795194289471510) (lf 110514274869385) (lf 110514274869385)) (lf 139104127393965) (lf 3449251)) (node (node (lf 1324087980348211239) (lf 945830694041731080) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7583965257) (lf 1126034055449444378) (lf 7583965257) (lf 7583965257)) (lf 2056315) (lf 8043744265628499492880)) (node (node (lf 103915996881045) (lf 9076707888363561631756) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164759) (lf 134148203626538) (lf 135804116164759) (lf 135804116164759)) (lf 3457297) (lf 8855419025868775440412)))) (node (node (node (node (lf 1122313) (lf 7600869293167915466782) (lf 1122313) (lf 1122313)) (node (lf 1107989974287310998) (lf 7305649321597894688782) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384921) (lf 1126010965704917034) (lf 14564384921) (lf 14564384921)) (lf 3522845)) (node (node (lf 7674638256168252850312) (lf 9297996778346138517550) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1056825) (lf 7453367392674450538516) (lf 1056825) (lf 1056825)) (lf 14967038111) (lf 3490125)) (node (node (lf 51129237069845) (lf 17247322138) (lf 51129237069845) (lf 51129237069845)) (node (lf 59928551661581) (lf 1062939679260966938) (lf 59928551661581) (lf 59928551661581)) (lf 1974449) (lf 3506559)) (node (node (lf 97318390243469) (lf 7231790286609372577804) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 7748515306650433257508) (lf 14698586323) (lf 14698586323)) (lf 114852675792889672658288700) (lf 8043618169236979400728))) (node (node (node (lf 221197) (lf 9371783745845017919518) (lf 221197) (lf 221197)) (node (lf 16711622809) (lf 7305793436785970806798) (lf 16711622809) (lf 16711622809)) (node (lf 104575551798932480008470554) (lf 945866977925742642) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3506473)) (node (node (lf 117108257235077) (lf 9371927876426256826426) (lf 117108257235077) (lf 117108257235077)) (node (lf 1613893) (lf 9003074038853966594068) (lf 1613893) (lf 1613893)) (lf 1826977) (lf 3539287)) (node (node (lf 86441664369572614550765582) (lf 107762944606246) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8707854109071898132620) (lf 129749620178970) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443416757) (lf 6862900443329807499280)) (node (node (lf 12819226767) (lf 76969169698828) (lf 12819226767) (lf 12819226767)) (node (lf 121510330671253) (lf 135247849406502) (lf 121510330671253) (lf 121510330671253)) (lf 115457138711704186634616894) (lf 9150296715071022415900))) (node (node (node (lf 112711552835717) (lf 9372080983420424912926) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094124077) (lf 81367216111636) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 9076707919149887209540) (lf 6241869901) (lf 6241869901)) (lf 3359031)) (node (node (lf 118207768879251) (lf 738678858970333196) (lf 118207768879251) (lf 118207768879251)) (node (lf 13826064583) (lf 882787994900414486) (lf 13826064583) (lf 13826064583)) (lf 16644964520) (lf 3457393)) (node (node (lf 1351717) (lf 7305577260705321746440) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 1062958370958917658) (lf 14966972615) (lf 14966972615)) (lf 140204444672183) (lf 9297933711458680799248)) (node (node (lf 168228903354419) (lf 909804095509250060) (lf 168228903354419) (lf 168228903354419)) (node (lf 103367511432038939215151174) (lf 945866977925742630) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105585) (lf 7600896313666168111132))) (node (node (node (lf 113261375783055) (lf 8043591158634331406380) (lf 113261375783055) (lf 113261375783055)) (node (lf 8523341883) (lf 1062930883167961108) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 9224480031222948347974) (lf 6376087639) (lf 6376087639)) (lf 3178821)) (node (node (lf 7969822190145161576596) (lf 88520618491924) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14027399365) (lf 7453367393773962166294) (lf 14027399365) (lf 14027399365)) (lf 138554371571884) (lf 3187075)) (node (node (lf 10920724719606218129416) (lf 945830694041763848) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027448521) (lf 909817289648685092) (lf 14027448521) (lf 14027448521)) (lf 69827243499579) (lf 7379400274593406222360)) (node (node (lf 1098981675520925860) (lf 7453151216593801478158) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061571270) (lf 909834881834975274) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277077) (lf 6862945487022662680606))))) (node (node (node (node (node (lf 1196164) (lf 6862963501421172195358) (lf 1196164) (lf 1196164)) (node (lf 1499191) (lf 7453160223793056235534) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1126007667169984554) (lf 8120901719) (lf 8120901719)) (lf 3326231)) (node (node (lf 26939175837705) (lf 7379535393577343860780) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523341855) (lf 891794094777778196) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 9003074068540780544074) (lf 8523604055) (lf 8523604055)) (lf 3342661)) (node (node (lf 50029859676187) (lf 1107974028952256532) (lf 50029859676187) (lf 50029859676187)) (node (lf 50033081294923) (lf 9076689879462610255894) (lf 50033081294923) (lf 50033081294923)) (lf 17047617742) (lf 3391869)) (node (node (lf 3959791659) (lf 9076689871766028861448) (lf 3959791659) (lf 3959791659)) (node (lf 14027432081) (lf 882795691481841700) (lf 14027432081) (lf 14027432081)) (lf 16980599003) (lf 7600770210677578252312))) (node (node (node (lf 1188989886728962057) (lf 8855256897381701435422) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825639449) (lf 1125977980355788814) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 1126035154961088554) (lf 14564270233) (lf 14564270233)) (lf 3490079)) (node (node (lf 115458788458643) (lf 8043735278220454035508) (lf 115458788458643) (lf 115458788458643)) (node (lf 1564849) (lf 7748524305053594992660) (lf 1564849) (lf 1564849)) (lf 778329) (lf 3195219)) (node (node (lf 85837127663781805736280076) (lf 108860308766746) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 130306155323595) (lf 111055640772634) (lf 130306155323595) (lf 130306155323595)) (lf 2023635) (lf 7379382255796850196496)) (node (node (lf 846773498580074636) (lf 7305586270103599759372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 64327135158341) (lf 9076689887159191650340) (lf 64327135158341) (lf 64327135158341)) (lf 139105067049149) (lf 6346391615862070296604))) (node (node (node (lf 614415) (lf 9150512888952648220702) (lf 614415) (lf 614415)) (node (lf 32439015923739) (lf 9002902898769591320590) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 1062964968028782642) (lf 122610245066955) (lf 122610245066955)) (lf 3522861)) (node (node (lf 7822230220957885309060) (lf 630578723279699976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 117111747322053) (lf 891795194289274902) (lf 117111747322053) (lf 117111747322053)) (lf 1777825) (lf 3375457)) (node (node (lf 999903581619609742) (lf 111061479538730) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 100948774286038799349235726) (lf 108856349179930) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1135043461982617780) (lf 9150296708473952649232)) (node (node (lf 3288702993) (lf 1062926485121449996) (lf 3288702993) (lf 3288702993)) (node (lf 9002984002601856041108) (lf 135247849472038) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783967) (lf 6641602571436743295004))) (node (node (node (lf 1171471) (lf 8043618178033072422952) (lf 1171471) (lf 1171471)) (node (lf 4094009373) (lf 1062930883167862804) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 9002920943954426413126) (lf 8389369933) (lf 8389369933)) (lf 3359035)) (node (node (lf 963857191877664914) (lf 882794047046451212) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 40136939708425) (lf 82466727870486) (lf 40136939708425) (lf 40136939708425)) (lf 68727060930605) (lf 3277173)) (node (node (lf 99517413531813) (lf 909801896485797896) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712209) (lf 1062960569982205978) (lf 1712209) (lf 1712209)) (lf 113643749955258445950812216) (lf 9297996761853464100880)) (node (node (lf 33538661834773) (lf 8707754992490189996044) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748119) (lf 1108000964973576230) (lf 119311441748119) (lf 119311441748119)) (lf 3514795) (lf 9150422815860589019164)))) (node (node (node (node (lf 13221568645) (lf 6862972508620426952734) (lf 13221568645) (lf 13221568645)) (node (lf 65424633258023) (lf 78068681228302) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 1098987168514752554) (lf 5973385241) (lf 5973385241)) (lf 3490073)) (node (node (lf 82209907356971112272592904) (lf 8043681230626878980140) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12819226783) (lf 1107966880112787476) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 9224471044914414518380) (lf 8523603999) (lf 8523603999)) (lf 3457353)) (node (node (lf 3959676955) (lf 882794047717539862) (lf 3959676955) (lf 3959676955)) (node (lf 119860593524939) (lf 9076707893861119770646) (lf 119860593524939) (lf 119860593524939)) (lf 1974385) (lf 3506557)) (node (node (lf 59926403964965) (lf 639588114645499916) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 1062939679261016100) (lf 1728595) (lf 1728595)) (lf 68727732084845) (lf 7379454317788934766616))) (node (node (node (lf 110512261243017) (lf 7600896314765679738910) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639145) (lf 909805195020812302) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978131) (lf 1107993268392067122) (lf 67626206978131) (lf 67626206978131)) (lf 3260709)) (node (node (lf 46732801155093) (lf 8043699252721969889338) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548465) (lf 9224263830953043476500) (lf 1548465) (lf 1548465)) (lf 761945) (lf 3342675)) (node (node (lf 34636696870935) (lf 141301337702426) (lf 34636696870935) (lf 34636696870935)) (node (lf 112713566560397) (lf 135247849373722) (lf 112713566560397) (lf 112713566560397)) (lf 68727597867093) (lf 6862891436130552741904)) (node (node (lf 1062952877763625100) (lf 891789696731136012) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762089264516544363790356) (lf 9076707901557701165092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445872513900345131228) (lf 7379409283991684235292))) (node (node (node (lf 1155085) (lf 8855419026968287068190) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 9002920913168100835342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999920078253867210) (lf 7748524331441874059332) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326257)) (node (node (lf 47832447000599) (lf 88519813185544) (lf 47832447000599) (lf 47832447000599)) (node (lf 116561655931012) (lf 1098960780235325462) (lf 116561655931012) (lf 116561655931012)) (lf 974887) (lf 3490145)) (node (node (lf 270365) (lf 129753177489458) (lf 270365) (lf 270365)) (node (lf 14027448519) (lf 135247849472026) (lf 14027448519) (lf 14027448519)) (lf 69827109511223) (lf 6862963493724590800912)) (node (node (lf 91882494582086001678942224) (lf 891789696731267084) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65426915254355) (lf 1098986069003108390) (lf 65426915254355) (lf 65426915254355)) (lf 1056895) (lf 8043564128240474112028))) (node (node (node (lf 43433863553039) (lf 6715425585324827770924) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058205) (lf 7305649324896429572116) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 9002956972751445442630) (lf 14832853197) (lf 14832853197)) (lf 3375425)) (node (node (lf 13745439023113) (lf 945844441829752844) (lf 13745439023113) (lf 13745439023113)) (node (lf 114912455614661) (lf 945838390623158294) (lf 114912455614661) (lf 114912455614661)) (lf 139104396091597) (lf 3375481)) (node (node (lf 98967322140804) (lf 74769609572360) (lf 98967322140804) (lf 98967322140804)) (node (lf 5436465169) (lf 1098993765584617498) (lf 5436465169) (lf 5436465169)) (lf 16712130777) (lf 8043681215233716191248)) (node (node (lf 64324987297813) (lf 7748542315054057996300) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976631447) (lf 111055640870954) (lf 122609976631447) (lf 122609976631447)) (lf 3211529) (lf 8043699236229295472668)))) (node (node (node (node (lf 11074183301) (lf 9150368773764572102686) (lf 11074183301) (lf 11074183301)) (node (lf 93696104730989123407757334) (lf 1107963581577773070) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 1062960569982205994) (lf 14564384981) (lf 14564384981)) (lf 3440925)) (node (node (lf 79724190736521) (lf 8855419034664868462636) (lf 79724190736521) (lf 79724190736521)) (node (lf 516145) (lf 945837291111596052) (lf 516145) (lf 516145)) (lf 14967070879) (lf 3260747)) (node (node (lf 1286173) (lf 90170758299674) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 882795691481792538) (lf 1679437) (lf 1679437)) (lf 13577380161132188794928) (lf 3408255)) (node (node (lf 90673421238059478307651596) (lf 666609712409772044) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 185823505580115) (lf 945846087204618276) (lf 185823505580115) (lf 185823505580115)) (lf 68727329366109) (lf 7379508360984463310872))) (node (node (node (lf 900812294652502148) (lf 8855274911780210950174) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16711622837) (lf 1125977980355821582) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 1098987168514752562) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)) (node (node (lf 99516071190675) (lf 8855419042361449857082) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450145) (lf 9076707892761608142868) (lf 1450145) (lf 1450145)) (lf 1827037) (lf 3359063)) (node (node (lf 52231030431771) (lf 137449758998554) (lf 52231030431771) (lf 52231030431771)) (node (lf 130306960629957) (lf 108856349114394) (lf 130306960629957) (lf 130306960629957)) (lf 16980582645) (lf 9297861653864642740240)) (node (node (lf 11142112670088899641358) (lf 7305649320498383061004) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134704738771141) (lf 111055640805414) (lf 134704738771141) (lf 134704738771141)) (lf 9445872510601273245884) (lf 7895918118056491204636))) (node (node (node (lf 42333143965709) (lf 9150666011339979096094) (lf 42333143965709) (lf 42333143965709)) (node (lf 16778772667) (lf 7453160227091591118868) (lf 16778772667) (lf 16778772667)) (node (lf 1126021967331868874) (lf 9224263857341322543172) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277107)) (node (node (lf 1252047979033116695) (lf 725160913262510092) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 5839069255) (lf 7748371183765775745046) (lf 5839069255) (lf 5839069255)) (lf 16174882985) (lf 3285391)) (node (node (lf 1319069) (lf 7305550239107557474312) (lf 1319069) (lf 1319069)) (node (lf 14966972619) (lf 1126007667169984538) (lf 14966972619) (lf 14966972619)) (lf 16712130775) (lf 8043555114444149587984)) (node (node (lf 16174686381) (lf 1107962482066276364) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003799) (lf 1062958370958917670) (lf 65426781003799) (lf 65426781003799)) (lf 2105599) (lf 6863008536317934354460))) (node (node (node (lf 113811198828687) (lf 7600869300864496861228) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341815) (lf 882786895388786708) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 9076861042636729712710) (lf 16980353237) (lf 16980353237)) (lf 3506497)) (node (node (lf 84628054252200188107194376) (lf 88520215838734) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14027399367) (lf 909809593067388950) (lf 14027399367) (lf 14027399367)) (lf 138554573168844) (lf 3473785)) (node (node (lf 1384489) (lf 74770146476040) (lf 1384489) (lf 1384489)) (node (lf 5436416017) (lf 90162772361252) (lf 5436416017) (lf 5436416017)) (lf 69827377979483) (lf 9372080975723843518480)) (node (node (lf 134702859460773) (lf 9224281840953506480140) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068487) (lf 135247849472042) (lf 135804653068487) (lf 135804653068487)) (lf 3490065) (lf 9150566931048665137180)))) (node (node (node (node (lf 22541666230281) (lf 8043591150937750011934) (lf 22541666230281) (lf 22541666230281)) (node (lf 1107989974287310998) (lf 7453223274187839537166) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564368585) (lf 1062964968028782634) (lf 14564368585) (lf 14564368585)) (lf 3359007)) (node (node (lf 7674638256168252833928) (lf 9371783754641110941742) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1056817) (lf 7748515297854340235284) (lf 1056817) (lf 1056817)) (lf 17114587343) (lf 3539277)) (node (node (lf 33537051025421) (lf 10804936730) (lf 33537051025421) (lf 33537051025421)) (node (lf 100344237589254090412032012) (lf 2818883610) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2023669) (lf 3539327)) (node (node (lf 130304007577765) (lf 7305577262904345001996) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410819158163) (lf 7453376408669798318116) (lf 120410819158163) (lf 120410819158163)) (lf 114852675792889672121417788) (lf 7527172385566955733016))) (node (node (node (lf 352269) (lf 8043681222930297585694) (lf 352269) (lf 352269)) (node (lf 67624059232283) (lf 7453367389375915655182) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961242) (lf 1062960569982206002) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522857)) (node (node (lf 117110136316053) (lf 88520082333708) (lf 117110136316053) (lf 117110136316053)) (node (lf 46734412161093) (lf 9224470996535902896148) (lf 46734412161093) (lf 46734412161093)) (lf 1810649) (lf 3359067)) (node (node (lf 122606218043535) (lf 134151224066086) (lf 122606218043535) (lf 122606218043535)) (node (lf 8707854109071898083468) (lf 134148203560986) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104933028053) (lf 7379409277394614468624)) (node (node (lf 104465417232526) (lf 882782497342275596) (lf 104465417232526) (lf 104465417232526)) (node (lf 134704470204565) (lf 137447141097510) (lf 134704470204565) (lf 134704470204565)) (lf 14093889002893577273406) (lf 9297870667660967264284))) (node (node (node (lf 774704907479523460) (lf 6641602578033813061672) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4094124061) (lf 882786895388688404) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 9224281871739832057924) (lf 8389369947) (lf 8389369947)) (lf 3424567)) (node (node (lf 100615985504407) (lf 1157515273583230988) (lf 100615985504407) (lf 100615985504407)) (node (lf 14362935495) (lf 891795194289373206) (lf 14362935495) (lf 14362935495)) (lf 16107765928) (lf 3482023)) (node (node (lf 29140078370853) (lf 7453151213295266594824) (lf 29140078370853) (lf 29140078370853)) (node (lf 122609439662223) (lf 1098987168514752538) (lf 122609439662223) (lf 122609439662223)) (lf 136905775308983) (lf 7379508356586416799760)) (node (node (lf 168229171789875) (lf 7305793435686459179020) (lf 168229171789875) (lf 168229171789875)) (node (lf 103366625961301253300994070) (lf 1098989367538040870) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3318163) (lf 7822257242551085383708))) (node (node (node (lf 927837191354318991) (lf 8855247897879028072492) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228309023) (lf 1098959680723795988) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 8707809069770579001418) (lf 6376087631) (lf 6376087631)) (lf 3195205)) (node (node (lf 7969822190145161576584) (lf 141297176625172) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14564270277) (lf 7453376400973216923670) (lf 14564270277) (lf 14564270277)) (lf 17114734799) (lf 3219847)) (node (node (lf 11879653541) (lf 7453367386077380771848) (lf 11879653541) (lf 11879653541)) (node (lf 16174948559) (lf 1062939679260983332) (lf 16174948559) (lf 16174948559)) (lf 1702428837122097210) (lf 8043483061248158040088)) (node (node (lf 1098981675520925844) (lf 9224038647673139658766) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9076798002144061571222) (lf 945863679390810154) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293461) (lf 7379454321087469649950))))) (node (node (node (node (node (lf 9463472261) (lf 7600833264370896437278) (lf 9463472261) (lf 9463472261)) (node (lf 31339772796951) (lf 7748308128972945932302) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401625) (lf 909835981346619434) (lf 5973401625) (lf 5973401625)) (lf 3408153)) (node (node (lf 44531361882121) (lf 8043618180232095678508) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292335) (lf 909808493555695636) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 9224434997425697816650) (lf 6376054815) (lf 6376054815)) (lf 3211591)) (node (node (lf 3959660571) (lf 1125988427461771284) (lf 3959660571) (lf 3959660571)) (node (lf 6107537483) (lf 9224263832052555104278) (lf 6107537483) (lf 6107537483)) (lf 17047617710) (lf 3416479)) (node (node (lf 1342104577880981547) (lf 7748542312855034740744) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 16174948553) (lf 891802890870800420) (lf 16174948553) (lf 16174948553)) (lf 17114816731) (lf 8043492068447412797464))) (node (node (node (lf 92919001391241) (lf 9297978755151535980574) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825541145) (lf 78068681359374) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 891820483057057842) (lf 16711884953) (lf 16711884953)) (lf 3522847)) (node (node (lf 1220629) (lf 8043618185729653817398) (lf 1220629) (lf 1220629)) (node (lf 1564833) (lf 8707754996888236507156) (lf 1564833) (lf 1564833)) (lf 778321) (lf 3227987)) (node (node (lf 85837127663781805736230924) (lf 111061479538714) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912724082829) (lf 115454224154650) (lf 114912724082829) (lf 114912724082829)) (lf 2056403) (lf 5829873768000938803216)) (node (node (lf 1062952877965025444) (lf 76968364294156) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 46734814781461) (lf 9224263839749136498724) (lf 46734814781461) (lf 46734814781461)) (lf 139104664527037) (lf 6420178592157042720796))) (node (node (node (lf 352283) (lf 9298086841542593069086) (lf 352283) (lf 352283)) (node (lf 67623924949035) (lf 9076689875064563744782) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003676356811) (lf 1098993765584617522) (lf 138003676356811) (lf 138003676356811)) (lf 3359023)) (node (node (lf 1237015) (lf 666607520298729480) (lf 1237015) (lf 1237015)) (node (lf 116561924391109) (lf 909809593067192342) (lf 116561924391109) (lf 116561924391109)) (lf 1712289) (lf 3408225)) (node (node (lf 8191210140627843072142) (lf 141300800765994) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12322848423588720590862) (lf 111055640870938) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 2023543) (lf 9297870661063897497616)) (node (node (lf 3288670225) (lf 1107962482066243596) (lf 3288670225) (lf 3288670225)) (node (lf 9003002017000365523092) (lf 891820483057057830) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783935) (lf 8043555121041219354652))) (node (node (node (lf 2080514063) (lf 7822320299542938452008) (lf 2080514063) (lf 2080514063)) (node (lf 8389107741) (lf 1098959680723697684) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 9076707920249398837318) (lf 6241755165) (lf 6241755165)) (lf 3506491)) (node (node (lf 963870386017198226) (lf 882782501436162060) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 99135164195684672269221896) (lf 882787994900447254) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 68726792233005) (lf 3309941)) (node (node (lf 95119098552453) (lf 945830694041632776) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436465229) (lf 1098989367538040858) (lf 5436465229) (lf 5436465229)) (lf 13872528070710259286072) (lf 9371783738148436525072)) (node (node (lf 29140480991253) (lf 9002902897670079692812) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 1126015363751493670) (lf 135804250415303) (lf 135804250415303)) (lf 3547567) (lf 9297996768450533867548)))) (node (node (node (node (lf 10000375941) (lf 7600842271570151194654) (lf 10000375941) (lf 10000375941)) (node (lf 65424633258007) (lf 891790796242763790) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 1107994367903711274) (lf 8120901705) (lf 8120901705)) (lf 3522841)) (node (node (lf 82209907429036952849072140) (lf 8855337969871575646252) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325167) (lf 882786895388885012) (lf 17114325167) (lf 17114325167)) (lf 14967070935) (lf 3490121)) (node (node (lf 6107160603) (lf 1062938032812687382) (lf 6107160603) (lf 6107160603)) (node (lf 13826097355) (lf 9224281846451064619030) (lf 13826097355) (lf 13826097355)) (lf 1657395039200706640) (lf 3539325)) (node (node (lf 59926403964941) (lf 639588115719241740) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 1107975676205809700) (lf 50033618231379) (lf 50033618231379)) (lf 68727732084829) (lf 6641602569237720039448))) (node (node (node (lf 756688309946753156) (lf 7822257243650597011486) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12416639129) (lf 945833992576647182) (lf 12416639129) (lf 12416639129)) (node (lf 67626206978075) (lf 1126007667169984562) (lf 67626206978075) (lf 67626206978075)) (lf 3309861)) (node (node (lf 46732801187861) (lf 8043708259921224646714) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548449) (lf 7748542319452104507412) (lf 1548449) (lf 1548449)) (lf 761937) (lf 3391829)) (node (node (lf 52228882915351) (lf 129753177489434) (lf 52228882915351) (lf 52228882915351)) (node (lf 121509793849485) (lf 137447141064730) (lf 121509793849485) (lf 121509793849485)) (lf 68727597867061) (lf 7379400270195359711248)) (node (node (lf 8707709976289488437388) (lf 909804095509053452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632852) (lf 3355787302) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445872513900345131196) (lf 7526983236581629083676))) (node (node (node (lf 1946296333) (lf 9150566932148176764958) (lf 1946296333) (lf 1946296333)) (node (lf 94905178124558541550600218) (lf 9076707889463073259534) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967399051474) (lf 8707755023276515573828) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3162419)) (node (node (lf 47832447049751) (lf 882794046778015752) (lf 47832447049751) (lf 47832447049751)) (node (lf 116561924366468) (lf 1125982378402201622) (lf 116561924366468) (lf 116561924366468)) (lf 581671) (lf 3514795)) (node (node (lf 270361) (lf 137449758998578) (lf 270361) (lf 270361)) (node (lf 122609439695047) (lf 891820483057057818) (lf 122609439695047) (lf 122609439695047)) (lf 69826975031351) (lf 7379472327789397770256)) (node (node (lf 11879702701) (lf 909804095509184524) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 1107993268392067110) (lf 52232641470487) (lf 52232641470487)) (lf 1056893) (lf 6862999529118679597084))) (node (node (node (lf 96217938927759) (lf 6862999537914772619308) (lf 96217938927759) (lf 96217938927759)) (node (lf 16980091061) (lf 7453223277486374420500) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 9076743949046417866822) (lf 16980353243) (lf 16980353243)) (lf 3408193)) (node (node (lf 48929945329673) (lf 1098966829160628236) (lf 48929945329673) (lf 48929945329673)) (node (lf 119310502125765) (lf 1098960780235456534) (lf 119310502125765) (lf 119310502125765)) (lf 139104396091565) (lf 3408249)) (node (node (lf 98967590576260) (lf 882780298319020040) (lf 98967590576260) (lf 98967590576260)) (node (lf 5436448841) (lf 1126015363751493658) (lf 5436448841) (lf 5436448841)) (lf 16712114393) (lf 9150485859658302554128)) (node (node (lf 101716973625493) (lf 8707773006888699510796) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 115454224252970) (lf 135804116164807) (lf 135804116164807)) (lf 3408145) (lf 8043708243428550230044)))) (node (node (node (node (lf 13221666949) (lf 9297942726354516951070) (lf 13221666949) (lf 13221666949)) (node (lf 104465954168982) (lf 738668406764765198) (lf 104465954168982) (lf 104465954168982)) (node (lf 14564384969) (lf 1098989367538040874) (lf 14564384969) (lf 14564384969)) (lf 3473693)) (node (node (lf 114908697059465) (lf 9150666019036560490540) (lf 114908697059465) (lf 114908697059465)) (node (lf 499761) (lf 1098959680723894292) (lf 499761) (lf 499761)) (lf 14967038159) (lf 3375437)) (node (node (lf 15944730714125) (lf 10804838426) (lf 15944730714125) (lf 15944730714125)) (node (lf 59928551710789) (lf 891802890870751258) (lf 59928551710789) (lf 59928551710789)) (lf 1974509) (lf 3441023)) (node (node (lf 90673421238057828838834188) (lf 666609713215078412) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 185823505596499) (lf 7305793448880598712356) (lf 185823505596499) (lf 185823505596499)) (lf 114852675792889672658419804) (lf 7379517368183718068248))) (node (node (node (lf 900812294652559497) (lf 9150422816960100646942) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416524441) (lf 891790796242960398) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694811) (lf 1107994367903711282) (lf 67626072694811) (lf 67626072694811)) (lf 3424553)) (node (node (lf 117108257235091) (lf 9150566947541339553850) (lf 117108257235091) (lf 117108257235091)) (node (lf 2105521) (lf 9224281845351552991252) (lf 2105521) (lf 2105521)) (lf 1827033) (lf 3424599)) (node (node (lf 86441664369572614550798358) (lf 882795697723179044) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 130305886822541) (lf 111055640805402) (lf 130305886822541) (lf 130305886822541)) (lf 16980549845) (lf 6420178585559972954128)) (node (node (lf 11142112669538808283150) (lf 7453223273088327909388) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311307415701) (lf 115454224187430) (lf 119311307415701) (lf 119311307415701)) (lf 2089087) (lf 8043492070646436053020))) (node (node (node (lf 42334217707533) (lf 9298239963929923944478) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548349) (lf 81366410805268) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 7748542345840383574084) (lf 1810525) (lf 1810525)) (lf 3309875)) (node (node (lf 87421443301523) (lf 725162012774154252) (lf 87421443301523) (lf 87421443301523)) (node (lf 1468220762757857351) (lf 82466190966806) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16711753897) (lf 3375473)) (node (node (lf 1319065) (lf 7453124191697502322696) (lf 1319065) (lf 1319065)) (node (lf 122609439694991) (lf 909835981346619418) (lf 122609439694991) (lf 122609439694991)) (lf 16712130743) (lf 8855211853688846254096)) (node (node (lf 11879653521) (lf 1125976880844193804) (lf 11879653521) (lf 11879653521)) (node (lf 65427317907527) (lf 1098987168514752550) (lf 65427317907527) (lf 65427317907527)) (lf 2105597) (lf 7379517370382741323804))) (node (node (node (lf 95668115996815) (lf 7822230229749414133804) (lf 95668115996815) (lf 95668115996815)) (node (lf 4228341807) (lf 891794094777745428) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 9076897071433748742214) (lf 16980353229) (lf 16980353229)) (lf 3522881)) (node (node (lf 119307280507017) (lf 88520618360852) (lf 119307280507017) (lf 119307280507017)) (node (lf 14564270279) (lf 945838390623223830) (lf 14564270279) (lf 14564270279)) (lf 138554573168812) (lf 3506553)) (node (node (lf 22542605918217) (lf 891787497708011528) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965201) (lf 882795691481808932) (lf 7583965201) (lf 7583965201)) (lf 69827377979451) (lf 5829873772398985314328)) (node (node (lf 134702322458773) (lf 666610811921399822) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 137447141163050) (lf 122609976533143) (lf 122609976533143)) (lf 3522833) (lf 9298140883638609985564)))) (node (node (node (node (lf 40133852274697) (lf 8855247890182446678046) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825655849) (lf 78068144455694) (lf 3825655849) (lf 3825655849)) (node (lf 16711885013) (lf 1098993765584617514) (lf 16711885013) (lf 16711885013)) (lf 3408159)) (node (node (lf 10134659219) (lf 7822257255745224917044) (lf 10134659219) (lf 10134659219)) (node (lf 96718788214909369626001440) (lf 8707745989688981749780) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 14966972575) (lf 3359055)) (node (node (lf 51129237069837) (lf 107762944606234) (lf 51129237069837) (lf 51129237069837)) (node (lf 100344827939109294114947084) (lf 3355754522) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2056437) (lf 5756068777307456864272)) (node (node (lf 103915460010125) (lf 7453151215494289850380) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 7748524313849688014884) (lf 14430134419) (lf 14430134419)) (lf 114852675792886373586534460) (lf 7822320290746845429784))) (node (node (node (lf 614413) (lf 8043699237328807100446) (lf 614413) (lf 614413)) (node (lf 34638576050203) (lf 7453376396575170412558) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 1098989367538040882) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244331)) (node (node (lf 6641530511650192507012) (lf 10805583898) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 178125984563269) (lf 82465922433046) (lf 178125984563269) (lf 178125984563269)) (lf 1810641) (lf 3391835)) (node (node (lf 855771900802154638) (lf 10804936746) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1695823) (lf 135247849406490) (lf 1695823) (lf 1695823)) (lf 139104933028021) (lf 7600770206279531741200)) (node (node (lf 3288719401) (lf 891789696731234316) (lf 3288719401) (lf 3288719401)) (node (lf 9003002018649834406084) (lf 107756703334438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093889002893308837950) (lf 9371657643955939688476))) (node (node (node (lf 918820095555379332) (lf 7379508369780556333096) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8389107771) (lf 891794094777647124) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 9224317900536851087428) (lf 6241869853) (lf 6241869853)) (lf 3473719)) (node (node (lf 118208171548823) (lf 88520081588236) (lf 118208171548823) (lf 118208171548823)) (node (lf 14362984647) (lf 909809593067290646) (lf 14362984647) (lf 14362984647)) (lf 16644636840) (lf 3506545)) (node (node (lf 160531650773029) (lf 675614713715015688) (lf 160531650773029) (lf 160531650773029)) (node (lf 13893165199) (lf 1107994367903711258) (lf 13893165199) (lf 13893165199)) (lf 17114783959) (lf 7379517363785671557136)) (node (node (lf 168229171806259) (lf 7453367388276404027404) (lf 168229171806259) (lf 168229171806259)) (node (lf 103367511432038939215151126) (lf 1126010965704917030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935) (lf 7896044218846057807900))) (node (node (node (lf 113261375897743) (lf 9150395803058917769260) (lf 113261375897743) (lf 113261375897743)) (node (lf 8523341879) (lf 1107966880112754708) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 9002956974950468698186) (lf 8523604059) (lf 8523604059)) (lf 3227973)) (node (node (lf 7969822190145161560200) (lf 88520618557460) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 13490495625) (lf 7748524306153106620438) (lf 13490495625) (lf 13490495625)) (lf 17114734767) (lf 3244411)) (node (node (lf 12416524453) (lf 7453376393276635529224) (lf 12416524453) (lf 12416524453)) (node (lf 14027448465) (lf 1098968476816818212) (lf 14027448465) (lf 14027448465)) (lf 1702429936633724986) (lf 6420178589958019465240)) (node (node (lf 1098979476296204436) (lf 675618011176157198) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777753) (lf 1062957271447273514) (lf 1777753) (lf 1777753)) (lf 3326229) (lf 8043537107742221467678))))) (node (node (node (node (node (lf 10000343173) (lf 8043555122140730982430) (lf 10000343173) (lf 10000343173)) (node (lf 34638307680279) (lf 78067875921934) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385289) (lf 945864778902454314) (lf 5973385289) (lf 5973385289)) (lf 3424537)) (node (node (lf 44533509398537) (lf 8855274919476792344620) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819292319) (lf 945837291111530516) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 9224471026222716846154) (lf 8523604047) (lf 8523604047)) (lf 3408201)) (node (node (lf 6107144219) (lf 738678859641421846) (lf 6107144219) (lf 6107144219)) (node (lf 1486237360290627659) (lf 7748542320551616135190) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16107815086) (lf 3441021)) (node (node (lf 1417261) (lf 9076707886164538376200) (lf 1417261) (lf 1417261)) (node (lf 14027399313) (lf 909817289648717860) (lf 14027399313) (lf 14027399313)) (lf 1144052860663316666) (lf 8855148807692109463576))) (node (node (node (lf 110511187435657) (lf 7379535385880762466334) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639529) (lf 882783596853936142) (lf 8120639529) (lf 8120639529)) (node (lf 9150562459341049888920) (lf 909834881834975282) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3178789)) (node (node (lf 29139004497941) (lf 9297996782744185028662) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105535) (lf 9002902902068126203924) (lf 2105535) (lf 2105535)) (lf 1056863) (lf 3277139)) (node (node (lf 990895282853224596) (lf 141300800765978) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 121509793849541) (lf 129749620146202) (lf 121509793849541) (lf 121509793849541)) (lf 137455464251602) (lf 6346382602065745772560)) (node (node (lf 1062946280693858444) (lf 76968632729612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 64327135158293) (lf 7748542328248197529636) (lf 64327135158293) (lf 64327135158293)) (lf 139104664395965) (lf 6641539521041959993372))) (node (node (node (lf 614427) (lf 8043735266125826129950) (lf 614427) (lf 614427)) (node (lf 67623924949019) (lf 9224263827654508593166) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407855819) (lf 1108000964973576242) (lf 138003407855819) (lf 138003407855819)) (lf 3457327)) (node (node (lf 30238650343447) (lf 88519813054472) (lf 30238650343447) (lf 30238650343447)) (node (lf 954875284611965060) (lf 945838390623027222) (lf 954875284611965060) (lf 954875284611965060)) (lf 9445732885817342951584) (lf 3440993)) (node (node (lf 1318945) (lf 129753177489450) (lf 1318945) (lf 1318945)) (node (lf 114912858300615) (lf 115454224252954) (lf 114912858300615) (lf 114912858300615)) (lf 8523817079) (lf 7379454313390888255504)) (node (node (lf 7583703081) (lf 76969169731596) (lf 7583703081) (lf 7583703081)) (node (lf 9003002018649834291348) (lf 945863679390810150) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17114587327) (lf 6715398554930970476572))) (node (node (node (lf 25840603766799) (lf 6641611587432091074604) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091067) (lf 1125981278890573844) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 9224281872839343685702) (lf 8389369885) (lf 8389369885)) (lf 3522875)) (node (node (lf 963870386419859607) (lf 1157532865769537548) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12101460473106039095304) (lf 891795194289405974) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1639371844329504812) (lf 3342709)) (node (node (lf 99517145063557) (lf 1125974681820807176) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436465225) (lf 1107996566926999578) (lf 5436465225) (lf 5436465225)) (lf 13872528070710125068344) (lf 7822320286348798918672)) (node (node (lf 64324987412517) (lf 9076689873965052117004) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 107756703334442) (lf 119311441649815) (lf 119311441649815)) (lf 3383707) (lf 9371783744745506291740)))) (node (node (node (node (lf 11074117765) (lf 8043564129339985739806) (lf 11074117765) (lf 11074117765)) (node (lf 65424633159703) (lf 909805195020681230) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 1126008766681628714) (lf 5973286937) (lf 5973286937)) (lf 3375389)) (node (node (lf 82209907429036952849072136) (lf 9150485875051465343020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516157) (lf 891794094777843732) (lf 516157) (lf 516157)) (lf 14967070927) (lf 3539273)) (node (node (lf 50031738740763) (lf 1098966829831716886) (lf 50031738740763) (lf 50031738740763)) (node (lf 14631403723) (lf 90162503909402) (lf 14631403723) (lf 14631403723)) (lf 13577380161132188794928) (lf 3359103)) (node (node (lf 59927477723173) (lf 7305550241306580729868) (lf 59927477723173) (lf 59927477723173)) (node (lf 1522266157846528083) (lf 891802890870865956) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 68727732019293) (lf 7379472332187444281368))) (node (node (node (lf 900803498022609028) (lf 7896044219945569435678) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16711622839) (lf 1098956382188945422) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195803) (lf 909835981346619442) (lf 67626341195803) (lf 67626341195803)) (lf 3326245)) (node (node (lf 1243039680132481045) (lf 8043735281518988918842) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1515697) (lf 8707773011286746021908) (lf 1515697) (lf 1515697)) (lf 1056857) (lf 3424597)) (node (node (lf 34636696870927) (lf 134151224066074) (lf 34636696870927) (lf 34636696870927)) (node (lf 130305886871693) (lf 3355787290) (lf 130305886871693) (lf 130305886871693)) (lf 1675405039931916340) (lf 7895909104260166680592)) (node (node (lf 1433647) (lf 945832893064888332) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 107756703268902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9445872513900345000124) (lf 7600770212876601507868))) (node (node (node (lf 3020136461) (lf 9298140884738121613342) (lf 3020136461) (lf 3020136461)) (node (lf 12752224443) (lf 675621309711040532) (lf 12752224443) (lf 12752224443)) (node (lf 1126021967399051466) (lf 9002902928456405270596) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3195187)) (node (node (lf 1252047977422454807) (lf 1125988426656464904) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1630279) (lf 7305649325995941199894) (lf 1630279) (lf 1630279)) (lf 16712081609) (lf 3539297)) (node (node (lf 270353) (lf 1126029660020228204) (lf 270353) (lf 270353)) (node (lf 13893198023) (lf 909834881834975258) (lf 13893198023) (lf 13893198023)) (lf 7986667575) (lf 7527046280379342618640)) (node (node (lf 11879702697) (lf 945832893065019404) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003847) (lf 909835981346619430) (lf 65426781003847) (lf 65426781003847)) (lf 1056889) (lf 7379508363183486566428))) (node (node (node (lf 113810124972175) (lf 7379508371979579588652) (lf 113810124972175) (lf 113810124972175)) (node (lf 16980091053) (lf 81366679339028) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 9224317901636362715206) (lf 14832853149) (lf 14832853149)) (lf 3440961)) (node (node (lf 84628054252200188107210772) (lf 88520215707662) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 13490512069) (lf 1125982378402332694) (lf 13490512069) (lf 13490512069)) (lf 132507057627309) (lf 3424633)) (node (node (lf 3691323431) (lf 891787497707978760) (lf 3691323431) (lf 3691323431)) (node (lf 5436448785) (lf 1126029657402867738) (lf 5436448785) (lf 5436448785)) (lf 9445854497302812229816) (lf 9298059812248247402512)) (node (node (lf 134702591025317) (lf 9002920912068589207564) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 129749620244522) (lf 118211661586583) (lf 118211661586583)) (lf 3440913) (lf 8043744272225569259548)))) (node (node (node (node (lf 13221798021) (lf 6862999530218191224862) (lf 13221798021) (lf 13221798021)) (node (lf 135252682408119) (lf 738668407033200654) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885015) (lf 1107996566926999594) (lf 16711885015) (lf 16711885015)) (lf 3490077)) (node (node (lf 7674638256168252850316) (lf 8043618181331607306286) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 466993) (lf 7305793440084505690132) (lf 466993) (lf 466993)) (lf 17114587351) (lf 3457357)) (node (node (lf 33537051025429) (lf 10804871194) (lf 33537051025429) (lf 33537051025429)) (node (lf 59928551710733) (lf 909817289648668698) (lf 59928551710733) (lf 59928551710733)) (lf 1974481) (lf 3473791)) (node (node (lf 90673421238059478307602444) (lf 666609713483513868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410953392339) (lf 7453367401470543560740) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792889672658419772) (lf 7896026202248525037592))) (node (node (node (lf 122893) (lf 9297996769550045495326) (lf 122893) (lf 122893)) (node (lf 16711622825) (lf 909805195020877838) (lf 16711622825) (lf 16711622825)) (node (lf 67626072629275) (lf 1126008766681628722) (lf 67626072629275) (lf 67626072629275)) (lf 3457321)) (node (node (lf 99516339626131) (lf 9298140900131284402234) (lf 99516339626131) (lf 99516339626131)) (node (lf 9445588753034933305504) (lf 9224317874148572020756) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1827025) (lf 3490135)) (node (node (lf 86441664369572614550798350) (lf 945846092506480676) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 130306960629901) (lf 115454224187418) (lf 130306960629901) (lf 130306960629901)) (lf 16980549813) (lf 6641539514444890226704)) (node (node (lf 11879702671) (lf 76968632827916) (lf 11879702671) (lf 11879702671)) (node (lf 134705007206597) (lf 134148203560998) (lf 134705007206597) (lf 134705007206597)) (lf 14093889002893577470014) (lf 8855148809891132719132))) (node (node (node (lf 112709673787525) (lf 9298275992726942973982) (lf 112709673787525) (lf 112709673787525)) (node (lf 4094124085) (lf 81366679240724) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 9002920942854914785348) (lf 6241869909) (lf 6241869909)) (lf 3326259)) (node (node (lf 100615582834835) (lf 88520081489932) (lf 100615582834835) (lf 100615582834835)) (node (lf 117661570236615) (lf 82466727837718) (lf 117661570236615) (lf 117661570236615)) (lf 16644964552) (lf 3408241)) (node (node (lf 1319057) (lf 666607514191822856) (lf 1319057) (lf 1319057)) (node (lf 13893197967) (lf 945864778902454298) (lf 13893197967) (lf 13893197967)) (lf 140204444672215) (lf 9150359758868735950864)) (node (node (lf 16174686353) (lf 891789696731332620) (lf 16174686353) (lf 16174686353)) (node (lf 65426780905495) (lf 1107994367903711270) (lf 65426780905495) (lf 65426780905495)) (lf 2105593) (lf 8043600157037493141532))) (node (node (node (lf 113260302041231) (lf 7896017206044386557996) (lf 113260302041231) (lf 113260302041231)) (node (lf 4228341791) (lf 945837291111497748) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 9224471024023693590598) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 6789122479188201341064) (lf 81372517711892) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13490512009) (lf 7305793441184017317910) (lf 13490512009) (lf 13490512009)) (lf 131957301805228) (lf 3539321)) (node (node (lf 10920724715757726105608) (lf 909801896485928968) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027448525) (lf 891802890870767652) (lf 14027448525) (lf 14027448525)) (lf 68727731871803) (lf 6862891440528599253016)) (node (node (lf 846777897163456660) (lf 7305577264003856629774) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 135804116066455) (lf 891820483057057834) (lf 135804116066455) (lf 135804116066455)) (lf 3178773) (lf 9371927859933582409756)))) (node (node (node (node (lf 40134926016521) (lf 6863008537417445982238) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655833) (lf 909805195020779534) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 1108000964973576234) (lf 14564368537) (lf 14564368537)) (lf 3440927)) (node (node (lf 14161191059) (lf 8043618184630142189620) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 9076680871163843870740) (lf 1564861) (lf 1564861)) (lf 17114587295) (lf 3539279)) (node (node (lf 85835946946058649289785356) (lf 107760797122586) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 100344827939109294114897932) (lf 107756703236122) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2007251) (lf 5829855753602429288464)) (node (node (lf 130304812884133) (lf 675616912469835788) (lf 130304812884133) (lf 130304812884133)) (node (lf 981902380739747986) (lf 8707755005684329529380) (lf 981902380739747986) (lf 981902380739747986)) (lf 139105067245757) (lf 8043681219631762702360))) (node (node (node (lf 221199) (lf 8043708244528061857822) (lf 221199) (lf 221199)) (node (lf 67624193450027) (lf 7748524301755060109326) (lf 67624193450027) (lf 67624193450027)) (node (lf 121510733439179) (lf 1107996566926999602) (lf 121510733439179) (lf 121510733439179)) (lf 3391789)) (node (node (lf 7822230220957885309074) (lf 137449759055994) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 178126521434181) (lf 82466190868502) (lf 178126521434181) (lf 178126521434181)) (lf 1810593) (lf 3539291)) (node (node (lf 999887088878010510) (lf 107762944606250) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 52232104534087) (lf 137447141097498) (lf 52232104534087) (lf 52232104534087)) (lf 136905641074869) (lf 8043492064049366286352)) (node (node (lf 3288719377) (lf 909804095509151756) (lf 3288719377) (lf 3288719377)) (node (lf 8117540287063797563540) (lf 111055640870950) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114816759) (lf 7379454319987958022172))) (node (node (node (lf 918828892453732493) (lf 7822230227550390878248) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094074909) (lf 909808493555564564) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 7748542346939895201862) (lf 6241820749) (lf 6241820749)) (lf 3506487)) (node (node (lf 118209782210711) (lf 88520081621004) (lf 118209782210711) (lf 118209782210711)) (node (lf 1646665) (lf 945838390623125526) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 3539313)) (node (node (lf 160532187643941) (lf 74769341038600) (lf 160532187643941) (lf 160532187643941)) (node (lf 14966972559) (lf 1126008766681628698) (lf 14966972559) (lf 14966972559)) (lf 140204310192311) (lf 7379535378184181071888)) (node (node (lf 1482805) (lf 7453376395475658784780) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 1062964968028782630) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3449251) (lf 8043618171436002656284))) (node (node (node (lf 1187857) (lf 9297969755648862617644) (lf 1187857) (lf 1187857)) (node (lf 4228243487) (lf 81367216242708) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 9076743951245441122378) (lf 6376087583) (lf 6376087583)) (lf 3260741)) (node (node (lf 2080612379) (lf 909815645347594260) (lf 2080612379) (lf 2080612379)) (node (lf 7969930299079227113608) (lf 8707754997987748134934) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16174932143) (lf 3342715)) (node (node (lf 11342749833) (lf 8707754990291166740488) (lf 11342749833) (lf 11342749833)) (node (lf 14027432137) (lf 1107975676205776932) (lf 14027432137) (lf 14027432137)) (lf 17114833147) (lf 6862900447727854010392)) (node (node (lf 1098981675319459988) (lf 675618012249899022) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973401685) (lf 1098986069003108394) (lf 5973401685) (lf 5973401685)) (lf 3211543) (lf 6420241643651337650206))))))
set_option maxRecDepth 524288 in
private def p21852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a40ec4d2183e205b268ac6c70c99341e18a82bc9a030d7416c4cf783ca334a678c3a703d233c2677c3a50e09334e0ec8cbf9926058265ac5e30e311c4600b82cc8e1f005c0b6470587221bee65182c08df310cc1ca46f1801a0302374c50f0db21b12371c3bb19e91b86235844c8c1b103c30646db829632fa365c14b0d951b4e0a58cd28be309e4387422b829a17c210ac22b04291b462058cb48d9b118468046c18816341a35bc14d1a29117e22f8cf68cef173467745678b9e159a2b2c5cf0ac9048e0a581228243052c090411f8296047a092c14b024916e62e585b88b77172c2dd45b78b9616da044c14f0111022e0a7808a8ac7173c2b145978b9a165a048c14f012102360a7808c8a1b174428640f3829a03ca077c14d01dd03c60a680f08b3317342cc459d8b9a16722cac5cd0b29166e2e6859a8a1f174428746678cee199a321c6770c85186633b86188d1b1b3435b46698d9a1a32311c6cd0c45192e334864a8caf19a432b46038cd2180a2fec6690bf9180636086008bf71b042fd46978db61a5a323c6db0c8d190636d86408d6b1bc435a46af8de21aba344c6f10d11196e378865a8d7b1c1435e46bb8e221aea367c6d30dc517e636985f88d931ba436841cb8df6072a2f5c6fb0bd51b1e37c86e089631b3c25846c58d9212c2361c6c7096119ce36284b08ce31b0c258429d8ce60a72324c6710539072e32481ca8c97192c0e54135829204d209bc149026d023e0a7808e9a3f126469145d58baa347a68cc1571a4134260088d089a1b05546864ccd802e0b2a4a2c01312891fde0a787f68ddf117468c45138ba2144a2ebc41b199907e611881f88137055c04d409982ae026204bc157012d05160a88144828305440a041c78ba2071a07ec15501f903e60aa80f88b6717542d9456f8bae15ba09fc151027d050e0a881428b93174c2e445b18baa16c22d7c5d50b5d16b62ea85ac8b5717542d5446f82ae349a05bc46f016d18d637886348ceb0a7425886ef0ce919ae335829c9a5f0a7433b86749a5b0d7416e46458e221912695c57d19560e52694c06900d6203a683c14b01520894079460d81e60b9c683860c9a4f0e240eb80989a4b0dfc23584c68a2317442884d2382aa03740a24d21870e025a68fc54108e616ba68ec5d5046614f42b74cef84ca166a061c00b19dd02fe0618001017d346e20a849506f2131a67bc2bb06da0c7a09cc4b119ee04e268cc14b04b604240904d1789e233d268ac405019203ba689c01302d534460a7805308ca0492687c14b04c601440924a8f83ce07ac54745f18452104425885f101dd343620c80f89a17089c0bc4d0986560172683c6770d1d32d6054846119e522e60038c9c8be71b342f947f783920dd404647e788b232d2178c00b05e20b2230bc6cd0c2d1ef645c87f70fce043c3de48b99a0e20e408188b88c4b0b0c19d45e58bca1892683c10902022142682c2471935340e17782ca8c0b052c3024d018812052c11480a90c0b03cc302812099ff001c0014cfd872e0efa31bc6db0c6d33ce0a68cf28cdf0a74078866f0c0f1bc43034cfb8cde0a7267cc14d01e6024430386f10bdd198637b82130bca198232cc7110cb1182e366860a99ef186c36145f18c0e1bc436345e18bc217c230dc7110c3533d600a82cc99e703cc302812499e30e4464b81d8817302e40014cef85fa0b22676c2c10c23337c0af45f58bca17d2302c6110e0a181236cc5e10db133ae00281ac8d171b6c3454ce9801e000a673c0050005339615c8ce3814a0f1a31dc5e50c75338600680028a2707241ba85128e071c143814cdf8c5a1a06360868099bb17943064cdb848a22ba2f4c6310df217a266cc4310725335e12281da99ab174c24d84c699a7117423c8cbe999b0dfc6664cbf997e0492387c5cb08ae15e4093c4b1024e16e2135c4b11966049e65d86c2816f09ac0a980b7024d179e2f3870f196508561428214998f331c2254cd1854206ea667c1cd0351333616182fe86c30de42478cc906c2131c1848ccb88360b32473c8e311ce0ada664c46908d60b32336c66d05390d861bc8361098d331e1cf8525089d33161848338997b32f414e479787a608343cb436185da0d82661c24503b933062018cbe8ddf179436745df8bbe1bba65fc4b10c221c1436246cb9972047a31fc7050c7d1ab638286ac8bc7178c36584b08d331b3434c4cbd8cd632ee388870e8bff1bec2ff48db848e2f9a46cc8db11b20ada0fcc16304d207e207bc15501ed04f60a8813c9973185c14e85e30ce519e61ca86790bfd23ee20f8cb691f323e447d82b681f7055421180fa996f055407d46638e22198a65ac303063516f62e584870b7932ce2e585bc99631c143084caf8ba21444656c29d0db21b6c3384cab8d4a1bf637486fc99530bbc16b46b38e221aca34ec7110d391aa61c985db8d5214c42ed86e4928b07d40b64927800a0cea48cc919008a011c4a24919923201244934ca78026000a33cc6fb0d4518be33c86f90c9917762ee862e994b004419582cc9947323c35045f78df217da650c1db192e0e4a64fc6c10d511a9e36986a6993b02740014c9b872a32660ee8c978d521b0432a4c958022000a649c64d0c4f1be43134c9183ce076a329c6d30ca5323e37c8678991b024c03c46858df61a1231ec6e90c79071e1b881c70a21) (ReplayFast.packedGroup 6 0x384003800511990386003800f001a0014070801b1196011446340e181c20ac40a982b302ca24d2070c2b102a60acc464801b126a232400d82b10566029c42e82b1055a07da003c151000e054c07087aa82e309d414e400782ae054c003875c82cf362c32a4007800e059c47388e305620ab415982a5043617a446e80e10faa1efc10188c102e20024318863311b1001e46980070e8d1d76070872c8e8f230407087be8c67323c31382bf0156057a2f4c15702aa05cc00d80351181059e0a9815501c21de20b2c0a9014e1842070c8e711c60004158815702a20ab415982a502aa23740b280351182059c469801311b205d43a387fb0f16086c2f481710406031c07088d48bd3054c0aa86330c621a0431382bf02be0e840ef80be8437055c0a885e882cf055c0aa8165006a230446e88e711c6130c15884bf054a02940b3875d0f2a1e7410d84dd0ad21f223cec7950f3e05940ab8155006a230446e88e7014a059c3ae88e300020ac40a882a501c61f3c3ce83a511d6148c10b47cf898612fc67e479f82aa05443c0879f0206235a3cac16502ae055401a88c111ba239c05281670eba00042618151097e02a407588d501c61e5400d8865099a0efc1f788e88f2b130c1588157097e0a943b383bf07e2085a3aec15702aa21843ca801b0eb9059e000815102aa059a3e4c3c711da0ea43ce416591ba00040a881550f92234c0b281678406038446a820911c105960b9815702a205540b287230f02059c2f4c1af00ce01d4468416791ce238c15882ad05660a940b388c1001223640b886330c621a0431382bf015a057a0b3c0230bd205c20b2c17311ce238c00084c30562054415684bf05660a940aa80a9014e184446c800902ca059c46088a101d636dc46a80e307de133447447c985620acc009800703011efe00c88e711c60ac40ab815305660554396877900361efc3e481af0faa080c0c088dd0026059c0b888d30f9e18cc0558d8a8fab05540a9877902a21eac00080e10faa031c46a47c982a605443d581570f921cb2473c2b102ae054c1598155002e002c00888c111ce1cb43bc801b126b06043df47c980ea24e43e448e780160044460893502e6239a49ac00b00220054469801705620ab41598935014e07dc42ec18110b924e603388d0926b004400a80171271239e0088017002a239c49a893991a60a9415982b1055a23640aa81f711c207943c9493591a60ac40ab82ad014e006c0fb875a91cf234c15882ad02aa239a466c2b102a60ab415982a502aa233400b8011002a23640c088d3118223740ba87bf11cf1e2c05381f710b92336158815102a60ab415982a511ce24e4466800f126a06040ba87bf0ff603fc48e41d186fa07426eac00f034205b20d5c2f705b1069e0d382ab0355158e0e483750a21067e1148562833b10d41c9419b833e066c1284199833206741284dd38722374665182be9b9f0d441864d179a2e150a6e6c3570619372e1e8839083a3074403880969b930e8c6dc4dc79a4a161a144c49b051217226e2c30d002e0b341878d6f0836123c234837904a50a9e16c82dd091a0a9a6bacd750b31370e23882529b8305a4134816a9b7f0fdc0724dbd85c60af2153c415054d0bb619382ed04a536ee1d482be9b7336d41604db7877a25141df4db599460e4a6d9c4c302ae12fc0aa802d0016001c1df45d5802e09b427585d5059936c627a84f704da36be23a85ae9b5b156c1174dab88260e5c1fd4da988ce1c0c658863f0b36048c12481929b4f036c07c4da5892e0a242af85c89b470ca41864da184de13c42d841d783ae026a6cfc42501f136762d88d258a3a16ca68dc0fd0186148c1e1491987ee0b72223c447061d226e28a87e5051a140a3f2c5150a0d0cde19b84c78a2a13da153c2a71a490d861538d1a856f0a9c1b04253854e131a128c2a7056d07fe128829f04a507f60ff82a903f917666c4884e8ba7040c3f242a7923217642e982a70a09226644c889b0ae6225a6cdc2c10dcb1a043724d998cae076a308c611057d049e2458283024d365e1d18704915732ec2dd47eb8fd620f408088aa90071e8c403810910053656049802e9b27048c6c8c7f71b1f178430a4d8d841207626c5c681057d362645b81010fe9361e21983929b0b177c36146538ca60762682c4351a09360e417881f01961dfa6c0c573107135fe195830c9afb069402d4d7b8a420fea6bcc015059135de09a85e509610ad60f5815e854f17642e982b5054e06ec1ab8502871f0e8c1c74d758e0619ca6b9c431072935c6197830c852f053c36286c30bc2181c047829701e535be00b82c89adb0a2c0a14d6b805608d407e4d6980fa01dc6b3c1d101353596381866c9257050403e4929925624a415b4d63874614c26b0c20b03b1357e1d18a7a9abb107c07c4d5b82fe05aa6acc5df0acd083e1e9820e9a67003c0bf82f71a6532f665e85ba83df05f40f7816a9aaf07d46894d558722354e16f83c905b5354617e8d409a9f0c541604d4d8c5e076a117c22f0add0bce17982d89a9708340ee4237846e15ba6a4c4c909962f42107c20f01a5351e17582d89a8b0bbc16c4d43802a0b1a0aec17502b9350600582ca9a7f17fc0694d3d8bbe1c5269dc2ef05b534e620b856e9a6f062c0b04d35996a16ea699c093006134c636c85109a4f1b1434582e69a47)) (q (ReplayFast.packedGroup 6 0x1fd2216c5470b71084625f82ad1b3906ce25c82a50a361dba017c15102a61ed413b81570e621dec2c4825d005e1fcc11484110422161c0d981bf03921f2c27e87f0836716242c382290b9a054c0ab873102a21ed40a38d2f0cd61a7c36f86450f3a32bc3f884fb09fa1fb43e5848900d20d1426681b28423054c0a8808709720a944a782110b921ef40a881530f6a122c2e681570e62051c21687f103920dd469786750dee164c2b3442d82a2054c3da848b0b9a055c39881470b761c5438c871b0bbe34bc2b381bf0b261f2c2f184ff06d61fb2108c5cd02a6055c398808702a2051c2a285650dd61bdc65d8d2f037e07243e587f109fa16dc3de402f8b121dec1088587010e253c0a981570e62054421687f109c2138c3f587c5005e233c00e801b0fd213543e0402f82ae131425f8155005e135417e8927005900be0ab82ad0566055401a802f02fe33aa216c15302ae1cc40aa84d1099e1f0401a801b119d084626184b905620a9410883dd8b9214742b7421182a2054c3da877b010e05542ac85570fae039c06385bf1221021e25c815102a60a940aa85710f26172410885590aae039c04383dd04921dec21681010fde1f5c0668908885b05440aa80e710422124065890887bb05440aa80e7097e0ab42b885b1106222dc45888a5019a24342c58569121d021e2b884b9054a17242a284bf055a16c40a8814702aa10b421a842f0b1e1ddc2e985cd010e040c3ca8d83105e101436186b507b9021e2e6815102aa039c0ab814702a61ea439587d30fba031c10f827b080a0f7448686b90d66164466e866b0ce2021c078458f82a2054c3df42118f2612fc15685710b6205440a982110b1e1efe08781090aee1eea2c7c57109720a942e4854502ae054c3df858f0f2a040c395837506d61f8427d87d88b1f163c3bb47c782ae054439c81c910651efe0a88153106a040c3f145d382a2054c2e9479582ae054439c837506d620cc27d882a8eef05440a981550eee040c3bf458f885e10b40a3879a84771fdc08a80ee842315c425c82a50f2617242a284bf055a16c40a881530f2a091c11d82410b1e08443cfc7f302022132108c77b0a8a055c0a381530b9e08a420885650dd61bcc37b86590db234bc3cf879b0f7e04042448485025a1cc43f687ef042206fc280855f0f8d1efe0ab81510e7e158c0df884b09fa203a3cfc15702a21e74080873f0ac60dac42584fb107d1e760ab81530e62158c1b587f109f61fb22c7c249097e0ab42b885b102a2054c3c287f50b1e251a3c2c10108ce213a3bdc15102a605543c281010ef51e6e2e78229082236142b2479582ae05440a3815302aa20c43b088b70fbe1e6445a85cd08ce08a420885650de61bd436c8563116613ec456848906d6178a3c9c4bf055a15c42d8815702a2051c0a981550f7a172c3c7878b10621d8445b87df0f32122c2338793039207140df88b310c6226426884d309fe22d445488ad082200741b980690d8a0a5c2f0811501151e4e0a987df097e0ab42b885b1116e119c13281511062122c14181550f32055c3b085cb028e1e4c697871b19661e544598547116a133c4548373081e19d23cac1471a5e1b7c0ab85630ec11e4e0a88831091605543cc81570ec2172c0a382250452218c45a84d111660dd426a851111521b7420785e28f1f05440a985790aea17623c5c15102a615cc2e9c5d3106d0c5e49288d7062e24b205ac0b501f11e0615982ad02a6055c6be477985b20b7416f83c91ba5033e0a6814907a2033a3b7c51d0b911db606f849902810ede200848109610ece1d983b704a51dae194830e8ed3062c10d476784de068e0e681a2858f002c16345d59a3e106406e82a101f113e60d08dd5066a13dc2ea84f88ebb02c408481da8eb70afc33f86a70e8f0e941c945f98bf218aa39dc393195615ea396cda3091e0c3a02ec05f034a055c0a9800f00b90e3e1d18dd1071d1c8e1e98c9a8d53162c354467b87462402318c3d10bd7082464d45e982ae05442a0c35100ed03860fb815702a2054c2f4854101c2011401d88d70c62130c0ab8153055a13141598d090bd60694197805d1b9e001417f8007123a18ce49082e3118d03862f4854103ee130c0ab8153055a131415989170072237c684893f0c6617ac0d2832f00ba373c00282ff01c2001a2f5c15702a2054c2f5805e8c67245c01c88df02ae054c0a88631801e01742f5c30900ed17a601f8041122d1506479804511dd086e65f81da83ef056c4a180451249056e02380e38092245a070c94105c6232a011c121026a186c30740078986055c0a88153097e055400088e7000e003c00680230e5a1c8c39d80e10152029c3b3875b078e14fc2a085290eda1dbc114841104ca119c07187cf0ed6040c0918d590c25038e0ab81510e76055439181530e5a038c3b480c9120e242c0b2817309b903860118007001a23d40ab81510e76054c07f872c80cb181c67d4023800e003401182b1055a0acc15288f9008a23d2011c8e702a2054c0aa80e10ef21e0407f891d02aa0544070878102a61de400380ff001e244c0aa815101c21e040a98779000e03fc00288c702aa0544070878102a61de400380ff00ca003400782b1055a07dc15f867b0d0617ac2fe8023015e071412f815b0f1e01643cd846506de048c6c7808c83ef02b40fb879281c3) (q (ReplayFast.packedGroup 6 0x172208cc833109615dc42a408782a2021c08d811909fa140442041198236021c0a88119101a13ec40841198236021c01a802f02a2054c15684bf02aa04c4099878710aa04642d9413382a213ec1088844826316fc0a888bd09860ac40ab8147055a055423382650a3a15bc497813309f620ac3c1873d108609d40df82290a5a0a7409888188267099423382b102ae05440a382ad02aa1e1c419874110a609d40df82290a5a0a7440e81318c2e04c2043c035005e021c08d833d02ae054409984fd00f623bc0b1874500d620520b1c2ad097e349208bc07b022d04ce25f82ad02a221542d981550f0e054c08cc5370a6a207405f80a711e9021e2c48587067a15c4017815109860ac40ab85bf1262147448d856f010e23bc03d84fd122a085c1058822810f0544017892f006a22f40ab8119010e1ce4419806b09fa202a08cc15702a21cfc42584fd1a51021e1328467056205440a382ad02aa11ec043811906d6058c27e877d102610442968673026620220b1c26508ce0ac40a88147055a05543c38853082214b4339881d026732c4098c1fb014a048208cc15702a21cd427e8740810f0994158815702a2051c156815504ea01ac3a1871f045214b439b81fb014a1bbc30786170cc60a740d8824c806b00bc0a8815302ae1ea43da8725006a1edc10887bb0aee24cc2c384fd09f6046203ac1af00e900d60a98151005e00d404387ba82331e9403d87af022f01ac4774087897e0ab42d9815302a205543ba85370a6a1e9c3d880bf015623d201ac50b02a2054c3da87a9005e24b426182b10b1215dc27189330f46161c2df851d0ade24bc3dc852d0f4e07e426c402f82ae05440a98087005e045c08781090e4a00d43db81c906ea04c408c87bd04f2047208cc13102a600bc08b810f02ae05440848725006a1edc1ba85d1028e0ab425f81330ac61b742f1845b08ae1eec08c87b08267054c0a881550eea101420887b30f2a1ee2098c153005e045c084810f02a20ab425f813104ba095c3dd87a70a6e16ca098c117005e043c084815102a611f43de847b0f5e14043d2827502aa1dd423c87b30f2a1ee411481570e4a00d43db812f86ea07240a38cae806b00bc08b8109021e05440a9803508fa11ec3de84fb0f5d00d60178117021e0424098812f02a2054c10887bb04ba116c2e681570e4a05543ba808709860ac40a385e309621b0c385863919ba1a242cc852902661eac00e82e90572058c3dc84d10ade00d446785bf0b0d058e294815102aa054c3ba84c3097e08a429580f319c61ec2099c529026205440a982110f76055c39281550eea0ac415684cf09a61ee43d082290a5a006c0e28d0b0f4e03cc0ac80a5040104c60a8815502a61dd420784110f56133c3dc412f822e0544017810f0212054c10887bb04ba17340ab872502aa1dd40438147094a0dac1b987af0f5613ec27f84cf0f7a1e943dc8279037e08a465e412d99ba17d42c8412b8b7e130c25c852507f1049e1ba83731066133c4134117805e05440a98117020e1ea208ec5bb1a621c5a08dc2ad097e371a08cc5350b65045e086802f82a2054c0178831022e22cc08c828304fe1ef427e88968233054c01787df02a220c408b88b304223624132846702aa1e6409388b5082208a40d681570ec2021c0a381190f7a122c2dd87190e36178c697836b037e22b427f88968233055c3b081511062051c27e84fb112e22b40df848906d619d208bc155005e1e6409388b5082208a40d681530fbe055c3b081511062051c15684bf056607241ba812b1b1216cc08e811904be098c08b811b113e221467c801b10c6058c0d2411d82a220c40a9828303661ef208cc12d06ea072433a829d023204742f9860b0fee04a4077412d839204b2095c1c9082208a4132812b025b04cc098812d053a17cc305823a825709942338375039210441148675096204bc09585f50fee04541154127835a00bc0aa879902a61f7c0ab876102a220c404384c30562051c15684bf0e6205e4112821f0446218c452889f09a2156445987bd06ea122c13d85b30ade13546c485451152119c207812684f705543cc81530fbe054441881470a5214fc29e88af1b1211842058d74835b00bc0a88831010e054c15684bf0b9a22fc6928d8882f300bc13d87310f7e05543cc81530fbe055c3b081511062021c0a382ad097e0acc14e866d19f617cc30585930e0618d445487c510c6006c36088af0f8216cc6c484cf08ce19dc0bc88b302b20dd42718091110a012c0d647c5805e09ec39887bf0f8909ee0a8883102a60a0c13d87bd0ab22292398c153005e1f7c0a88831055a12fc12f8265113e1cc46c447c582aa1e640a987df02ae1d840a3829d0b26135445445938c1617cc20785928f8314a429d8d8908ce16623dfc1570ec207140e4886309a222ca3cec151044a13543fe45b789860ac40a8871b0e1a16e42a2856f0a5214ec2db4795898612e415882a50aae0f723c9c15102a609cc13c88210edf15643de4105844a071400d829d00ca17cc08247318a7a16ca37bc1510202055c39f825b098634741178785109e14a42cc869f0e11156626184b9054a15643b7822e842f0ac415282168d7306cc2d9469f8db2158a2dbc599109d164e00e83730b2303cc082c115012100be082802e80cb006c0e2806501e500be0a9802f0422) (ReplayFast.packedGroup 6 0x213c27584ed107a017c02988ba818f055c0a8802f01fe040439f81bf0392203c0d284fd02ae054401780ff02021cfc0e481a5000e054c0e1880309da06142c380871292090c4a6407582a200bc07f810104b61dec0a38153055a12fc03a84a3095610142058411081e2124423813310761e543ce87bd1a5e16dc2b8878f0a7616ba03ac151005e03fc080877b000e137c0a980c7043e08a411188210266206c2ac87bd020a06143c2878f0cee1c2c0b284831092156c03a86f7034905960ab8151005e03fc080873f028e178c1ba80750349041626182ad097e347429e85210b5d031e0ab8151005e03fc080873f04b61dec00384df028e054c3248d2f0cda0a7432086970db21c346588593035a04140d881650cea1e1423287eb09d6031c0d24165805e03fc080815102ae1cfc12d800709be128428781a502ca06142cd808709f613f4694883e82cb055c0a8802f01fe040439f825b0ef6001c26f815309da13ac401883d00a2065c6878165063d06c60a380ff04b619b40d686490db217840ab8151005e040439f800709be054c046805100a6200c3f584ef00b206920d6c15702a200bc07f81010e7e096c00384df02a60dbc1ba87eb034a13ac2778185100601446d440ff805e054407f8830815705440a9802f000e14740d680ab020604c43de847d0b96055c39c845d0eee14a40a381550a7614f405f882d102e102c0548223036502ae01781ad0eee001c28e852909be055c0a8814702a6055439587a9026211fc3de85cb036214ec29e80bf0fb61f3422b840b044602ac0d9c905086e10d447f83ad005a1ac435688d319ba19cc04280f2836305440a987a9050611fc2e9878b08b606c42ca41ad800e1474294802f09be05440a98109021e04c43de857908fa09e40d687bb04ba165c0d8c8ab0e0106b60a8815502a61dd429d853d017e1ec43d380ab120906960a881530fe20404425413189720a940984133805e04cc45a4185805e05440a985d882f3130c15882ad097e029405480a703f60f0444e415b82021f42099c15102a61e7a095c02f02a2054c452881f02061f4a08dc1e70bb60e4208cc51509ad00be0178916822f1724071c5150a09031e0e48375195a016203ac515000d01761ab831080b30724287403583920dd4374402f8076001c46b81f7005b0cbc187400782a600bc03a8007030e055c4968917031601644894007855a001c0178157097e00b42d8893300ba00d406385770ae61d92063c7630af21dca01ac02f126612fc15685b1000e245c49684b9054a17240ab851b125e162c01a876280bb00bc4998007122e055c3b08035848a246a016c02d02360464188800702ae00bc15882ad05660a942df834f126224840958771079e1494494402d80ba01d415682b3034a001c0178035001e245c261815702a613140fb80411a1223bc48e85e9005a18cc17f875e806b00d423f857100ea012c003802f02a6130c25c82b102ae0a940aa8277018e1c7422e825b0246183c30d86630d7604d4125843b018a0e2c08d85bf12620fec10c8796818f00d423f857100ea0ab40258007005e12fc0718dc7018e117412d8123087a1aec30740c784ee11fc2b882b102ae054c1528117087a1afc2f28135018a0324063872f0e52157c10c411782ae054c15684bf08b61ae439940e3805e038a02ec0750096001c0178153006a130c25c815702aa1c843a587530e4e09dc23f805d08ba096c09185710c1e186c35d813508760314064838b0ea2046c2df83fa80eb001c0178917125a055c15684c5097e0acc46b81a9031a01d419c83170e9d01d60a9802f000e0acc15681a9125a245c46b818d02ae1d2c3a9805d0ae21c9c12d845d006a11fc0aa872105620c0421e86bf0c32048405280a70e9214740fd405d82ae0ab425f85b1126615dc3ac4007805e001c0ad892500b70c4c187400782a600bc496891702ae001c0c3818b031a244c46b8059801e016a003c02f122e045c0a9802f125a245c01a8157055a0acc00381a90096342448e8059118e017423f81ad0602018c03a85e9124236f433e863d0d92061427484e702f21fdc2fa86be80bb00bc0a98059118e24b40ab82b3055a001c0d48d09123a012c48b84c3098a010447785e9124218cc17f8dbd0fd219f436484e909ce119c6c9825b1151016615982ad000e06a40d2805d00b200b60ab815502fe00b2003c02f122e001c09941af803a220a003c15702a2054c0258d0900b600140038541035b01044774007923a130c262863305fe001a03ac15702a201d20bcc45b0aee10f20b1c17f02d10176017891700ba04ce01d88d680bb055c0a982ad05660172032c22500c904be2b484d6823300bc48b81178092249201ac117006a00bc2df89310996245208bc11b0069021e04385770aea2142043cd81106100d60a8802f126624b401a858b125e12e4152816302a200bc499892d006a162c49784b9054a06b201ac151005e24cc25f82ad0b62021c01a884f106e15e412d8859022e046411f8916823305440ab812f0e89045e0aa81510f12087c11488250ab2215a043c02f02a2055c15684bf010e16c4499811902f2213c41b87450af2216427e84fb0266045c40a417982a2021c0178933125a12e4152858b125e05e40d6c8310ae604c441c41798972054415281638aee15d442881318a36)))) (q (q (ReplayFast.packedGroup 6 0x107c05a4151802a0eec1654147845a369a099c48d1b5504c6143876c825b105c6d6412b8712075a093c2391b3d045623a8da0820b108c6b540e7846a03e2063c51509b102ae1bc82c8811b114c2598450810f10342b2407588da16ba02cc1cd0375015600781a102d101460e08510806b073c14281ba805f08a42b2400782a2054c00384df005e01d40288109021e02ac3de8087006a1284252847b0f5e01543dd825d0b361c2436c815302ae054439284fb00b21eda02ac15102a600bc05587bd0afe0ab425f8054810f0ab425f85710b1e015609885ae806b05440a9802f01561ef4043807500a204240aa810f0eea10440ab87250b9e001c26f8147018e0a3c13a87a501ce00d43dd859b0e16178c1ba84fd0f6d00d600380870b9e00bc03a80510212043c0a8815502a61dd420880c7051e02ac3de80e7020a190c11e829302ae1c9426f8147011a1b1436c81150f5a015401a880280ab01540c94115811a137c0a881530229039e0a88153055a12fc22d84570f761ec42bf85350b5d031e0a88153005e021c03a80510212055408787750822055c39285cf000e137c06386df01ce200c12c81c3020a12b422d84590f761eb408ac4eb0a1e1eda082c70d09be05440a381530962166c04687ba81cf054c0ab81510e4a051c07384b106de0dd43d684ef0f6d039e0a881530209031e043802f00ea0144084815102aa054c08787750452055c39285cf000e051c0738803018e041622d84590f7613c43d640c7805e054c0a8807500a2043c0a380870b9e04240ab872502aa1dd411480e71006104400384df018e1eec01ac4ed006a1eda073c259038634ba063c087005e01d4028810902a205540a9810f0eea08a420881570e4a173c00384df028e09742cd8d2f0e1607240e185e30f6e200c1b784ef0f5902ae043802f00ea0144084815102aa054c0878775045210440ab87250b9e001c26f81470af211f413c80ab0f76116c12e859b0e161c342f18d2f06de0dd40e187ad0f6e13bc40140ab80a209e403a847d0af2021c017810902a205540a9810f0eea08a40ab87250b9e001c0a380ab08b21eb427584f10f6e200c0e48259197902ae003802f00ea0144084810f011a09e423e8579010e05440aa81530eea10442e781470ce232ec216408d82a6055c0a8872506de0dd43d684eb0f6d014604385cf00ea00bc00384df02ae05440a381530eee1044114808d0a521474063810308ba1ce409887bd08fa014400e8373020a039c2f1829503861c2c2ce880309da174a028c07502a2054c017808d0a3a031c08181310f7a11f40ab873908ba14a404387770822173c0a3805106de178c37a811480a301d401780c7020605440a98007011a147409887bd08fa055c39c845d010e1ddc11484110b9e137c41480ab01ce13bc401826300a233cc05388170da214e441640e782a2055c39c814710661f1c1ba80e68157054441381570e7210442e7801b01561fe2063c02f018e01d208ac547033d023603a802f021a05440ab8739005e001c0a9808d0f8e070c0df8803101613bc414836f09fa049a046c07502a2054c3d4845d02ae1ce4043802f0eee08a42e7800709be051c04687bd022a049c1b7837506d620a4419882b09de13ac27f88030ba6202c131859b05023592093c02f00ea05440a987bd022a11f43d4845d010e1ddc20885cf000e137c26184b90562051c15684bf054a05542f1870b0cee174c2d785210a4a05e411580c504320fec6c14115855a12fc2b885af0f1502ae0a881570e72051c26980aa820b00741b980e7825a12c2046c07502a2054c3d4845d02ae1ce4043802f0eee10442e7800709be051c0468515015700d4419408d805e01d40038151094a137c046850f0a2a20ca046c151085e054c3d4845d09be0ab425f86d70e0619dc2e9857f0b5d021e03a802f000e137c0ab8151028e054c0aa808d0206117408487390efe20d404384d509a2209c09388330f8e103c2e885130dba164c2f1821f08fa1dbc095408780ea00bc046810302a2042441a81550efe055c39c845d000e137c0a987f90036021c294851d026202ac3de85d30f1609942ce88cf0e0e181c360882d0a3e36ca043c02f00ea0234084815502a2040c3bf81570e72006c0e28835000e137c26182b102a615bc0938105012201440298803105213c42e985510aaa154c29080871b06039c488410582a2055c39c84c3024e05543bf801b038a089425f85ef0be6181c34486dd0d82143c4168833099e209c20782e919ca03ca07fc3f705b502360178075011a031e0a88153021a1ea2046c075022200ba044c411045219ba03ac15300ea1f7c017815102161ed203ac02f000e137c0ab815101fe1dec080873f018e041403a829104821e4c0998411011a06143c286770e0e1c2430385e102ca03cc08a803f0111059601780ff020205440ab873f0ef6031c08280750522001c26f8241011a1e140c286770e16164c41d87090db2006c3fe84d30a260692046c02f01fe1dec08080c7020a01d43c98133082205440a982790f7a09d4407823d02ae1cfc12d800709be051c27e81a506ea059440184f1107a014c23281970dba17cc34c85e3011a0c741a08501107d065e0ab81510a261cfa0b2c37500a2064c31f86d70a1d04160ab8151005e03fc080873f000e054c2e885cd034a) (q (ReplayFast.packedGroup 6 0x2ba23bbc35d14991dbe018876f0eee0124018876f0eee132c3be8b3d062a2cfc2188dc90a362cea3bec52116791dee2908c408eef2cd42658b670a361dd65b283a30ef20d740208a0e8ee7010451b476f8062011c022877107461dba3b8cc150996146c60b476f8ef20d743b6c03f14551d962658c3e8ec30d3c17582dc8e9f07a4065470b8e1601240218a168e1719f450d40318d921c2c01846ff808e17e2018c0310e9e1bfa059c17f05ee02cc3b082d28e171d3c385472d808e1562059c17f1a2602cc169470b808e1c02018c6c900621d3c385853f8b6e14fa385c70b00631d3c39686c900622f643b1c049176900c6018864f9872085e0248bec806308242658217009200f401889cf1a5a0d7469983c905b225e416f80eb1a0e03443018682842f31fc6088521008200ec6408a4913d609146968d3303ba0f244c2864f01d6085a396c74f0e5a2e9c0248b88800b087c17b80048ec3049c26e475f89962aca3acc03f13f11d3e35f87388b3b16745a247398e721d1629187438e7e1d04265872e8e83012459e473f96ce132c591472b8e562c5a39ec2dd06ba00fc51b470b808e011438547398a461cd402384cb0e6f01145d94735808e1cc2399c35d03551cc60228c168e5f012458d472d926e06b2018c049008628b2002c03100091afe1ce86be8e5701245884729958602845ab472783d22e82392c04515cd0fde1fb8d2c8e431774383471f82e62b54169817512b91c761ae89fe829f0e940a7470d976a028456a470b95d202846084709872a328c15e4707874a0bd2381c04516291c060228c108dff16dc2aa46f987da34b237bc3a9150d1ba607580ae8dc3011c2e946df808e011460a46d786260af2364c1ad069e038418846bf869e0b7235cc3f30d630d6c16e46ad857a0b7c6804031883200c2354c3f306b20b7233ec041170d19de0208b348cdf08245e9466d96b200e44f14663807626b2329c03b13b118d61d286348c9300e44ef46418082010c5f5463f80822cca31ecb430c7301145f4463586ba1de2319c049166517a60248a82819733bc16086830bfa195c06541a58bd2069217ac6ab0d060bd2315c3a506090e4e3408c9f00b70b0402d83928c5332e4688460d848e303a262c10d072912fe000834f035a0c3425f84c50f020cea0d2cdcf06a206922fccc39013e2a422edc5db14b117c61d383928bdf2bcc04e8a908bb7027456045d9968e028456045d3808a2faa296c52d0142027c52845bf80922f9a2dbc049166d16ce023859d80922cba2cdc3d11b2d1666542809d15d1165e2668ad48b2b2af404e8a548b270124572459196d60284565458f95da028460e4589951202745764587808e157a2b4c56917f515d61e886f88ae7295404f8b248ad3027c540455f80922cc22adc0490aa914fe5b080a1158914ae29f809f0a5515662ac809f013a2c1a2accaad0142294a2aaca5f013e2d822a3cb09013a2ac20c1c65702c2060c0ed454194be0274562453f8a560284527453d8746361a29ccb37013e295a296caf5013a2a4a295ca61013a2b1a289c1d904122ed2282c039166113fe02289a889e30e8c6e544e3874a138a277c3a507462ae2276cc9303b513a61d38dca820f0e9c05881070725139e08d8b3a84830e8c12044e387462a22125c3a504950c961928310899f133458d44a583ca057a251c2431b31119e6018b53048630b222dc1e503ad115e2668ad888a7079469b426384c6048a228cb1f008a2eba217cd3f0c9d10b62c58d6287f72b2c04e8a6487f3295c04e8abe87cf298c04e8ac887c303a4057411b8746046a12ec3a304b90f163518c9b0bfe0f0e08580d2868307ac1d38340876f07a405743ad8cae1bfa1a0c0af0bf20ad212bc2e31b75039e17183a304ae0afa018c093000200140738030864b024c192849300ed0cb61d183a5154d0c960498c8d00ee0a2e1458140863f0d5c6b8431788260efa115c04704550c163408c9f05eb355415f42ed94960e8c52442eb86220c3424686e085a7000417b80328567195464842b188621aa2153c58b0af50a560b084e90d9218a2149c65704150a4664b8390847b08f451e428f899a290a143c2e30c210a162668a44816f02dc0304283899a28620e6c2430ed1056e0c58cd2821f0c940e641038206043c3d381091035043e087815a82071f3444f8103102d059e121816703b5032e0ec80cb015d0a0625e84c1078d08b611680f884ff0f8417a82da84f7057c132c6530c55097e23685aa84bb36d415f425b9a2a14c212cc0491449095e33f86a71b95046e0f3839102361a843138c8f02c2139416042418d02327c120424b8d561a0c120c39105a60afa11fc2f507ce0b6a11ec049145108ee16f80fe846b01240238a08845728ac0228a0e843f0bdc16d42178bfe0342108c681193e0b041828392841705bc0ec420183ce36320fcc3c509760f0a0fbc431062a37220ebc2450ed106ce0d98a2e839b0cb412941c383ce06fe1238435194106ce0228a10817b02f447d80c083630c341888313085236e202dc42900b506b61a7830d034b0a9c188414f869e1de2044c14d011101960a78064833f107c68d4197829a18320c9c47d0be106160a6879a82f30d9c1db416585d60bb20abc5cf045502ae1bb80aa82ab0ca43964005800a36520a9c3650fcd00be208802e816b) (ReplayFast.packedGroup 6 0x146c0b342938cee08d6021823482cf0d740b3877907462cea12ec35d1a5a14542ae850282cf01243ba411384ba0af407f8919013a044c0b385210a360a4c1a782b903f213ba1fcc3a918f90a4e16f8be5156e32240f283a90c2205d417b898884bb0af407f82df0226059c2958b2503ca146c5b583a90c2205d417b89648227059c290851b07f2097404e891901fe044c0e18307069e0a4a089c2df0226069425181e50e0e195c01f81db048628ca089c15903fa0ae40fc808d022607941d28707114617f432b875c83870e8c0e143f98a3614840b383fb013a03fc16f84bf0a260fe40f2870708a6195c66b8b3a87f31b241fc451385be2dc41d181e70c2205d417b8966897f2954594845316590fee56686c907f207941d287070bfa177432b80af094a076c07482450e3d0fe62a083fb08620e8c0f38ca1048a0fe2183c1e5074a06fa0b3c2b9057a027407f82df060e148428d81f9097e059c27781a5008a00fc51644ef811a091c0ff872d008a30442c78437075222ba0b3cab7191207a41d48167184112fe2958b6d0b2207a41d48b37057e09146a64307857a03fc16f89190a42146c1a78306894700fc4fd4453874a07a438382bf0cae19fc0ed86a70d9e1d1c2bb8d62860f027415c81f9000a02341838453094612fc1d281bf03be07a401c804713de37545d444bf886a091c0238ab1074607fc45744a38226011c64381e91832128c3834113956a044c55d445388a613bc25f8b65166a07a41228d990e0d13be04e8a5f07f610c41d181ff19b6295a229cb6907cf012459f430789de0f9c22981bf060e011c0f48c8288a732140898c8a87cf2d8c5b7845307cd12fe1d2845388621d6a183c047155d0af612e8aeb057a010458381a514090af60248aea84bb097405180a50a360bac14983a30ef200fc1ae804714050a4e023854684bb148428d86c904ba0a4c38386570e3a2c240f481db048a2cd2149c54107f60e8c3bc804306ba0a4a12ecb0d00922bba08dc43504b9044e1d18dd10a79032e0f481be800b1e240028113177e1d94089811b000a032c1f6873c8237044c06587010226032c08d84b906ba099601f80451455044e02380ca8063010c51240058062056426f82b9097e044c2928113014200c4065811b03ca073405282650c9a189c02384a502c22ecc3b6819102ea2734002897684cb076c0ec824715de08245dd41138d92044c08d80a50196028c062803103ca07341328c1f09961c32132c0310196046c0f281cd060e1c1c60b8bb30cae3582089c0310196046c02381e5039a30441d281bf0a423062065c0cb0d7e044a065c59d0062046c0658265057a14942298b3d09962c6a229c1e50316075c67b820916590af629180ca84cb032c0508abf00922b12089c6c90197032c089864e831f099425241138236063c01880cb022630440f2818b03ae33dc640820d04b3148463f41138196063c0218315023600c408981e50bba195c22985128227012434186ad1459032e0c7811b0972032c1ae81130423190451b411380860962065c11b074a00c40f280cb06260c6418a870703ca00042fe85dd0cae02c40b081d90226061c1048061137d063e29f859d0062046c0f283a5059e1c1c2fe85dd0cae02bc229816103b2076c59a818f04e60c5434882bd049a33bc23c86650a9e101434683de8237046c108809f11fa06b408d8211013e0e2c37f8a588423046c10885550a5a031402382eb0bf115562ac87850aa9156608d8211060e174a2aac21102360c1c36485ee89cf2b8c04e8a7e8423046c597811b04210e763648b44842301240208b45034a282a08dc11b073a027c2aa86bf1a5a011c3ac411b84220314175811b0aaa01142738c108aab046c0188555013e149428f8a6714ca079c0eb85388aab046c2ac86c90aa9156608d85b689cf046c0238538898b01142b944c386a20b72108c11b04221b242ac42118236011c295420b898a083a08dc0310422130c105820d07a60c1c0228d0502360e2c3c28c190a3a3052261c4c304220c1c2cc84e70a3a0e2c0d6834f05d61de404e867a89cf0e2c3b044c3808a084610584cb04210a4e4fe809d13e908461058031052608442ca83d309cd084628e821105261a4459f4293809208463c48b2284170844183820b0e62082c1c582eb013a130a108c20b0422082c3a042118d922d9a105c0310a361c24105830704220a4c3648c148423082c1838521006208441d181e70ef206fc5ee8351007e288a108c20b060e1c2428d8c150a3624ec0d6420b8a361484018878b04160844149c3a303ce046c1e482db05be0afc30882930d0508463648b64841700c418a869116e20e8c0f3821119da1954105478b8a422cb434886c916451c2602280310a3614840ac84df0572012425f87088f130ae426f803102b212fa384cb6916ca1a4e0f381d68d2310c415e430788660af618a8709067a0c1c3488693191e1a9c15e8d5307291c2616c82dd05be0f24384478795aa02745374785818a0baa3c1c045143900c636480310f031dbc023872e8eff01145db429187a60a446a5476f97660114591474f874a1d3a0a7c041176500c6018876f0716053c3b0852105d6027426584c3920606b225cc3a50ef10bae1a781ad05ba0bac25c84c31af51c761d280430ef2012438e46778cee283a3beca030082))) (q (ReplayFast.packedGroup 6 0xfc0d288f10359060e0228bba82230f4c0c186551a96083c088867884c30af439a804504c214746114261808a0824682803f0792130c518420d81b204a41e283d3041a341428e82c081b313841c783a30252011c13087350522090c06c4261874609841e9829107221c1401f82430d460c4c2ff8dcf041e2872130c26105260af60228bb88527033c1048045030a2e346538a8a84c309841498bb884c30e8c12182bc84030e8c130820085270e8c149820089c30e3c1d18129078a0f4c148839104861a8c5d885ff041d0f160228c0c841f042c107438f871e1b7c01f8045034a28ba1c7c12918ea132c5ea41cd839a2ec2094c04702510bb60bf800902d504a6290812905da011460c42ed87161d84160c045181d06761218c0e825304a428d82c1071606741d18bdb041234141e48d2d007e0bb20cec247086a067401f86ab0cae07741048bdb143e0d7469682d907920b7c1c742c1848e318c1d1819d0d56195c0ee8209179d04a628d812907161e12094c247086a033c09482c1078a0674653832c878b031435286ab0dfa195c0ee82090a820a9c5ea42c18582091c0ce81bf0d56077c32b8dd503ba0824183c039137904a612381290412077432a8c9f033a0b061d1854682532ddc0e18bd4819f0f1409480cf060d04a609480cf078a0b0205bc001016d12a60238bb2819f011406784a90a421382254c4a90252132c29644a9819e04a4254452d808a2ec2254c045095114ae2668b7289cb0114602442f86221614281405b8d561a0c1d1805a878b1484067410d87a208341e28111021a10bc6a543c587a20f141ca44e1899213345dc44a98a423032103c4cb18c9033e25484cd040e033c59644b9981e012463344a98252081c0678b5e848314cc27a4207848212a410380cf0092118a120c4a9040e09040678113099a01041ab8a068953081c067812909ce033c1208207025212e40894463899a2c8a103c207019e133a1e6cc05072700f44e541e38862078a18ec4c917850b8608d8a4484fb132c6064185874a07a4678874f1a460f3432a864d0bf61a0436380b1015e0afc297846506da0612120c27d019e0904266859485670124591424184fa0b8412080cf09922d2c28d8b490b360c4c0208a0b009237345a2424185c2091413e80cf09921334159831d099a039c120865503b6077c0008b0f1ab6257a159c27d05c2091406782b3099a132418ec31d0a362caa159c24105650c762668b28860f133418342e1819e0b8458d430789922caa170c4cd04fb04a4067827d05832d742658b2084fb04a406782070a362d6c1d18b2102522d0c1228205009208245aa81dd04c30e4c32a42138a362d72103c129019e2cca102ca5d013a2b0a0f1cdb51a9d07861ab87e4836b0d5c52340cf808a033c0da84cd1775072e34186ab00b506d60678129181d06561d18392819f0114067852b02ef13345d640cf808a081c102852b019e065412384350f0e0e943a381bf0d461a9435086ab03c2078c37e8c8f0cae00fc01c857d03ba09f412384350e76173426482bf0582084c17182e108c6197c32e86590cb6011c2f986990c6e191c38a808b063a05dc0da8cb309ca138425481cb0cd5081e102852b019e06541838786840b13342954195848e10d429e8631008a146c5dc40cf808a14ac0678195074606fc0f484cd0f0d06562c48047182a00fc517811b86ae044a067c11b048e10d431880cf176d046e1238435060e070c2c48631176d033e21a83d1072a1a9437e82470af6163415386ab0cae076c1308d2b0b961a8c2ff80cf1a0a081c10286310236166c023803f01ce0b8401c831d0d2a1a6c34c86450c7617d43218d2f0dba06d40bb808b032a1434325452b825218e4094852d0a7214ac2a7809d14ea146c29f454f825214b42a7452b825214ac022812918162ec457383a3041232640ce452b813a14aa2a7c129008a10d4573853d0a3630322a3c045181515063378afe8a7f132c554453d841a1c8a29cc1290a7201141a745398252044c1ab8045007e28a2296c24704922fa2295c0451505139e0248b5489730d5c0208a0c869f011c60242eb886a319a108c4cb099a2aa2094c38b025102de016832f034202dc6ea412981d614b4094813f97d624f40d64129800a03ac296852b042203141ce82eb177e1d9406282eb04ba04fc0948a36827f0bac29086a90ef607fc046813f086a0d3a1cec0eb0a5a0e72018c4b906ba00c21a7c2491061084627380eb0a5a12e41a7835d042114b607585b289cf03ac27380450bb514ae4a581ad187513be28a84da897f0314051420b808a2ed20c1c3d30c02327c10541678bba060a089c3a5061a0c441898429097d03ae27784cb01d6044c0d28167007e011451844ef81d606942778513807e1e0a277ca0700822c6a25fc6fb0e8d03ae3c0811301d6132c25f8c1681d71e0408984cb008e1d02068c0eb01a10b4e024803d136d03662658bb2816702cc10f817f01b20b4a25fc04516cd128e0238b3c82cf2cf40208a128227044c0628167014a028a229c20907f707940ec86570e0d0bd601d899082cf044c06282eb05ea059c1fd804718210fee02282f582ce14e42ad81678226031417582f502ce146c1fd83a30ef200fc023835d14550fee0238c1485eb01140b342bd99220a4e32b82f482cf044c06282eb0526) (q (ReplayFast.packedGroup 6 0x9c43e1810104aa0aac246849110ee22042a485bd0e261c646588623026e04d40318069018a0334064874910d61e3404b822d0096029408f414988ee126c2478495110221e443b85790a9216e2011c1350c3a32c430d85cf0296008c09180a5077e0524338840d082221bc3c682c301fa21c401380530e9105261b3836510de0b0c43841438a7615ba056c0c504de099c136886d04ee04d430e8cb10bca186c2608363097a09c43e1814b04aa11940118123014a014c3a48389070e0df443d886f10e617440bc867110ee1034207887d0f1a14ec11c83f1078102a60808109100221e424981428103095430e8cb10246012c2f2861b04de09b405683a1014e029415482ab010203f4013886f080e049c25885d110f60e24054847509d6166c19d412784de09b41b1836d06e221c443d80f788ea13ac6a8833a8103130421284230832026c43e886f10ee00942e7885b02f2089c439866b03a206f4433406790da09dc0808149055209541558135026e031403180f901ee049c68684c107fa108c43e887710de173c066886b00ce1d24012809710b6012c11381230c26185c30c85df053a05e42b281bd10e6152443385011101019e2e7806310da09dc080814904aa019c1b988670ce632c409180810cea089c01a885a8b5f0db43398cb10246012c0298557812e1d22054c0a7015a21c430e861b1962048c025809b004e0b1c437836d0576101c48f8670814f029c3c680a910e9029e05680a70f2104e60a4836b00d2122409c40b581aa02d22a6c37f04a50c5e23885d705860dfc12983e9062d08e621282390add11a62a685b8868b12041a2414d829a10442f143dd89c211a41cb8381061a11221eac557082e125c1ee437586ea0f520c6c18d0b5e30240c889ca831b2e7c4d9818d170916be0c5818913c5166e1d082df1a8116661bb8cc48b2b032407845918a2a140a2c7cda30ed60adc1524589865616222b0c37d03a90f3e56d8ae1079e2b7a1a5c34b04a5141e01e8b8683a7074c28344e3809230e2100c20117f60e9c540448589c62ffa21ecab103ca30f217bc2f701fd0a664d483a3135d088e23d8365087906be26689b280e302640d7806f00e21ffa0d7c80500da21a20b8c1c102e1065e1fe84b5098205341e48197014e02a443c886d10ea21bc43d8479021210742e884b10d8621f430c8cdd0bbe1a241148123010e012c2c780f107ae0b9a0cbc3fd0982065c1118019035e224c2ca85d10132026c02586db090a1204403806f112106be00c83fd0982053423c82990da612c4025861901361bbc0d7874a853303a42e88887112a042420e80bf11ed088e1fe814d0ac211e411184b10ba20a6444381090c09088e30c8cdd0dde03cc111886c8ac30ff425a814d110a21e444588930446174430280f30202182466e88030bc205e40a1889100c601bc3a983d58392023a0cbc3fd029a173c114856101e6182c30386f50d8611e4445808707aa065a2b0c5cf0ac20f241fe84b5098200642c7804b0db61b4c2428481100e1654448806f0131163e0a680190136163c2c8859508ba11e42cc85cf0ce632c42cd80a710de00743a4459b82ae031406481210282200a2ccc88f003a1d5a2cac88b003a1d4a2c8c591111a0dd43a64591803a0dc43aa458f911200743a8458d85560abc0fd438f85f20b22003c49505920ddc003838e8a9f001c2a74437800e10da2a0c0070a81138600384e0821f001c08743b3800e0eca0ccc0070331066e003819a82cb001c0b24589800e37121b0c00706c10ade00382b68ae7001c66a4253800e094a128c00704a1156e5b98559899a2e122aac00b00050ab619484f282c7145427a40e18012058a003c0e1000d063e0f2818e854b0ca4164428787460a1a127c2ef01fd001e15682a5049e001a2a7c3b50772094a2a3c6610ac911662fb86e8845f108411740bb883e02ea0eac1d5013510de209847304a510ce16483be85d710cc5aa82eb18bd10ce2198c6f086e2d5a219c43308622d7a21ec30308b219cc35e843c868b0b441a240d781ae000a065c3a7019506b610f855303591506234849104a502ee05d80f88a7f14fc2a08433086a316a2a0cc5d086e315229fcb5316a210c45a7416b802e05aa29ec46b0612113a29cc539178e2f2c1d38a728a7314e46af8a768a730ea41d28be089e3145427b84f304de11cc2d744e188d2104c246825288970c34225410d821a2ec226ecbb3008e2c6a1e2c3a31ba50e3e16582c90826370a109c32b059108061d186f6830b13341008209071e1b2410984cb030a0e8c067804103620d5c65389f68787033c653438f8402082406784cb0d920e3c0c28ca715050e461ab81b08403133410086c907210806100821389961b2406c82128723036458a438f981a0b0628d8c0a857b132c5d1421384262d6a149c4cb13cd0a460208b8484c300ec01b8a28841f033c001420d85be1b5a0d6c17f05ee1372086c4c91771039e2648b7e81b3039c06c84cd021a0af2073c51b01cd04a6214805c81cf03641e8820d025213c407380450d461aac0d6896a841b083406c41ad8bfe195c10481ac841b00e409483d1019e13c402286a30d5617fc32b81ad0412339c4db41ad87860772094c4cd0efd04461048d0481b30364094820d04c204440d6820f048612a2107c1110a7a10cc39b41ad8222) (ReplayFast.packedGroup 6 0x1f0c133886d04aa0a7c25a83fd08421054211822d10fa21dc3c682290046018c00d8cf301e6012c029860910e217841ba887b09d60bec19d402381520484309860701de1adc06281451001006e136826f08461e34210887d0452173c20a887704e21f0c11683fd096a052c133886d04aa0a7c031801b00a6020c042887100460484377810110f220040a080c502ae120424188731102160429e40238c26185c6588607053a19cc35b827509022004433807310e5006e211878d0036216c11681250c2a17843fb84d310f50036138826f04da1f0c0a5826710da0954155829f004e1e3400684b507fa108420a822d10fa21dc2e782290046006404d80990096049430986170c0e1adc400806d10ce09d40b8829d10f606f4269885a804708a42e7860519e6040402580a91002026c03681410052219c062885b04ea06f4044400d84da09bc013878d005609c43e1826704aa0aac129800d1a32026c03180190052216c1128093014a008c053409390da1f0c03086050242101430788770c360742030c101021220042498878804709bc13682ab001a026c014885b1a3200ac013878d00c2024c01183c6812709b4112802b04a611dc138826f0f86052c29485a50a760ec443e833b0b9e104443885670dea178c1b2835f10e5018601583bf00470b0c061400d8056094c136826f004e1e34025800d003200a4049885b044a09bc136825504e21f0c368887504ce21b414f80a90246183c3098cbb0c36181c0118801093204f443b80c5080a03c2011c47704de099c136886d04ee04d4064813910ed0036015825304da09bc013827104ce0aa412a82ab01320034011806304a61f0c0018c9500ae0bfc14c8871093212341f481d102060efc30e8cb10291008e0158253001a018c025847704da09bc3c682710f86099c4368255000201840118875014e102c092860f0c26186c35781d110ee0a6415c8335075e0eac294838d0b5621e42c084931102200413c8101026d0a6635882fe83a311dc4368499091a200408180fb84ee04da011c3170d62175a006c47704de09b413882a9017e003403085d70d720d6c0a1887305ba21f401184991001009e15482ab0846009c07d809b01fa030604e8ce0805709c4137826d0f86099c43682a904aa0aac25d847508e6169c2d4846d10e221e408481490c26185430385e103a200ac060802701f6026c07e809d0de1030643687c310f2042443a8871017e1e34060809b013201840088a5b05fe298c18a8a5f06a20c2a060c01900521b0442d402b8f8621c40e8886d10f2042402f874900a60dbc01580bf132500ae43687c310f2042443a802b01f603f404e80c1002a0bfc4d8829907de0e7a015c019005602440e2885a83a3029405380fd020a0064013885b0e92014c1b781c501210526091812100a602940538749004e03f2040c0f704de09b4056802310e6099c436827704e21f0c080814b04aa18743118cb10e32048c090814903a221bc116825308ea11cc438887500a602043a4422d8836108c05341d184aa03dc137826704da21b413887c302021874658812300961794056802310e6173c0a582ab081a12c41b9836d06e21d24438887b012e11d42758357067103de137826d015a008c439826710da09dc13887c302020aac22a84ab08c2119422e887510e221e4247830909c2094c43b841f08361e3443780c9045204d430f86070b2a006400e87490136015c001839b0b061122056c26f04ce09b4436827704e21f0c08080ad08ca21c41c1838106ee1d2443d887300d204dc34f8620815b0d8c137826704da21b413887c30202173c0a582a904aa033407b861d0c3632c43388121081a100c20880a510de21dc3c6837f1a1a02b443840f786c612f443682770202173c0a5813701ee32c4339840d080621bc43b8361070e21cc034874881ef21b413b8101026e095401b8122819b21b408085cf0296095443a84090ce612c465885e50242029403380a6804709bc133826d10da09dc13887c30202173c0a58255055603dc43b80cd0046183c6588cbb0c3604dc03180690e92026400c813910ea102436686730f1a0d9c013886e827309bc133826d10da09dc270843710f2125c440811f8af216ea066c26d04de03dc43b82710f861184066841310e9008e136826f01ee21dc133886d04ee09c43e181010b9e052c1548255024202940118875014e10246868067018a020409c8748804709b413780f710ee099c436827704e21f0c08085cf0552095423984e1082610dc43c84971102047c208878d1a1a03141f58022823f09bc133826d10da15e413b82710f86040412a82ab03a216ea07bc26f04ce09b4436827704e21f0c08085cf02960aa412a82ab0806047c30e861b0bca32c4116812302f219c4025886f06d60da41b2874910f621c404d80f709d611d4312422d85560954154826d04de09c43e1826710da040413b811f0c3e1ad4201829f08c2117443a8879019a12d420f841b0f1a21bc06482d107be15142a488810b021722066c26f04da09c43e1845d10f211540668252823f100c2e7814b026e04d40318069018a03243a4878d012e02640258019004e21bc1b382d105ce1a1c3458cb10d8a047c23080a51aba21d20e8c14b0e261c6465886230bc6048c09b836b0096018c2ab40cd84de099c136886d04ee))))) (q (q (q (ReplayFast.packedGroup 6 0x8443d801b0052008c2368253004e0ff4137826d10de0dc413887c302960a7c26f85a1023214342b584170dba172443b85e309062202013c26d04de003400d80290042008c236825307fa21bc43d837104e21f0c0a5826710da0a7c013888104f2135c2b684170b5621dc2b884831a69009613c84830a9209aa011c02304de09b443c802504de09b4006886f004221ec1b8801b005209c43e1826710da0aa412a82ab04a611d4239887110ea0aec203804d1102140443380510dba185c33486ef05d20294053801901f90096137826704da09c4011833d001a008400d802904aa0aac14f80250056109426b402b90ea0ff443687c310f20424437887b06e2052c3c680a7032e1bbc43b86151962105c36c867310fa158c028847f0d9a1d2400c8070804b09bc136800d10de008443d8371003609c43e1826704aa0aac14f843700c1008e137826d001a21bc010887b06e2006c01482710f86099c436825505560a7c4398023005621e40128473086e094c030c877083e065c3c64023853e16842c88023023100ae281802788da16042e4812f0b55009643a840706e2052c084847b0bc612c436e8619038e158c377812310b61d24053804b004a0752010c01b005209bc136800d10de09c43e1814b04ce21b4154829f004221f42068027110213f427d886710e60d9c015806100ca21dc034887908f6033425888010c321bbc05280a700d70374686406988da16042e4851b0b5501961b382d109021b0c33886890d3a0b9c1a2801900c601ac037406184de09b443a887310de099c436829f0b4213ac2e48871058a0aec2ae887705ae0b44612805798a609145fb402b84de09b4013888108e613f427d87e50a6a15fc2d5402784de09b4010887d0036099c43682790056094c0138437083e21dc3c684830a9232cc69e802e804f09bc136806110e2006c0158253004e099c4368279001a21bc010887d081a00a413887c302960aa414f806510ee109c241854904d632cc1b383730e2a21cc3a485df0aca0884113886b10b600942b0821900ae035a032c26f04da21d4275826710da09e413887c30552095414f84190f1a029c032854b10d601a4400810109160204366813700320074031806f88de1d22034c0df0431019613c802f0dd61bb465d8cb10b7a1bbc092887310f2012c2cc4061803600ac129802704de09b4010887d001a21bc13887c3062601842458483100221dc21b841910ea029c05f82bb026221ac2a582c5153d0186137826d001a21bc1b6801b04ce21b413c802110fa103401482710f86052c3388cbb196615242a5887710d610dc0668131100101361b6814b021215e4111847d0b5e21cc25880630c32179407d81231002014c0378748805709bc133826d10da09e4006886f004221f4206801b005209c43e1814b08ea11b4438887906da15e423e8d34804f09bc136800d10de008443e840d003609c43e1814b04ce21b42a2802704a611d4239846d0055009e010800d0a3612ec08c85210b550086137826d0036009c44084d110b600a4006886f04e21f0c0a5826710da14cc01085450ad6154c129887708ea11cc2368401005721c443a887906da064a010c26f04ce09b4436827904e21f0c0a582a904aa34e42b7823910ee0ff420e878d014e120c43a8021044a019436880f30e92012c303812b024e1b0a013c29f004d00a6136826f053e172c2e7888110fa009e013856b0afe1722013c29f04a6168c011c5510b91006e136826f04ce21b413887c300c212d423b84b3001a21bc0a5825500361d24011880104ee009c38d8029005612c41b388730ae6123c440811f10f100ae136826f04ce21b413887c300c212d4259886f0b9622042b9849710e621dc16882d7124500a625a847704de099c136886d0552101c206840110ea21f443b8143091a125c2a28879110215e42dc402784aa0aac30c85e5024603ec0258063012d008e030814b0926127c24e849910f2220443988770af2172c13c81790cce1864126803b0245006e136826f04ce21b413887c300c211dc006886f02960aa412a83730036008c3c6840f004e200424f849d0932220443988770b960b446934027896a11dc2598277004e01a44398573092a220443b85cb019235da013c1370c42186c2f086710536023a011c25504e209bc13687c304ce21b4030800d10de008c09080a50552006c1b98477029600a44008067004e188404085e110fa0dd4047887b038a134442d4029896a11dc249849f0932051c43c888110ee21ac2bc85cb04f2100465a8468804f0dcc25a84770966052c034806710e6186c2b98495110221dc2e584010ce1008e1b9886d0f8612d423b84b30296183c30c80231976009c400806910e615cc24a888110ee172c20084b0803721b43e18061096a11dc00c801d0f1a32dc07e80c5014a04843078cbb0c36009c40082770269003612a826d04de099c43682710f8600ac00687490036094c0308029009a048a014c86d0f86094c03084770c1e32ec30d86bb0046009c400827700d204d443983610ae6123c43b888110f215e42dc83d30875009e23b8493093e21e44408279023d008e30786bb0c3632ec30c886d0f86018423b814b03a221dc07d88010926127c24e8879110221cc2e582790af216e41b5843b079612c200dc26d04de00343a4802b04e2) (q (ReplayFast.packedGroup 6 0x37342274023839232ba00ec37706f621c443d80531b22344200dc7c3004221d423084b706c612f40a5801d017e008c43d85d10db619c425880530d3a186443881210dde0dfc08080a910f221bc40080630282035406e8cc710ee0c0400d82d10685008e03f87c310ea11841b18385070221bc438805f0576014c36d8d4311c900763e1802110ea1184260802301fa1e3401385d1118a21ec00e838510dd009e260836302961b6c25880530c3221c4090837f015221bc0318027052d008e3e1887508c20d8c0a58019005221ec2e886c50962178430c837500460482014c07f10ea1f0c1c2838110de0b1c438805f0576014c4cc402580fe0a7c12a82a910da1f0c010887508c213041b1814b014a029c07c80fd003200a443d838506f60e0443782c710e621c402f82bb0056014c4728025096100a605382a90982029407e801901f2031414f825510da008443a846106c6052c2e8802900a621c41bf837710de21cc01586710d8a186c359868b00ce200406e887705a20b941d283da80571204244887701ba2002014c1c90ba221d423084b706c612f40a58025012212c42f68cb10246040408480a9100221e406e80d510ee331c240834910e5008643a84610982101c20583ff10de1e3443b837f070e0e14438874910f600840a48d1102020294035880080431a7c30a401f801a1304138826f04da1f0c0a5826710da0aa412a802110f60e141c4838110de1d24438801f095e1034200840f10fa21dc3c6853b028604b4268819f10d6216c0528273038a0874314401f84e209bc13687c3001a008443d838110e211941bd887307121d241c2886f096e0d8c0a582550052029468886150c32178400f84b102f2121c23d8877110221e42c083dc803f09c4137826d0f860034010887b070221c41c4874900a60e1443783630b9e0a6c43e809109a2007c42d402984e209bc13687c3001a008443d838110e211941c4874900a60dec439805f070a21bc2608363097a052c133886d0552095414f8027004a1a6c014868f05720b940a9831b05a221e419f887709620e5c461800b086500a614f825504da09bc133886d04e21f0c0068363004221ec1c48749070221c40298465055213041c2886f004e00941bd8873097a052c14083bf0a7621f42e784b102f211ec43b839710f1009630c85f50246022c011c0630151008600684c106c609c4137826d0f86052c133886d05521744010887908ba008c1c1837f06ee1d24437887308f6009443b817908020b4430c86c30dde1a2405282e7004f006400e80fd0f190096137826d004221e4006802306ee21cc23d837f10de0e0c3a482710f8611742e883630296009443e840d0bc61b742b14025801a130415485530285008e137826704da21b413887c3004221e4084845d001a0d8c12a829f10e2008c23c847b08fe21dc439880106fa0de43a4886f00a607240918d930c2a018c2f08d1f012200743c6402384de09b4438826710da09c43e1802110f2042422e85d1001a0d8c0a582a904aa008c43e80ad10020094014874900a6009c0918cc110ed00a6154826d04de099c43682710f8600341b184c10ba2008443c80ad10020094084845d097a052c1c3837d10de21cc20683030ce21aec21c838b0a6a0f02013c5d10296014c0918d931962018c33985d508221e32012c45d029602943778cb10ce610443c680b50171008e137826d10e2008c440800d09820aa42a88142804709bc133826d10da09c43e1802110f2042422e800d098212f415482790af211f4011887d0a76050c2a285b90e2632c435e86ef087602941c583c0804711f4137826704da21b42bc827904e21f0c22e85d1001a0d8c0a582a904aa0a7c0568801004602942dd87190bc60534201878d00d621da011c47d0af209e422e836302961bbc0148cb10b7219cc2a2854b082221ac3c680db043100862e8800d098212f4138826f04da1f0c133886d004221f401185710b3e16044408279004e21c4232802510ee0e5c1de83c1014a00ac243887306f235e2015c26f04ce09b44368279001a09c43e18255015a200401485b90a8a152c09980df10d500a6232836302961c4c38c8cb10bc634442068749070e21ba013c36307060ddc3a488730392121c08e402384de09b4010887d001a12dc1b184bd053e008c1c1837f06ee1d2443788730392103429a85ab09be0c8c28784490daa0e2c1cb86b310ee0b4424083d90a8a15242e48880804714d4011402588061744006836304e209bc13687c30296099c012886c804709bc285800d097a13dc2d540218a16003425e826f0a7600842d584f7096e12f4191839908910086154800d098214840a1401b86ee21ca006c26d04de09c43e1826710da0aa400684a1095a1184232845d10ea21c443c801b110209e4010887d083a14ec0a18545004e21ec65987170db2143426f8022804f13ac011c52104bd0086137826704da006c44082710f86003422e887908c221d427084a108aa03dc400849304a6106c20f878d045221bc43b854910da09e404385e70dd5006e137826d04e21f0c006845d10f21194438846110ea0a7c24885410836107420f886f10fa1e3400d887b09d601a200dc229053e09bc13682710f86117443c84910b0217242a2846110ea12b404386f30db2143426f853504bd0036137826d001a) (ReplayFast.packedGroup 6 0x61c277820d098d055e2668b5682ab258467389aa82a7066c6d8870e829b07d44a283bb1a2d051622c86a080470e8c0f38305004501ae277822f018d005e0358145002e2c8c266800716a9051e2e180e2828b2c8c0a38145158a2c8c58b89630e7e2d1428d8b6503ce05220a2cb230e7e01ac1278144828f01ac032814480d72c8c035873f028e06b40a24147962e05145a78147019e2d140a68a5f03ca0e9422983fb0e0e2b1410185fd07c236fa0a6c147019e33fa035c14d169e051c067806b166905360a38b450e7e258c5a78b23162e05d40a68b650746079c14381490c222d5411d8ac4829b146c39f40bd855202f2035cce900d5051e0a3846316a9052e00b8006828f2d840a383ed0e7d05260ba820904f5051e6968676828b13345aa41438082305a0a0c03b13790016067800501d6310a09ec1a1098d04ee12381da80eb0ab43b5807509ed042e1a4810a80eb09bc03a413983d200a208ac1150b6209b43874137954a2aac2c58aa6821f043c5f4860d1665043e09b810f049230da09bcb43048a2d7a09ac58d04d206a2087c247033902b6056830b021e04d2066c3f3019904d603b809b1ace0a8c495408b864e022a099c04117f104ae0b48dc1025502b622180ac8263119c0988249048a2d02098c8db166104be0ba815e825b0b6416e83f50a9904ae66781d30351049e0f9825081530bbc6804087865202a43b582cd1992021c1e04125875a077203ecdcd00ba0d5c235807d02761132091cb91162e2e9c06c8ad08243048426682928243271426489bc823f09cc1108546823b0e940e5410b86aa094a006c00d0b59042601d89aa820f01243b9410383ca13b425241018d921b8207ec5fb193e041a07dc6c917f103e65a6804517ed037658980470d922e5a056c43f04a500a6122858b0159002e0058028819314a406440d38002001a012c6a30d0a033c1e880dd01a60cf416a82df099a03e407d80fd008201245078025169d03f659a8b31046a00961af802481f71a8c342833d07a20b5416f80cf008a011c01f8bf9004a0d7c51540f985be033c07c8045007e033c1a98357004a289a07cc0f705be000407c8041134e084c59840f985be000458f8213004a0d7c4c540d381a6133401c80f780762c6a069c0cf01a603dc2668b1f1afe269207bc4cd008a034c0678baf1afe26da069c4c907a203c406982090f0103d602284a881e71cbc59140d38d56195c35185ff01a6077408580f30092133a079c6ab0cae2d9c59a8cc30a422da2078c6e10b3903be02282b281cb033c2284085810a35a206fc4c9179903761c584be81b7133413e40d7973603560248b84819b0f9412940c9811a0e9c1d48c28816f02dc6198a8f171d030e26689e2817f139c59940bb8092319205cc3cf01722f5c1e88be281730f4c1eb8bd0816f02dc0f281e7154d02de3938a6a816b28ec0678a48815b096c0ed40ab997e3242054c32919960a92053c3291b46055467a8d7906f2153a04ccad5008a2af204bc00f016e000a049cadd00922b52048c25719be0ad203cc34d068e00542a7802502ca0b32003c2ef000d01de03b828b00f1023e1008485183902365498a9507462a32045c32104a502261a38d46810f05541d983491b4502161bc838700ed001e16d800705b1020e05083e301ea0392040c359069501fe00a800280e70024001407183e20942037cc0500db011c599406b809201143314069892601a4226808d00e611ac1864069892635b2033c4210add0196005821f1aa20bc40d5841308e21254055825280c31334604405f86563732029c29f055606ea028c0050005013669d8d4505de1254012402d805a35c4247832f00220a9405582cd08363324129402b839e33440c0402982d600cc05d8ccc804f0ca46e64025802a0b2416583770a9d008e316815e80430c640c88294803f0a342e4401d89e61d9c27b401b85f60b2a006c26f04da099c13882a904aa21b43e1814b001a0d8c260801f10ea1184010801b0e920e241c3837d070621ec437887310e2174415d801d014a029c07c80fd00560064362868b05d10076137826d001a006c3a4838710de007c43a838310e20aec1c4887b0ba20df412a82a904ce21b413887c30042118425b8363097a052c00e84b10d86186435786ef075621e41c5844a803b09bc136800d00361d241be8873070e21bc1c4887b04e21f0c00f887508c212dc1b1814b04ce21b41548255053e121c240847b0912220443b8879100216041ea8da50b9221f44358545044209cc0438caf0dda07046588867024201b4054401b803e0034136826f04e21f0c133886d0552095414f80250036129c00e886f06fe0de41c2887110e621ec0298d11090e120423d81c90c2a220443b88790bc216041ea87f71b4a21f4031886b044202a413986ca803b0a7c12a827104da09bc133886d001a007c01287c310ea11841b1801d0152048430a86d9004621ec0e4851080470954138826f04da1f0c00f887508c2099c0068025053e21b400e80a90242185434b86130d5e0aa400d802106f60e044398871090e11ec02982bb110221e422f83af0b02137c294825e803b0a7c12a82a904e209b4137826710da003400f8025003612dc1b184bd0f86052c031801d10e6121c240847b110221dc43c858107aa369443e886b044209cc011887b0702))) (q (ReplayFast.packedGroup 6 0x10c08a84df019a049403c84df019a013426682c903ea05f400a8c9d0016137c168804d019a162c1698ae70412017402f8dcd06ae097c0958321059605ec04d849300f607fc0878215114d0b4e00a8c9d009a091416982091986194437e8129054d0b4e01d805f13450b460268be900be072a164c4cd009a303c02f829b807627a20facc0b0076017c4f2407989be033409284cb099a07d403c8a290b120a6a0fac04d1489002e0bf82fd001504960268125099a09e2092c2c9009a07d426682d118162fa46028ae70b1610c4104810f024a15ea168c04d059207d426682eb021e01246178c63038e2bea164c04d099a030415bc3cd045b012411642858076048213ec4cb050907d602684cd0971071e1048273054d0456031804d099a0a0c5c2805f04f9039e26580e71745018e0268063099a2e6a031c04d099a0352021c06305060104021804d099a30142c481c6819b0eec0a88d570dc607d426a81150a85022626584cd18f101e600a8d030772022403c80cc851302b4144428d815a0a3214ec0ad07390a46020829c84cb056412441ed808e0992002c0ad000905f60be81ec81d702b407542838522285415b8282819b033465442b586660ee467a429185920a4436482b48483090406342cb802a0c8419382538a9e006c12942c9808214aa15ec4b706f2007a11fc523015a039c15e8b7681cf1334073417195a602b45674081866e08fc0404035806a05c2163c51f00e9022e1a9808a858b305c28d8c1484e32acc28d8ab08023004419a84f1059902f628a84c709ea36c46d7827101790b0e0ed862f04ad0aee4f8852113e501d628a8074856f1b2438542b5808619f2159c04516850ab60248c068557033c67042a980822fda152c239019e2a5a14fc041180d0a5e14b8c6a853b012417a429b8076263a14cc03b13c10a5e0678c4e852728fc0678a38851b092462a410b888a042a145c3350dc5087e10f822517f10a261248c10850f011c624428180922b9a13fc9cf007a304213ec03b136509e6603804918bd019e03384da84ef113425b83551ad104ce024813284eb0e9c1db4273875a330a137c0a10005087619484468217042c18841c38002021c2c741438092265a040c081098d04ce01d89b48247010451d4073824601cc079412380ca011c0918c270286033c10e4123808e04cc0e1826f099609cc0398047015a0bdc091427380e62eaa137c133008e09ca0e1c133008e09ba099c047028603d4064813304ce30640e187708267011c0998733147509ce0398b9684df01cc5bc4143808e1c04056c0ad07de34b40a140ad82861be4056422b85a626fc01d8bb2812b012411540778676025403b425b813e01fa056c25b015a09bc0a780ad04b60124137c4a3182d096e265825a803f1f9400f859084b702b407780ad09b9096612c81e504b5099e024814e8357027c653401d803a36bc27a40ad84fe050c1a884c304ce06ac1f480ac84d301243294235806e01044db41438d9208d40a182690a462932134c143046a09a2135ca8503d230520a7c045002d050e0a782350a46132c0a1414f846a053a134c4cb143d099e1a382f284c300dc4e6402183ce162c010413b83ca04ea033c06709b1096e0f48b7c84b329a40f38a7a83db07b46894255807a010c024898c849b010c0248a26816701c40b64073816601ca046c2b9011905e60a8817880eb0ca403a411588ea0452064c15901910926180822484770e841f04239954603ac54d40c9834a03cc02380c8846f301c0758bfa844730c40508af08433148461540c9834a0324265852504b1032611181a5019e132c064852118b1032606984cd0431023604680c9074a3112117c4cd045b00ec4ef422b807a2722114c03d139d089e01e89c6844706940798047034a088c07980450a4a304210ecce70439088e0d280f3008e088c0d280f3099a07dc0d280a909c9088e11181a5044b011c0794223899a06940798045044502ae0f380aa8447069407981f717f200e46028d2d1a0214744e683c905be33840f88dd2844302a4617421f808a03ca10ec03913b107de0d281f701e508662908c64842705244bb406b899a2fa201ac03500d508360f281488403132c4c141f7807e069411541f38022001a0f8c3a507462ac20eac4cd1739074e36481c5899a301a0d4c4cd1861069626681a9034a14940e241d18d92301a0e4c6c9186107163648b56834b07240d281ad80be06b20d2c4cd035206f40e881a9034a07120e8c1a9099a070402086c91419072626681a903920694265852116b907160ce81c4839313340e886c90392272a0e8c6c904c1073e36481cb8076275a0e4c041131d071e01b89ca838b14745ad41c18d922cca0dec6c9169902464b98175012106a626686c90a4206a20d6c011065635fc18782b7059106a6022827c833f22e44c0419d87460e42053c0411469021e05380868327132c6284191808a301a096c4cb18d90206040812c830f353c372853081e703cc26680170c66061c00b82ef1a0208d20c3c0170abe064c0c387430e56005c28d8191033a0f9a0c8c19f032210c42668b43021e2d6c0f383a31941067e12e8234833b012459c81f71675065e0f281d88327005c3a285b6832313345af41878a421d0a0bcc0150596046427783b5046d05c63f2828901c505ae340816582e6) (q (ReplayFast.packedGroup 6 0x2792053c4cd042a029c1d38298814f07a426680290535023e02a8013011e02b405385230421029e29280ad0a4613342658079011204fc63a408f802e023c05685890a4604d2047c0ad011b148c1424055802e015426584cd011e004c0a2808d014e001467440a7899613340478c3103620d5c0534145899a1b242c48c24811f02b42918c3480ab005c26681ce802f099c02a814517f22fac00b800f099a021c6024055828a099c00b800f0026133402a8a81150602b41078a8680ab005c009805504ce05340a28013011e132c0a7815302d2005c007808682d3133406d8c09180e078c2908c0e82a72fcc5f78bed03c614845fa414f97fa2f9c5ff8bfb180207a4158852118050536266814504ce02b45f48bf71816302429283a903d2061c2c58c0e828b099c00b800f099a05140038c04828b1334009801704ce003c0a28007150505161338145002e016400784cd029a001c26680db1812302c603852103d20e9c1588c0e829b001c5f44145899a099c056806c8217003c003406f984e033c61c40559baa01540d0823103f609b40b14063814233a200bc0170216132c266806f180a305c12e806280df042c00b84cd09960e4c01e89d304ba01ba09ec0ad0a46036a085c0170092132c117803b13e2010412e8990802f005c265810b027a148460b413d8216132c00b803d0a42274a085c4cb002e15c4024803b0575005e09e8013002e0514047810b028e09ac60c8c15182227346098bf9085a0c646cd4147845200f44ea89d103c627220a2c01304d201240a2803b13ba26744f989ef13da07c409c414598aa31f46408c7b155a04fe0f483a9005104f609e84cd029608b209ec14b02a501ee007807a826b132c2668c5080fb0104170406980ba373403e846b00d209da096c05d1b9a0d5c0dc846b0a12171c226412b808227da092c3a7028a13a2070c0391395031e0678728801300240bf80e105da370409a81fb0466031a091c52118a1045604a8bf8822310c42f8401f86ae007a021c4cd0085038e02480da802f1334056822d099a02b400b8c04802706ac009404d815a148c5814017899a02b41c94003800a000a00ac0851895004e0718017099a072426684cb0d920744026801318da31bc28d824518d6044464e801500ba2bf46348429038d04460208a3e81c7005c1e186c9099a132c026801300162fdc612805718a6314428d8c4f0076276c04b8c4d0b16038c51c8c9d00ba2bdc214820904e615ea071c00b055102ce28d80da810304fc5f44015802a078200bc0170166132c040851b009231fa040c0b3002e132c04040bd841e3162040c51b183d005e00b8049029e005e071804d0026002c0598bed002e06842668c07046e020200bc0170166004c60d84cd00a2301a059c3c3002d020607080810179005e00b8049002e038c026800b17f6300c21884cd17ee02cc0058be7009a03046968ae502620f242f5401781c601340058bf918aa316c2668c49184e048c00580c11a5a2be400b83c90221038e07182690217089c5f540e381c6133408583c30092004c0438c5e82170f0c13f40e38016038c01d84fe81c7002c28289c8809b1494071804d0996148462340e38786013400584cb043103363648c26810b1b2462a404d809a02140758ca6810b002c2c380848167002c1264085809a004c0058085010f03ac00140858a4201c203dc19902d101c626586c918b101be1488062809b05f4009800b00e201340378dcd06ae01742208585085e142428c851703720cec12881991a4101be266826700dd01c629084cd025a132c00584cd0a42064c522803705560482026c17d002601342e0819b02d205b40bd8070809b038c00ac17d002606e40db819b0165002e0058015009a0324003852101cd013602680850016133404380cd096601ec02180da810f0214029c05301b50216290800a80f712d40854059866a04f2005c25b001500463f2849b01c5002e0058011009a0492008c015001604ac15a814d0a2a00441af85030b86127c293817905160bf404240538092007626682068023005409582b5029a145400883bb0516354400e849b01c6014c01580c70a66068c27a401d8a2a226c3f2805900560902008c5150022149c0a3805303460072021c4cb00822912005c04302b2002c0434043809a04540308115008601ec02684cd01b6303c5f4851b035a302c4e5818d0b16079c14a803706263734514411580f6013426681f50229085601d89e283eb013403d81f50776146c652828483eb010c026807b099a010410a82c905a21a4c0fa415199ce278a03dc04d008601ec12982fd1aa205441d084cd1812303c6038c0517d2302c0f382b084a701ec0268043002a133406d897517d2146c60581e702923274573407b809a010c26584cd00f6094c28d80ba84a701246178c670d26318a10aca43146a1a4c52341ff8092010451e4153899a0f320a6c01504a50496266812482570cc41c74125824a053427c83cc824b05340958124829b01d4095c1511aae13540a6412582fa13e428a81530a4e171407181b90521021e0268061010e013426681158082290402f866c819b0b2c6b7871105f2153a043c04d00c20134043409b80822902043c4cd00f70124630407989961334639406384aa098451540438506002c00a8063010e2e2c0228b188017) (ReplayFast.packedGroup 6 0x2fb2026cb9d00062f42015c4bf000900560028015009a079405080d3041213340ec86550bf605240c78173005604060568961008a25d2069c1590202041c06f80d301e5041e056812a8203038408081e5015a07345e94101815a2c82070c4c901a6148c59540d389920114063c5231771028622880ad099a03e2026c0150066013404ec523063901362668033815a18f200ac01518522f0400084cd000e30c200ac015178e034c5e880330a42041a019cbe50ec61dbc0e18bdf08b62ed200ac4cd002900ae00082fd1aa208ec019401583ca05640158301002a070c36480050412301c0ad8c68805700ac069827880570a3462540058056028402680e10286000c0a3814301c20134015809d0142001454984cd047100160a18003009a00ac0508005172603ac0ea4005809a031c00281450202088a002c1e501d6031c0a180c9000a013401580a1028a04ec63740c7818e050a002c14301c2013401580a1000a2d44063c29d099a031a002c14300060384026802b014200140a3c14518961b241464005800a050c026802b014206a4070804d005602840a28045046d05162668142827704ec1238655043605ac08140e1809a00ac05080e1028a034c02684cd0e510516266802b0142034c02681908287013401580a101c3082c59240bf98720794556404d809a000400380cf017e000c10f86c9009902fe0678b1f0286013602680e1017e033c5d78047028a1dba026c4cd0099038602684cd163602fe02680cf0056027405084cd017e05640228b1f14aa2c740f280f303862c9c0eb8b2d0992148459540bf809a133413380bf008a2c3a05fc04d099a033c0228b1f0b12013426680f6809b033c0268045056600ac0508b4d1642081405f80030386069458a8b5908b62d7a026cb33019e00ac04e80a1009a30941528bc500f6032c14b80cf0996146c628404d809a000c5d84093835a0c1a026cb8517d20174015834f013a2a0c0f281bf07423294070402b829601340a3809300562be40758afa8057011c049814b005603ac063402b809a164a008c18100560a8c008414b95ae0144571404d812601bc02680a38016028a026c4cb0099024e0a384cd0125051e0a58147035a267c01d8ad48297051c26686c9035a268c01d8ae6828f05340a380cf0bb203ac39484cd1579051e0a3814d019e052c0758724829b051c3648af682972bd40568af0828f1324266814715be148c5704147819e115a0a2c5130072017c4db41438d9203d209bc03b19ce26ea096c2a1055e06ec00840a981520332095c52d164100b6016812281ef03dc4d24029800600a45c041279782033c5de404380862e72091c1150edd02a60ce80a8823f146c06641178076265208ac0471641042e0238648820f13245f140ed899a1b2460540e7815a043206fc21d058d03365db8045165102be1d481e704ae1a0c33f85fd0cae1b3c37480af017b076c0ec852f01da047a054c0410119029e6a48be2811f292c51086c9051d023650e8045140d021e00181f680fb0e941fc405d80ee2ec200fc52300ba110c00f40118022045a03dc003172a0324629407780062e140648c0e80df2b6c364809280db037c5e240598006089202ac003035d014601486c9020e00a401d80510d9202b4167804904422764066806f19c218d454840518d9202b42714043850602b40548b9880531334159401d940222e44a9401382a225fa004c0e70007000c3648009016601b402180090a3a0074004801300aa04b4001401d8a3e002200bc3570649004e00186c900da002414280b2801f01741ab826f1b9a110c21f80768007000c00e80090a52004c26582708007000c004807b1baa068429b816280070024009801d0006146c3af4003803a004c03d800f00b200a454e80030026005a014c05900f6003c00e8029009201440098a8080f7007401e8013028501660a58029803a004c26685e8803b132c02c800f00520074056808d00da02f463f40598052002426580590a5200ec16240598052132c004851b13e100a600e8009005201ec0078059099601f404380a680fb132c00480490a362fca03dc009099600f4024851b13a500a600e84cb00f601f4014808f001e021c00480a78092146c600408f815a16fc1d2804902a500a60078029015a085a046c14b003901f600e810b00f7002428e801d029602b4024803d022a051c1d289ce80530124056808717f50076014801d00db146c0044055801e07bc0cc807b02da05ec0934029899a01240364017899a2a92004c0090d92005a004c009002600a42668a828053002400b84cd01b62fa460585210a46303c0e880cb0381002600b86c9002e00a404b8145002e00a404b8013001200ec046807d00aa133400b8029012e27840c28041134601a44c7408d899a005c014809700ea00ec4ed407d899a005c01480970395015600b8029012e0232014c0170d92004c00b8055011e1334014807d04222a8c290832d026e2aac122873b08520174095407d802e015404784cd0052132c053852100fa31b2053c0a70082048c09f8c6b0236290a091ca41023631a2053cc6f022601040da4029802e1b242668017002600a454b85890076266a014c08f099a01542658017014e16246268c4f1896048c0f483a70052314a053c055011e029c0a2c5210509029e26680a70076)))) (q (q (ReplayFast.packedGroup 6 0x3e401484cd006600740168c0b0312062c024804113ca31c4631831f011d00b60168029099a18f400183a303ce00d40df804500b900d631f8035033a03ca01ac1e7145208f40b3805a80670074014802d09961334035863d0a36008460680bb0312061401a401d80521334035801d026a3094064851b189e079c02b821a803b00a4266863d003a00a401682670065007601484cd005a00cc02081850996007401d815d008a18b40ca80350a362d6a01ac0290996133458180c10241007601a851b003a067406240358126260a019c0db0066146c07681e700f60582019c4cd00b23012016c02900161334016809f13c100b6005803b180d00a6014802d001600ec5da402d805201ac0168029009600dc01d822b011a04340ce811e805b00ec5d740298052027c4db402981de002c014809f138100a6035809f1376048428d80a8804304d4036401f846a0232008c00704550036053800b814a1334008800b014a021c00680ad003e02e45148a470d26147c0d9401f8082148c05680db014900460058011015a007c04d8c08803f1334052400d80160a0c001800b011a0104056800301422ec2005c0ad0052000c019855900521334008801f015a00a4001818d006601dc064802d034e00845fb851f0016302c541858b03d600340fe887e804302b4019801f139600a403b802d0a3e302c0108be8806700b4014801f015a014401a80c9007600cc4f486930a3e279201ac029003e02b401d805480671334014402d805202b40088061007600a400f8011015a030a014c523003e02b4090803b01cd007e014801f0a4602b40294029803e148c3b7804901cd007e04f805f002200fc00a85250a3e148c0568029003e133405b810f00f200243b480da8053148c03f804501cd007e02880ad006600a45f88a7f01222f9a008c0470022000c056808b1761004602380ad002204f45d840118a4602bc2918011015a011c07181148023011c05680110a46007c103876e8023147c01685230032149428a812d0022019a016c047006601bc29280ad0a4600b401a8083040225ba016c02d0a4a02b4096856f02320af400a82fe808f027404c8047047e01bc00180630455011e00f82830006025c023409d813202b4014809c81331334292802b0142132404c8245005a147c06681e71922195432686810c4e148c5e6821b02ca057a04cc523178500b60568099014602d45d8802d028102d628f8525015a04f4024804100ea28f2051c099099a0234264852300822ee204cc0b5099a007c0518098816b001c00f80ad056d026605680df0132048c00180c7000e04ca04cc4cd0a4a026427c822a813302643b740a382b202d2045c045007e03da037c0a3027a01bc05180d301c202b40228109008a012c056808b0292079c28f8b5a81c3000c05687031709034e26680a3820e028c023401f8a4a007a023c047014102be05682848147005401f809f01a61ce408380e1011a0a0c0d680a3008213245d780af14dd038604f87390a4a00ac0708b7314d2017c18f851f16ea2dec09f80cc81c3027c069810701c2017c39c40e18992147c0668451015e29bc06ec04514a9034e4b5804512bd026602480c680df01bc266809880df02b4037851f160101be03780ad01a62bec573838b000606940b88b050076010434989a314020c7c57f40d38092165c0568280819f01445de40c7815a156a062c19f160102e60568a34816b03d407940a38a3e0332000c001026d004e0008012813f00046704093800233fa045c00102a902160008dbe80ff2cac26486c9164101ee2ee805a80e306b44e0406b800201fa027c0010aa900fe0008ce88057060c5964025815a021200dc071026900560008ce6801f06b4077400780023252002c3a70271000601f8521000200ac0038015000a2c8400780930edd003e00a80010056001c08a8005801e0e2c00a80010056001c00280c5017200946e58395074210a4166801b09922cac2ba806b0edd00fe00a803f17760014007804f004a001400783d1005600540008dcb1ae60e541d0876f08520b3400d806b81160c42027c03f000200ac0038015176100fe00a80490ede00fc023c03b008a269201fc1ad005500e60d689c48057003c0728015809e00ac001800f019e005402380dc802b00ac26680390ca21bf400a800f019e0e2c03d8135169a091c21a803f0afa0a4c2da851b052e0a9c626859106ae0a1a023cc9f0d920324001800f019e0e2c29f80f3072a011c1e48d2d007e02d2027c02b099a195401cc003001e033c01c81bd01e500e60078015000a08240ee8003019e090c01c80c9026100e600780cf170500ae007838b000a03140514017809e098a00ac001002a005c028800700d5005e5d680451639005600780cf07162f9c0288126801f031c0078051005602b4035400f801e034c0638003005602b42ac400f818e1334069802b015a2ccc04f80150572031c00281e50192034c01580ad000200fc0a480470072040400b810b131e007c0074017805602b400280c51452005c602409f81a600ac04f80ad1505034e069802b015a031c02284cb0a462d72069c4cd018f00ac052c0e1020d028626480c6805702845da802b014a1312050c0d30056002c05280a1008a15a2050c0d3014203ac02281c481a700ac0058b51053a055a050cbc100a2) (q (ReplayFast.packedGroup 5 0x7941094029803a27e40208a84804300443648073004a008400e86351a5a34044ad8a5307920b7c0a483c50a3610f2012c0110d9201cc2658003003a25a41418a6d175634b41fb870707922b44301820901a1007e0b7819680371c8409740118d92002c15c84cb000600745d38c7f00e62ab405f898502ea052413d8b070406146c07f808503f207f403e810510bd003e005800d0996000c000801d001e092402180250d9231fc03980bf049e26140a48b06801f003400780110d92006c001801d153201cc4bd8b9703ca05d40a4827b15f2080c28d808518ae03a41a0401185de34040068011006e0104364800305060194265801d003e008428d877d12ee05240f3843c8043132c00e8ab3161608344c3401f849e07cc4f8401185de00342658011049e1b243bb82d8802300340018283003a00440f280650d9200660018283140605244aa40118d9227e2007c00d04ca000c024828306ba35145c1400d8f021b240958001899a0034007800100222eba000c00b0002133400e800f14de0b3c0868bb5001a1dbc17183a5057e19fc3538cd90a4200aa007c4cd01de003626684c9059e00740078a7d001a0434014802d0041003e005800f00020064266801d0a3603340198bb514de07a40928ad5006a2ebc0d6852100d2007a01ac001001e07a409283a70992133412582570bfa195c33f82750d9e02f2019c00b099a146c066800f00020074290802b048a00cc01a8075007229dc5e381e9058500e6005801d099a14e4066800f0072077c12c81e91baa045a01cc24500823284094808c806b002c266801d14f22f7c014803b179206b44e14033899a00ac066800f003a00cc0058a77027e00ec0388bc680670334015800501b9003e00784cd175a0104024803b011a1dbc02f89b8805b1334167810d0992012401d80390edd003e266801d14e2002c2668bc1099a003c0148176801f033c5d74001899a00044b5800f011a005411a400f8016133400e8a6f176a0054115804f06ae044c5d74001899a0004007803b12a1003e00584cd000200744ab89710052003c4b64029899a0124020876f02360232000c00b099a0074024803b00821dbc046804f002a00044ca811b138100760168267003a1b240198003005200740398289006a0114023803d12ed011e0018507099605d401e802305890116167803f807a020201ac0f10066000c079801d0066000c14484cb0052036401a81ed013e0fdc4e94035813e2682019c033005a1372019c0ef005b1b2400e402980d6007401480fb0d9200ec04f89dc805301ac04f8094803b00a400e84cd00062e1426680030e05007601484cd00d6) (ReplayFast.packedGroup 4 0x5c00980010582036a009c021002217ec64f80190dce005c00d800500120004007800d048a116c01d810302ea00546e68013023a0ca400f401593be00544be4021802217ec64f80190dce005c0048001001e003401081ff1809008601080410366146c13e402181b6146c0764019800a00342ee801880230014006862d0caa004200bc01b000a079400684cb074e032c2f88275016214bc298842b005e15dc37680ab1962005a00fc001026a146c627401b8016003c000801b053e28fa00dc00b001e0004006800918be00140648c6f1b9a074c01d845b13c20cbc63440098016000400782ad0002007400785e9000a003400486a10d56189c00cc6570023007c25240098002003c004803d002210c43a38111189e001c4f24011801a003c000804900ed0026006800f009202ca002c001001e003400180d70016003c00680030002002400e8011172a14845d28a6b050601340138b850a362e7c0028ba08023002c0068003000200740078a6b05060134008811b17350046000800f001a000c06a400f801a003c0018249004a00443648073003a132c00c8ab3130e079400d40198032009400886c900e6007407f82df0042256c0ba851b00462ac2010c025002207941d2862b0c22195400f4019804a1b2403980210052079400c804115d2))) (q (ReplayFast.packedGroup 2 0x4002c63d000700340028001001e007400880c91556000c1228a828007002c00680050002003c00e8003002208440048aa10a3602dc5538aa3192219543268627032a057c54b8175009e2562008c011003600140f2800d0192000400780130112146c63b80fd16bd004e00c86e70022327c2fd800f001a) (q (ReplayFast.packedGroup 1 0x400189c680030004001803e800b001c002801d000629fa002c00500062f9a002c00b0002001400180310101002e005800317d90026024876f0d92) (ReplayFast.packedGroup 0 0x80090002000c0284001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21852 : (runProg 6 (evenMask 217) (s21852,get4 s21852 0) p21852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h77 h83 h85 h89 h114 h116 h117 h119 h121
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s21852 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5209,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1359,Z7059,Z1359,Z1359⟩,⟨(R u48 Z2247 48),(R Z7650 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3428⟩,⟨⟨Z356,Z5442,Z356,Z356⟩,⟨(R u32 Z1581 32),(R Z7228 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2406 48),Z7802,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3639⟩,⟨⟨Z621,Z6222,Z621,Z621⟩,⟨Z1871,Z7367,Z1871,Z1871⟩,(R u119 Z2833 119),Z3873⟩,⟨⟨(R Z1036 u83 83),Z6853,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u112 Z2070 112),(R (R Z7501 u85 85) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3134,Z4927⟩⟩,⟨⟨⟨Z161,Z5253,Z161,Z161⟩,⟨(R u32 Z1420 32),(R Z7104 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2285 112),(R Z7672 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3464⟩,⟨⟨(R u65 Z447 65),Z5610,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1644 96),Z7257,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2456 48),Z3697⟩,⟨⟨Z694,(R Z6314 u77 77),Z694,Z694⟩,⟨Z1951,(R (R Z7414 u77 77) u83 83),Z1951,Z1951⟩,(R u121 (R u113 Z2930 113) 121),Z4736⟩,⟨⟨Z1140,(R Z6920 u85 85),Z1140,Z1140⟩,⟨Z2136,Z7536,Z2136,Z2136⟩,Z3193,Z5057⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5288,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1482,Z7140,Z1482,Z1482⟩,⟨Z2329,(R Z7711 u89 89),Z2329,Z2329⟩,Z3531⟩,⟨⟨Z510,Z5954,Z510,Z510⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7296 u77 77) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u112 Z2481 112),Z3756⟩,⟨⟨(R Z773 u77 77),(R Z6458 u85 85),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1992,(R (R Z7434 u77 77) u89 89),Z1992,Z1992⟩,Z2991,Z4780⟩,⟨⟨(R u32 Z1210 32),(R Z6964 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2185,(R (R Z7581 u83 83) u89 89),Z2185,Z2185⟩,(R u119 Z3252 119),Z5083⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5353,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1532 32),(R Z7195 u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),Z7771,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3579⟩,⟨⟨(R Z559 u67 67),(R Z6058 u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1819,(R Z7330 u83 83),Z1819,Z1819⟩,Z2748,Z3842⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6784 u77 77),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2025,(R Z7461 u77 77),Z2025,Z2025⟩,Z3052,Z4854⟩,⟨⟨Z1310,Z7002,Z1310,Z1310⟩,⟨Z2217,(R Z7615 u83 83),Z2217,Z2217⟩,Z3335,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5222,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1374,(R (R Z7070 u77 77) u85 85),Z1374,Z1374⟩,⟨(R u48 Z2254 48),(R Z7655 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3436⟩,⟨⟨Z374,Z5467,Z374,Z374⟩,⟨(R u96 Z1605 96),(R Z7235 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),Z7831,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3654⟩,⟨⟨Z628,(R Z6246 u85 85),Z628,Z628⟩,⟨Z1899,Z7374,Z1899,Z1899⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z3877⟩,⟨⟨Z1101,Z6868,Z1101,Z1101⟩,⟨(R u112 Z2076 112),(R Z7505 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3158,Z4935⟩⟩,⟨⟨⟨Z186,Z5259,Z186,Z186⟩,⟨(R u32 Z1432 32),(R Z7109 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,(R Z7690 u89 89),Z2295,Z2295⟩,Z3491⟩,⟨⟨Z472,Z5712,Z472,Z472⟩,⟨(R u96 Z1648 96),Z7263,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2460 48),Z3704⟩,⟨⟨Z735,(R Z6322 u77 77),Z735,Z735⟩,⟨Z1956,(R (R Z7420 u77 77) u83 83),Z1956,Z1956⟩,Z2946,Z4756⟩,⟨⟨(R Z1145 u85 85),(R Z6936 u77 77),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2156,Z7543,Z2156,Z2156⟩,Z3204,Z5062⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5298,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1486,Z7145,Z1486,Z1486⟩,⟨Z2342,Z7733,Z2342,Z2342⟩,Z3546⟩,⟨⟨Z519,Z5974,Z519,Z519⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7302 u77 77),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R u51 (R u49 Z2589 49) 51),Z3761⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6490 u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2007,(R (R Z7441 u77 77) u89 89),Z2007,Z2007⟩,Z3005,Z4800⟩,⟨⟨(R u32 Z1221 32),(R Z6972 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,(R Z7592 u83 83),Z2189,Z2189⟩,Z3260,Z5105⟩⟩,⟨⟨⟨Z309,Z5423,Z309,Z309⟩,⟨(R u96 Z1556 96),(R Z7202 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),Z7777,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3613⟩,⟨⟨Z565,Z6066,Z565,Z565⟩,⟨(R Z1844 u52 52),(R Z7335 u85 85),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R Z2759 u50 50) u53 53),Z3854⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6798,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u48 Z2038 48),(R Z7467 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u116 Z3080 116),Z4862⟩,⟨⟨Z1317,Z7008,Z1317,Z1317⟩,⟨Z2226,(R (R Z7634 u85 85) u89 89),Z2226,Z2226⟩,Z3351,Z5152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5231,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1383,(R Z7079 u77 77),Z1383,Z1383⟩,⟨(R u48 Z2261 48),(R Z7660 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3452⟩,⟨⟨Z379,Z5483,Z379,Z379⟩,⟨(R u32 Z1628 32),(R Z7240 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2430 112),Z3661⟩,⟨⟨(R u5 Z638 5),Z6290,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7399 u77 77) u85 85),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R (R Z2865 u52 52) u55 55),Z3881⟩,⟨⟨Z1114,Z6893,Z1114,Z1114⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7514 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3167,Z4959⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5263,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1450 96),(R Z7116 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,(R Z7698 u89 89),Z2312,Z2312⟩,Z3498⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5738,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1653 96),Z7269,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2471 48),Z3715⟩,⟨⟨Z739,(R Z6342 u77 77),Z739,Z739⟩,⟨Z1962,(R (R Z7424 u77 77) u85 85),Z1962,Z1962⟩,(R (R Z2971 u50 50) u57 57),Z4763⟩,⟨⟨Z1151,(R Z6943 u77 77),Z1151,Z1151⟩,⟨Z2170,(R (R Z7569 u83 83) u85 85),Z2170,Z2170⟩,Z3208,Z5066⟩⟩,⟨⟨⟨Z261,Z5306,Z261,Z261⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z7177 u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R Z2346 u77 77),Z7739,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3557⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6030,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1770,Z7312,Z1770,Z1770⟩,(R u116 Z2672 116),Z3813⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6718 u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2016,(R Z7446 u77 77),Z2016,Z2016⟩,(R u121 Z3026 121),Z4807⟩,⟨⟨(R u96 Z1235 96),(R Z6977 u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2204,(R Z7598 u83 83),Z2204,Z2204⟩,(R u48 (R u32 Z3284 32) 48),Z5122⟩⟩,⟨⟨⟨Z336,Z5434,Z336,Z336⟩,⟨(R u96 Z1561 96),(R (R Z7216 u83 83) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),Z7788,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3617⟩,⟨⟨Z590,(R Z6118 u83 83),Z590,Z590⟩,⟨Z1848,(R Z7344 u89 89),Z1848,Z1848⟩,Z2780,Z3861⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6811 u83 83),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u48 Z2047 48),(R Z7487 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3105,Z4889⟩,⟨⟨Z1350,Z7014,Z1350,Z1350⟩,⟨Z2231,(R (R Z7640 u85 85) u89 89),Z2231,Z2231⟩,Z3395,Z5183⟩⟩⟩,⟨⟨⟨⟨Z141,Z5239,Z141,Z141⟩,⟨(R Z1409 u89 89),Z7086,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2275 112),(R Z7666 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3458⟩,⟨⟨Z404,Z5540,Z404,Z404⟩,⟨(R u32 Z1638 32),Z7249,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2434 112),Z3677⟩,⟨⟨Z678,(R (R Z6304 u77 77) u85 85),Z678,Z678⟩,⟨Z1943,(R Z7406 u77 77),Z1943,Z1943⟩,(R u119 (R u116 Z2873 116) 119),Z3885⟩,⟨⟨Z1133,Z6907,Z1133,Z1133⟩,⟨(R u121 Z2115 121),Z7524,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3181,Z5007⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5267,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1458 96),Z7128,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2317,(R Z7705 u89 89),Z2317,Z2317⟩,Z3514⟩,⟨⟨Z500,Z5746,Z500,Z500⟩,⟨Z1712,Z7284,Z1712,Z1712⟩,(R u112 Z2476 112),Z3724⟩,⟨⟨Z749,(R Z6410 u83 83),Z749,Z749⟩,⟨Z1974,(R (R Z7429 u77 77) u85 85),Z1974,Z1974⟩,(R u121 Z2982 121),Z4773⟩,⟨⟨(R u119 Z1194 119),(R (R Z6960 u83 83) u89 89),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2180,(R (R Z7576 u83 83) u85 85),Z2180,Z2180⟩,Z3234,Z5070⟩⟩,⟨⟨⟨Z292,Z5312,Z292,Z292⟩,⟨(R u32 Z1521 32),(R (R Z7191 u77 77) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),Z7746,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3572⟩,⟨⟨Z542,Z6046,Z542,Z542⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7322 u83 83),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3829⟩,⟨⟨Z883,Z6755,Z883,Z883⟩,⟨(R u119 Z2020 119),(R Z7456 u77 77),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3032,Z4811⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6984 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2210,(R Z7605 u83 83),Z2210,Z2210⟩,(R u112 (R u96 Z3310 96) 112),Z5140⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5438,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),(R Z7222 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),Z7796,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3632⟩,⟨⟨Z614,(R Z6186 u85 85),Z614,Z614⟩,⟨(R u116 Z1856 116),Z7354,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R Z2785 u114 114) u117 117),Z3866⟩,⟨⟨(R Z1015 u52 52),(R Z6822 u85 85),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u112 Z2061 112),(R Z7493 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3121,Z4911⟩,⟨⟨(R Z1355 u89 89),Z7045,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2236,(R Z7644 u85 85),Z2236,Z2236⟩,Z3417,Z5197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z5211,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1360,Z7060,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R Z7651 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3430⟩,⟨⟨Z365,Z5454,Z365,Z365⟩,⟨(R u32 Z1582 32),(R Z7229 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),Z7809,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3641⟩,⟨⟨Z622,Z6226,Z622,Z622⟩,⟨Z1873,Z7368,Z1873,Z1873⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z3874⟩,⟨⟨(R u5 Z1050 5),Z6854,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R u112 Z2071 112),(R Z7502 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 Z3137 121),Z4929⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5254,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1425 32),(R Z7106 u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R Z7687 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3465⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5633,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u96 Z1645 96),Z7258,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2457 48),Z3699⟩,⟨⟨Z695,(R Z6315 u77 77),Z695,Z695⟩,⟨Z1953,(R (R Z7415 u77 77) u83 83),Z1953,Z1953⟩,(R u121 (R u113 Z2933 113) 121),Z4741⟩,⟨⟨(R Z1142 u85 85),Z6923,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2144,Z7537,Z2144,Z2144⟩,Z3194,Z5058⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5289,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1483,Z7142,Z1483,Z1483⟩,⟨Z2332,(R Z7713 u89 89),Z2332,Z2332⟩,Z3534⟩,⟨⟨Z511,Z5955,Z511,Z511⟩,⟨Z1749,(R Z7298 u77 77),Z1749,Z1749⟩,(R u112 Z2483 112),Z3758⟩,⟨⟨(R Z774 u77 77),(R Z6462 u85 85),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1999,(R (R Z7435 u77 77) u89 89),Z1999,Z1999⟩,(R Z2998 u114 114),Z4781⟩,⟨⟨(R u32 Z1215 32),(R Z6966 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2186,(R (R Z7586 u83 83) u89 89),Z2186,Z2186⟩,(R u119 Z3254 119),Z5089⟩⟩,⟨⟨⟨Z300,Z5368,Z300,Z300⟩,⟨(R u32 Z1533 32),(R Z7197 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),Z7773,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3589⟩,⟨⟨(R Z560 u67 67),Z6062,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1822,(R (R Z7332 u85 85) u89 89),Z1822,Z1822⟩,Z2749,Z3847⟩,⟨⟨Z920,(R Z6785 u77 77),Z920,Z920⟩,⟨Z2030,(R Z7463 u77 77),Z2030,Z2030⟩,Z3075,Z4857⟩,⟨⟨Z1313,Z7004,Z1313,Z1313⟩,⟨Z2219,(R Z7616 u83 83),Z2219,Z2219⟩,Z3337,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5224,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1375,(R (R Z7071 u77 77) u89 89),Z1375,Z1375⟩,⟨(R u48 Z2255 48),(R Z7657 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3437⟩,⟨⟨Z375,Z5468,Z375,Z375⟩,⟨(R u96 Z1606 96),(R Z7236 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),Z7847,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3656⟩,⟨⟨(R u5 Z632 5),Z6254,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7375,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2840,Z3878⟩,⟨⟨Z1102,(R Z6886 u77 77),Z1102,Z1102⟩,⟨Z2083,(R Z7507 u85 85),Z2083,Z2083⟩,Z3163,Z4942⟩⟩,⟨⟨⟨Z187,Z5260,Z187,Z187⟩,⟨(R u96 Z1444 96),(R Z7110 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2301,(R Z7695 u89 89),Z2301,Z2301⟩,Z3493⟩,⟨⟨Z475,Z5720,Z475,Z475⟩,⟨(R u96 Z1649 96),Z7264,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2461 48),Z3706⟩,⟨⟨Z736,(R Z6324 u77 77),Z736,Z736⟩,⟨Z1957,(R (R Z7421 u77 77) u83 83),Z1957,Z1957⟩,Z2958,Z4757⟩,⟨⟨(R Z1146 u85 85),(R Z6937 u77 77),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2158,Z7544,Z2158,Z2158⟩,Z3205,Z5063⟩⟩,⟨⟨⟨Z247,Z5303,Z247,Z247⟩,⟨Z1489,Z7149,Z1489,Z1489⟩,⟨(R Z2343 u77 77),Z7734,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3551⟩,⟨⟨Z522,(R Z5982 u85 85),Z522,Z522⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7304 u77 77),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R u51 (R u49 Z2590 49) 51),Z3762⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6514 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u119 Z2009 119),(R (R Z7442 u77 77) u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3006,Z4802⟩,⟨⟨Z1224,(R Z6973 u85 85),Z1224,Z1224⟩,⟨Z2192,(R Z7594 u83 83),Z2192,Z2192⟩,(R u48 (R u32 Z3274 32) 48),Z5110⟩⟩,⟨⟨⟨Z310,Z5431,Z310,Z310⟩,⟨(R u96 Z1557 96),Z7206,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),Z7779,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3614⟩,⟨⟨Z567,Z6074,Z567,Z567⟩,⟨Z1845,(R Z7336 u85 85),Z1845,Z1845⟩,Z2774,Z3858⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z6806 u83 83) u85 85),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u48 Z2039 48),(R Z7471 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u116 Z3086 116),Z4863⟩,⟨⟨Z1327,Z7009,Z1327,Z1327⟩,⟨Z2228,(R (R Z7635 u85 85) u89 89),Z2228,Z2228⟩,Z3352,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1385,(R Z7080 u77 77),Z1385,Z1385⟩,⟨(R u112 Z2269 112),(R Z7662 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3454⟩,⟨⟨Z380,Z5499,Z380,Z380⟩,⟨(R u32 Z1629 32),(R Z7241 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2431 112),Z3666⟩,⟨⟨Z671,(R Z6294 u77 77),Z671,Z671⟩,⟨Z1924,(R Z7401 u77 77),Z1924,Z1924⟩,(R Z2866 u52 52),Z3882⟩,⟨⟨Z1119,(R Z6902 u77 77),Z1119,Z1119⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7515 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3175,Z4981⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5264,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1452 96),(R Z7117 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2313,(R Z7702 u89 89),Z2313,Z2313⟩,Z3505⟩,⟨⟨Z488,Z5743,Z488,Z488⟩,⟨(R u96 Z1655 96),Z7270,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2472 112),Z3716⟩,⟨⟨Z740,(R Z6346 u77 77),Z740,Z740⟩,⟨Z1967,(R (R Z7425 u77 77) u85 85),Z1967,Z1967⟩,(R u121 Z2973 121),Z4766⟩,⟨⟨(R Z1173 u55 55),Z6950,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2176,(R (R Z7570 u83 83) u85 85),Z2176,Z2176⟩,Z3210,Z5067⟩⟩,⟨⟨⟨Z262,Z5307,Z262,Z262⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z7180,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R Z2347 u77 77),Z7740,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3559⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6034,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u51 Z1773 51),Z7313,(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u116 Z2673 116),Z3823⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6739,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u119 Z2017 119),(R Z7452 u77 77),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u121 Z3028 121),Z4808⟩,⟨⟨(R u96 Z1242 96),(R Z6980 u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2205,(R Z7600 u83 83),Z2205,Z2205⟩,(R u112 (R u96 Z3300 96) 112),Z5127⟩⟩,⟨⟨⟨Z346,Z5435,Z346,Z346⟩,⟨(R u32 Z1573 32),(R Z7217 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z7789,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3618⟩,⟨⟨Z591,(R Z6122 u85 85),Z591,Z591⟩,⟨(R u116 Z1850 116),(R Z7345 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R Z2781 u114 114) u117 117),Z3862⟩,⟨⟨Z989,(R (R Z6818 u85 85) u89 89),Z989,Z989⟩,⟨(R u48 Z2048 48),(R (R Z7489 u83 83) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3108,Z4903⟩,⟨⟨Z1351,Z7015,Z1351,Z1351⟩,⟨Z2232,(R (R Z7641 u85 85) u89 89),Z2232,Z2232⟩,Z3397,Z5184⟩⟩⟩,⟨⟨⟨⟨Z158,Z5242,Z158,Z158⟩,⟨(R Z1411 u83 83),Z7087,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u112 Z2279 112),(R Z7668 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3460⟩,⟨⟨Z405,Z5541,Z405,Z405⟩,⟨(R u32 Z1640 32),Z7250,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2435 112),Z3679⟩,⟨⟨Z679,(R (R Z6306 u77 77) u89 89),Z679,Z679⟩,⟨Z1946,(R (R (R Z7411 u77 77) u83 83) u85 85),Z1946,Z1946⟩,(R u121 (R u113 Z2921 113) 121),Z3886⟩,⟨⟨Z1134,Z6908,Z1134,Z1134⟩,⟨Z2116,Z7531,Z2116,Z2116⟩,Z3182,Z5012⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5272,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1476,Z7129,Z1476,Z1476⟩,⟨Z2318,(R Z7707 u89 89),Z2318,Z2318⟩,Z3515⟩,⟨⟨Z501,Z5879,Z501,Z501⟩,⟨Z1723,Z7291,Z1723,Z1723⟩,(R u112 Z2477 112),Z3733⟩,⟨⟨Z768,(R Z6438 u83 83),Z768,Z768⟩,⟨Z1976,(R (R Z7431 u77 77) u85 85),Z1976,Z1976⟩,Z2984,Z4774⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6961 u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2182,(R (R Z7577 u83 83) u85 85),Z2182,Z2182⟩,(R Z3235 u55 55),Z5071⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5314,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1522 32),(R Z7192 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z7747,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3575⟩,⟨⟨Z544,Z6048,Z544,Z544⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7323 u83 83),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3830⟩,⟨⟨Z894,Z6756,Z894,Z894⟩,⟨Z2021,(R Z7458 u77 77),Z2021,Z2021⟩,Z3035,Z4828⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6992,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2211,(R Z7609 u83 83),Z2211,Z2211⟩,Z3326,Z5141⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5439,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1578 32),(R Z7224 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),Z7798,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3633⟩,⟨⟨Z616,(R Z6188 u85 85),Z616,Z616⟩,⟨(R u116 Z1858 116),Z7362,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u119 Z2821 119),Z3868⟩,⟨⟨(R u116 Z1028 116),Z6840,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u112 Z2064 112),(R Z7496 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3130 u53 53) u57 57),Z4916⟩,⟨⟨(R Z1356 u89 89),Z7052,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2238,(R Z7645 u85 85),Z2238,Z2238⟩,Z3418,Z5198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5214,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1363,Z7061,Z1363,Z1363⟩,⟨(R u48 Z2249 48),(R Z7652 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3433⟩,⟨⟨Z366,Z5459,Z366,Z366⟩,⟨(R u96 Z1603 96),(R Z7230 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),Z7811,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3644⟩,⟨⟨(R u5 Z626 5),Z6230,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u5 Z1880 5),Z7369,(R u5 Z1880 5),(R u5 Z1880 5)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z3875⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6856,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u112 Z2073 112),(R Z7503 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 Z3143 121),Z4932⟩⟩,⟨⟨⟨Z184,Z5256,Z184,Z184⟩,⟨(R u32 Z1430 32),(R (R Z7107 u85 85) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),(R Z7688 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3467⟩,⟨⟨Z459,Z5658,Z459,Z459⟩,⟨(R u96 Z1646 96),Z7260,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2458 48),Z3701⟩,⟨⟨Z697,(R Z6318 u77 77),Z697,Z697⟩,⟨Z1954,(R (R Z7416 u77 77) u83 83),Z1954,Z1954⟩,(R u121 (R u113 Z2936 113) 121),Z4751⟩,⟨⟨(R Z1143 u85 85),(R (R Z6933 u77 77) u83 83),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2145,Z7538,Z2145,Z2145⟩,Z3202,Z5059⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z5290,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1484,Z7143,Z1484,Z1484⟩,⟨Z2335,(R Z7715 u89 89),Z2335,Z2335⟩,Z3536⟩,⟨⟨Z512,Z5963,Z512,Z512⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7299 u77 77),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u112 Z2485 112),Z3759⟩,⟨⟨Z775,(R Z6464 u85 85),Z775,Z775⟩,⟨(R Z2002 u55 55),(R (R Z7436 u77 77) u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2999,Z4782⟩,⟨⟨(R u32 Z1218 32),(R Z6969 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2187,(R Z7588 u83 83),Z2187,Z2187⟩,(R u119 Z3255 119),Z5097⟩⟩,⟨⟨⟨(R u5 Z302 5),Z5375,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u32 Z1535 32),(R Z7199 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),Z7774,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3595⟩,⟨⟨(R Z562 u67 67),Z6063,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1840,(R Z7333 u85 85),Z1840,Z1840⟩,Z2754,Z3848⟩,⟨⟨Z921,(R Z6786 u77 77),Z921,Z921⟩,⟨(R u48 Z2032 48),(R Z7465 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3077 u52 52),Z4858⟩,⟨⟨Z1315,Z7006,Z1315,Z1315⟩,⟨Z2223,(R Z7617 u83 83),Z2223,Z2223⟩,Z3339,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5227,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1376,(R Z7073 u77 77),Z1376,Z1376⟩,⟨(R u48 Z2259 48),(R Z7658 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3439⟩,⟨⟨Z377,Z5469,Z377,Z377⟩,⟨(R u96 Z1607 96),(R Z7238 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2428 112),Z3658⟩,⟨⟨(R u5 Z633 5),Z6274,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z7376,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R (R Z2861 u52 52) u55 55),Z3879⟩,⟨⟨Z1105,(R Z6889 u85 85),Z1105,Z1105⟩,⟨Z2084,(R Z7510 u85 85),Z2084,Z2084⟩,Z3164,Z4953⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5261,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1445 96),(R Z7111 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2305,(R Z7696 u89 89),Z2305,Z2305⟩,Z3495⟩,⟨⟨Z478,Z5727,Z478,Z478⟩,⟨(R u96 Z1650 96),Z7265,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2462 48),Z3708⟩,⟨⟨Z737,(R Z6330 u77 77),Z737,Z737⟩,⟨Z1959,(R (R Z7422 u77 77) u83 83),Z1959,Z1959⟩,Z2959,Z4758⟩,⟨⟨Z1147,(R Z6938 u77 77),Z1147,Z1147⟩,⟨Z2159,(R (R (R Z7567 u83 83) u85 85) u89 89),Z2159,Z2159⟩,Z3206,Z5064⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5304,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1490,Z7150,Z1490,Z1490⟩,⟨(R Z2344 u77 77),Z7736,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3553⟩,⟨⟨Z531,Z5990,Z531,Z531⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7306 u77 77),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R u51 (R u49 Z2591 49) 51),Z3763⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6530 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2014,(R Z7444 u77 77),Z2014,Z2014⟩,Z3018,Z4803⟩,⟨⟨(R u96 Z1229 96),(R Z6974 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2202,(R Z7595 u83 83),Z2202,Z2202⟩,(R u48 (R u32 Z3280 32) 48),Z5116⟩⟩,⟨⟨⟨Z334,Z5432,Z334,Z334⟩,⟨(R u96 Z1558 96),Z7207,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),Z7780,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3615⟩,⟨⟨Z580,Z6090,Z580,Z580⟩,⟨Z1846,(R Z7340 u85 85),Z1846,Z1846⟩,Z2775,Z3859⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6808 u83 83),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u48 Z2041 48),(R Z7473 u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u116 Z3092 116),Z4865⟩,⟨⟨Z1347,Z7011,Z1347,Z1347⟩,⟨Z2229,(R (R Z7636 u85 85) u89 89),Z2229,Z2229⟩,Z3393,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5233,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7082 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2273 112),(R Z7664 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3455⟩,⟨⟨Z386,Z5503,Z386,Z386⟩,⟨(R u32 Z1633 32),(R Z7245 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2432 112),Z3671⟩,⟨⟨Z676,(R (R Z6298 u77 77) u83 83),Z676,Z676⟩,⟨Z1930,(R Z7402 u77 77),Z1930,Z1930⟩,(R u119 (R u116 Z2867 116) 119),Z3883⟩,⟨⟨Z1120,(R Z6904 u83 83),Z1120,Z1120⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7522,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3179,Z4992⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5265,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1456 96),(R Z7119 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2314,(R Z7703 u89 89),Z2314,Z2314⟩,Z3510⟩,⟨⟨Z489,Z5744,Z489,Z489⟩,⟨(R u96 Z1656 96),Z7271,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2473 112),Z3719⟩,⟨⟨Z747,Z6362,Z747,Z747⟩,⟨Z1969,(R (R Z7426 u77 77) u85 85),Z1969,Z1969⟩,(R u121 Z2978 121),Z4770⟩,⟨⟨(R Z1174 u55 55),Z6951,(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨Z2177,(R (R Z7571 u83 83) u85 85),Z2177,Z2177⟩,Z3211,Z5068⟩⟩,⟨⟨⟨Z263,Z5308,Z263,Z263⟩,⟨Z1519,(R (R Z7189 u77 77) u83 83),Z1519,Z1519⟩,⟨Z2348,Z7741,Z2348,Z2348⟩,Z3560⟩,⟨⟨Z539,Z6038,Z539,Z539⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7320 u83 83) u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u116 Z2674 116),Z3826⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6740,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2018,(R Z7453 u77 77),Z2018,Z2018⟩,(R u121 Z3029 121),Z4809⟩,⟨⟨(R u96 Z1244 96),(R Z6981 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2206,(R Z7602 u83 83),Z2206,Z2206⟩,(R u112 (R u96 Z3306 96) 112),Z5128⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5436,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1574 32),(R Z7218 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),Z7794,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3619⟩,⟨⟨Z600,(R Z6174 u77 77),Z600,Z600⟩,⟨(R u116 Z1852 116),(R Z7346 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R Z2782 u114 114) u117 117),Z3863⟩,⟨⟨Z992,(R Z6820 u85 85),Z992,Z992⟩,⟨(R u48 Z2050 48),(R Z7491 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3109,Z4904⟩,⟨⟨Z1353,(R Z7038 u77 77),Z1353,Z1353⟩,⟨Z2233,(R (R Z7642 u85 85) u89 89),Z2233,Z2233⟩,Z3399,Z5185⟩⟩⟩,⟨⟨⟨⟨Z159,Z5243,Z159,Z159⟩,⟨(R u32 Z1418 32),(R (R Z7095 u83 83) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2280 112),(R Z7670 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3462⟩,⟨⟨(R u65 Z434 65),Z5601,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1642 32),Z7252,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2436 112),Z3680⟩,⟨⟨Z680,(R Z6310 u77 77),Z680,Z680⟩,⟨Z1948,(R (R (R Z7412 u77 77) u83 83) u89 89),Z1948,Z1948⟩,(R u121 (R u113 Z2924 113) 121),Z4733⟩,⟨⟨Z1138,Z6909,Z1138,Z1138⟩,⟨(R u121 Z2125 121),Z7532,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3184,Z5014⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5280,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1480,Z7137,Z1480,Z1480⟩,⟨Z2319,(R Z7709 u89 89),Z2319,Z2319⟩,Z3521⟩,⟨⟨Z506,(R Z5895 u77 77),Z506,Z506⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7294 u77 77) u83 83),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u112 Z2478 112),Z3735⟩,⟨⟨(R Z771 u77 77),(R (R Z6450 u85 85) u89 89),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1977,(R (R Z7432 u77 77) u85 85),Z1977,Z1977⟩,Z2985,Z4776⟩,⟨⟨(R u32 Z1206 32),(R Z6962 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2183,(R (R Z7578 u83 83) u89 89),Z2183,Z2183⟩,(R Z3236 u55 55),Z5072⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5342,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1523 32),(R Z7193 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),Z7753,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3577⟩,⟨⟨Z545,(R Z6050 u83 83),Z545,Z545⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7324 u83 83),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3831⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6767 u85 85),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z2022 119),(R Z7459 u77 77),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u121 Z3037 121),Z4839⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6993,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2212,(R Z7611 u83 83),Z2212,Z2212⟩,Z3328,Z5142⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5440,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1579 32),(R Z7225 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),Z7800,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3635⟩,⟨⟨Z617,(R Z6190 u89 89),Z617,Z617⟩,⟨(R u116 Z1860 116),Z7363,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u119 Z2822 119),Z3869⟩,⟨⟨(R u116 Z1030 116),Z6848,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u112 Z2065 112),(R Z7498 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3131 u53 53) u57 57),Z4923⟩,⟨⟨(R Z1357 u89 89),(R Z7053 u77 77),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2242,(R Z7647 u85 85),Z2242,Z2242⟩,Z3420,Z5203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z5217,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1372,(R (R Z7069 u77 77) u83 83),Z1372,Z1372⟩,⟨(R u48 Z2253 48),(R Z7653 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3434⟩,⟨⟨Z372,Z5460,Z372,Z372⟩,⟨(R u96 Z1604 96),(R Z7231 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z7816,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3653⟩,⟨⟨(R u5 Z627 5),Z6238,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7370,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z3876⟩,⟨⟨Z1095,Z6861,Z1095,Z1095⟩,⟨(R u112 Z2074 112),(R Z7504 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3155 u117 117),Z4933⟩⟩,⟨⟨⟨Z185,Z5258,Z185,Z185⟩,⟨(R u32 Z1431 32),(R Z7108 u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2292,(R Z7689 u89 89),Z2292,Z2292⟩,Z3488⟩,⟨⟨Z471,Z5661,Z471,Z471⟩,⟨(R u96 Z1647 96),Z7262,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2459 48),Z3703⟩,⟨⟨(R Z720 u77 77),(R Z6320 u77 77),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1955,(R (R Z7418 u77 77) u83 83),Z1955,Z1955⟩,(R u121 (R Z2942 u89 89) 121),Z4753⟩,⟨⟨(R Z1144 u85 85),(R (R Z6934 u77 77) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2146,Z7539,Z2146,Z2146⟩,Z3203,Z5060⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5293,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1485,Z7144,Z1485,Z1485⟩,⟨Z2338,(R Z7716 u89 89),Z2338,Z2338⟩,Z3540⟩,⟨⟨Z518,(R Z5970 u77 77),Z518,Z518⟩,⟨(R Z1760 u97 97),(R Z7300 u77 77),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u112 Z2487 112),Z3760⟩,⟨⟨Z777,(R Z6474 u85 85),Z777,Z777⟩,⟨Z2004,(R (R Z7437 u77 77) u89 89),Z2004,Z2004⟩,(R u51 Z3004 51),Z4789⟩,⟨⟨(R u32 Z1219 32),(R (R Z6971 u85 85) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2188,(R Z7590 u83 83),Z2188,Z2188⟩,(R u119 Z3257 119),Z5103⟩⟩,⟨⟨⟨Z308,Z5418,Z308,Z308⟩,⟨(R u96 Z1549 96),(R Z7201 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),Z7775,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3596⟩,⟨⟨(R Z563 u67 67),Z6064,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1843 u52 52),(R Z7334 u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R (R Z2757 u50 50) u53 53),Z3849⟩,⟨⟨Z923,(R Z6792 u77 77),Z923,Z923⟩,⟨(R u48 Z2035 48),(R Z7466 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3078 u52 52),Z4861⟩,⟨⟨Z1316,Z7007,Z1316,Z1316⟩,⟨Z2224,(R (R Z7633 u85 85) u89 89),Z2224,Z2224⟩,Z3341,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5230,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1380,(R Z7074 u77 77),Z1380,Z1380⟩,⟨(R u48 Z2260 48),(R Z7659 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3451⟩,⟨⟨Z378,Z5470,Z378,Z378⟩,⟨(R u32 Z1627 32),(R Z7239 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2429 112),Z3660⟩,⟨⟨Z634,Z6282,Z634,Z634⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z7398 u77 77) u83 83),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R Z2864 u55 55),Z3880⟩,⟨⟨Z1113,Z6892,Z1113,Z1113⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7513 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3166,Z4956⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5262,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1446 96),(R Z7115 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2311,(R Z7697 u89 89),Z2311,Z2311⟩,Z3496⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5733,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1652 96),Z7267,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2466 48),Z3710⟩,⟨⟨Z738,(R Z6338 u77 77),Z738,Z738⟩,⟨Z1960,(R (R (R Z7423 u77 77) u85 85) u89 89),Z1960,Z1960⟩,(R (R Z2970 u50 50) u57 57),Z4762⟩,⟨⟨Z1148,(R Z6939 u77 77),Z1148,Z1148⟩,⟨Z2162,(R (R Z7568 u83 83) u85 85),Z2162,Z2162⟩,Z3207,Z5065⟩⟩,⟨⟨⟨(R u5 Z255 5),Z5305,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z7173 u77 77),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R Z2345 u77 77),Z7738,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3555⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6026,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1765,Z7311,Z1765,Z1765⟩,(R u116 Z2671 116),Z3764⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6686,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u119 Z2015 119),(R Z7445 u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u51 Z3019 51),Z4804⟩,⟨⟨(R u96 Z1232 96),(R Z6975 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2203,(R Z7597 u83 83),Z2203,Z2203⟩,(R u48 (R u32 Z3283 32) 48),Z5117⟩⟩,⟨⟨⟨Z335,Z5433,Z335,Z335⟩,⟨(R u96 Z1560 96),(R (R Z7215 u83 83) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),Z7781,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3616⟩,⟨⟨Z588,(R Z6110 u77 77),Z588,Z588⟩,⟨(R u116 Z1847 116),(R Z7342 u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2776,Z3860⟩,⟨⟨(R u51 Z945 51),(R Z6809 u83 83),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u48 Z2045 48),(R Z7482 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3101,Z4866⟩,⟨⟨Z1348,Z7013,Z1348,Z1348⟩,⟨Z2230,(R (R Z7638 u85 85) u89 89),Z2230,Z2230⟩,Z3394,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5236,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7083 u85 85),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2274 112),(R Z7665 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3456⟩,⟨⟨Z403,Z5537,Z403,Z403⟩,⟨(R u32 Z1636 32),Z7248,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2433 112),Z3675⟩,⟨⟨Z677,(R (R Z6302 u77 77) u85 85),Z677,Z677⟩,⟨Z1934,(R Z7403 u77 77),Z1934,Z1934⟩,(R u119 (R u116 Z2872 116) 119),Z3884⟩,⟨⟨Z1121,(R Z6905 u85 85),Z1121,Z1121⟩,⟨Z2110,Z7523,Z2110,Z2110⟩,Z3180,Z4996⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5266,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1457 96),(R Z7120 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2315,(R Z7704 u89 89),Z2315,Z2315⟩,Z3512⟩,⟨⟨Z491,Z5745,Z491,Z491⟩,⟨(R u96 Z1658 96),Z7277,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2474 112),Z3722⟩,⟨⟨Z748,Z6374,Z748,Z748⟩,⟨Z1970,(R (R Z7427 u77 77) u85 85),Z1970,Z1970⟩,(R u121 Z2979 121),Z4771⟩,⟨⟨(R u119 Z1184 119),(R (R Z6959 u83 83) u85 85),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2179,(R (R Z7575 u83 83) u85 85),Z2179,Z2179⟩,(R Z3233 u55 55),Z5069⟩⟩,⟨⟨⟨Z286,Z5310,Z286,Z286⟩,⟨(R u32 Z1520 32),(R (R Z7190 u77 77) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),Z7745,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3561⟩,⟨⟨Z541,(R Z6042 u77 77),Z541,Z541⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7321 u83 83) u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3827⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6751 u83 83),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u119 Z2019 119),(R Z7454 u77 77),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3031,Z4810⟩,⟨⟨(R u96 Z1247 96),(R Z6983 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2209,(R Z7603 u83 83),Z2209,Z2209⟩,(R u112 (R u96 Z3309 96) 112),Z5133⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5437,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1575 32),(R Z7220 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2401,Z7795,Z2401,Z2401⟩,Z3620⟩,⟨⟨Z612,(R Z6175 u77 77),Z612,Z612⟩,⟨(R u116 Z1854 116),Z7353,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2783 u114 114) u117 117),Z3864⟩,⟨⟨(R Z1013 u52 52),(R Z6821 u85 85),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u112 Z2058 112),(R Z7492 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3115,Z4910⟩,⟨⟨(R Z1354 u89 89),Z7044,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2235,(R Z7643 u85 85),Z2235,Z2235⟩,Z3412,Z5186⟩⟩⟩,⟨⟨⟨⟨Z160,Z5247,Z160,Z160⟩,⟨(R u32 Z1419 32),(R Z7099 u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),(R Z7671 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3463⟩,⟨⟨(R u65 Z441 65),Z5603,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1643 96),Z7255,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2437 112),Z3688⟩,⟨⟨Z692,(R Z6311 u77 77),Z692,Z692⟩,⟨Z1950,(R (R Z7413 u77 77) u83 83),Z1950,Z1950⟩,(R u121 (R u113 Z2927 113) 121),Z4734⟩,⟨⟨Z1139,(R Z6919 u83 83),Z1139,Z1139⟩,⟨(R Z2131 u97 97),Z7534,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3191,Z5016⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5287,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1481,Z7138,Z1481,Z1481⟩,⟨Z2326,(R Z7710 u89 89),Z2326,Z2326⟩,Z3528⟩,⟨⟨Z508,Z5951,Z508,Z508⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7295 u77 77) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u112 Z2480 112),Z3741⟩,⟨⟨(R Z772 u77 77),(R Z6454 u85 85),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1988,(R (R Z7433 u77 77) u85 85),Z1988,Z1988⟩,Z2988,Z4779⟩,⟨⟨(R u32 Z1209 32),(R Z6963 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2184,(R (R Z7580 u83 83) u89 89),Z2184,Z2184⟩,(R u119 Z3248 119),Z5078⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5345,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1531 32),(R Z7194 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2359 48),Z7769,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3578⟩,⟨⟨Z557,(R Z6054 u85 85),Z557,Z557⟩,⟨Z1818,(R Z7325 u83 83),Z1818,Z1818⟩,Z2734,Z3832⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6780 u77 77) u83 83),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z2023 119),(R Z7460 u77 77),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3044,Z4849⟩,⟨⟨Z1307,Z7001,Z1307,Z1307⟩,⟨Z2214,(R Z7613 u83 83),Z2214,Z2214⟩,Z3333,Z5143⟩⟩,⟨⟨⟨Z353,Z5441,Z353,Z353⟩,⟨(R u32 Z1580 32),(R (R Z7227 u85 85) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),Z7801,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3637⟩,⟨⟨(R u5 Z620 5),Z6202,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨Z1866,Z7365,Z1866,Z1866⟩,(R u119 Z2823 119),Z3872⟩,⟨⟨(R u116 Z1031 116),Z6851,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u112 Z2067 112),(R Z7499 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 Z3132 121),Z4926⟩,⟨⟨(R Z1358 u89 89),(R Z7056 u85 85),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u48 Z2243 48),(R Z7649 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3424,Z5208⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21852 ok21852)
