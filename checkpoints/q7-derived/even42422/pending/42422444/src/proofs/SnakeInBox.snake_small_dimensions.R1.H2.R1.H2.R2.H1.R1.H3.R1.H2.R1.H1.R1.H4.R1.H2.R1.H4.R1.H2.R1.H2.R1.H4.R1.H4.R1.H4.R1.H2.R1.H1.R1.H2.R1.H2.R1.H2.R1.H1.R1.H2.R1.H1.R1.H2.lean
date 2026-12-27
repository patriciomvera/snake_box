import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s21227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 81367216242708) (lf 57349) (lf 57349)) (node (lf 12416639129) (lf 7748542345840383574084) (lf 12416639129) (lf 12416639129)) (lf 139104396091597) (lf 774708755769425936)) (node (node (lf 5167620101) (lf 7453376400973216923670) (lf 5167620101) (lf 5167620101)) (lf 1459212463588810756) (lf 113643749955258445950812216) (lf 918836589504331834)) (node (node (lf 10671595659) (lf 135247849914404) (lf 10671595659) (lf 10671595659)) (lf 7583965261) (lf 3178765) (lf 7305550239107557474312)) (node (node (lf 3288719405) (lf 115454224252970) (lf 3288719405) (lf 3288719405)) (lf 16846119123) (lf 3490121) (lf 78067876003854))) (node (node (node (lf 565253) (lf 1125981278890770452) (lf 565253) (lf 565253)) (node (lf 16845889723) (lf 945864780378947654) (lf 16845889723) (lf 16845889723)) (lf 139653681889454) (lf 819744752848519196)) (node (node (lf 927828394321764490) (lf 115454224154660) (lf 927828394321764490) (lf 927828394321764490)) (lf 113263121064130) (lf 140204713140411) (lf 1135023665269669972)) (node (node (lf 270361) (lf 137447141097510) (lf 270361) (lf 270361)) (lf 48933972369477) (lf 3408153) (lf 74773770305544)) (node (node (lf 16174686353) (lf 1062958370958917674) (lf 16174686353) (lf 16174686353)) (lf 6376054863) (lf 3391835) (lf 78068681359374))) (node (node (node (lf 4765048839) (lf 1098959680724336660) (lf 4765048839) (lf 4765048839)) (node (lf 12685058205) (lf 1108000964973756498) (lf 12685058205) (lf 12685058205)) (lf 66528305913909) (lf 783720904101576748)) (node (node (lf 10182981059645284720644) (lf 107756703334436) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 50032947060747) (lf 139105067180221) (lf 7822230227550390878248)) (node (node (lf 31338833174565) (lf 1107993268392067110) (lf 31338833174565) (lf 31338833174565)) (lf 1098995421161226388) (lf 3211559) (lf 882780298319052808)) (node (node (lf 64324987297813) (lf 1099008059235991594) (lf 64324987297813) (lf 64324987297813)) (lf 16443547845) (lf 3375473) (lf 891790798524825614))) (node (node (node (lf 1138699) (lf 891795194289373206) (lf 1138699) (lf 1138699)) (lf 96718788214909369626001440) (lf 8523800663) (lf 1135002774548742190)) (node (node (lf 100615985504407) (lf 1062958370958917668) (lf 100615985504407) (lf 100615985504407)) (lf 130305886871749) (lf 3187075) (lf 134148203511841)) (node (node (lf 3020251173) (lf 1062964968028782630) (lf 3020251173) (lf 3020251173)) (lf 5973401625) (lf 3326259) (lf 909801898499457032)) (node (node (lf 93696104730989123407757334) (lf 1062960569982206002) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 66527500509225) (lf 3187075) (lf 945837291111481364)))) (node (node (node (node (lf 1138821) (lf 945837291111530516) (lf 1138821) (lf 1138821)) (node (lf 16711622837) (lf 9224281871739832057924) (lf 16711622837) (lf 16711622837)) (lf 9298240007368016167084) (lf 981874338628845584)) (node (node (lf 9887797121271134765060) (lf 9224263832052555104278) (lf 9887797121271134765060) (lf 9887797121271134765060)) (lf 7822338331541218279556) (lf 16712122612) (lf 981894680869027912)) (node (node (lf 119857371906186) (lf 1108019656671526948) (lf 119857371906186) (lf 119857371906186)) (lf 1728595) (lf 3244303) (lf 666607518621007880)) (node (node (lf 3288703017) (lf 135247849472042) (lf 3288703017) (lf 3288703017)) (lf 2072795) (lf 3260747) (lf 1062927584633061390))) (node (node (node (lf 10000343173) (lf 9002893894868871446548) (lf 10000343173) (lf 10000343173)) (node (lf 4094124077) (lf 1126008766681907270) (lf 4094124077) (lf 4094124077)) (lf 13577380161131920359472) (lf 981874339434151964)) (node (node (lf 1140973577) (lf 135247849373732) (lf 1140973577) (lf 1140973577)) (lf 44535120453701) (lf 9298289549712696230074) (lf 1135026963804553306)) (node (node (lf 1315075283132653572) (lf 115454224252966) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 64327135043605) (lf 3391773) (lf 74769609572360)) (node (node (lf 168229171789875) (lf 945866977925742634) (lf 168229171789875) (lf 168229171789875)) (lf 729169) (lf 3440993) (lf 78072305238030))) (node (node (node (lf 40134925950983) (lf 82465922514966) (lf 40134925950983) (lf 40134925950983)) (node (lf 16980091037) (lf 1099008059235991656) (lf 16980091037) (lf 16980091037)) (lf 1675407238955171892) (lf 900814494413422636)) (node (node (lf 117108525670533) (lf 6979731492) (lf 117108525670533) (lf 117108525670533)) (lf 8634058124478226456770) (lf 1139548161054703804) (lf 7527082324569524437036)) (node (node (lf 57727112224777) (lf 108858631045158) (lf 57727112224777) (lf 57727112224777)) (lf 47834326425623) (lf 3457321) (lf 74773770354696)) (node (node (lf 134152768102548) (lf 891820483057057842) (lf 134152768102548) (lf 134152768102548)) (lf 860199) (lf 3506545) (lf 1062927584633618446))) (node (node (node (lf 2885804043) (lf 1062931982679588886) (lf 2885804043) (lf 2885804043)) (lf 1548473) (lf 13798732086666477617206) (lf 963869287243235380)) (node (node (lf 117658348617879) (lf 945866977925742628) (lf 117658348617879) (lf 117658348617879)) (lf 1695823) (lf 3260675) (lf 8657453094)) (node (node (lf 7315234853) (lf 129749620686886) (lf 7315234853) (lf 7315234853)) (lf 8120901705) (lf 3375425) (lf 1062924286098735112)) (node (node (lf 135252279746710) (lf 115455700910130) (lf 135252279746710) (lf 135252279746710)) (lf 2056427) (lf 3309947) (lf 1125981278890655764)))) (node (node (node (node (lf 106663500660868) (lf 1125981278890704916) (lf 106663500660868) (lf 106663500660868)) (node (lf 1531963) (lf 1098986069003403332) (lf 1531963) (lf 1531963)) (lf 17114734799) (lf 810737553325326360)) (node (node (lf 43433863553039) (lf 1098960780235964438) (lf 43433863553039) (lf 43433863553039)) (lf 1630279) (lf 16712106168) (lf 981896879892283468)) (node (node (lf 1279055281669775380) (lf 107756703268902) (lf 1279055281669775380) (lf 1279055281669775380)) (lf 185823505580115) (lf 3178773) (lf 7305586267904576503816)) (node (node (lf 11879702697) (lf 945863679390810154) (lf 11879702697) (lf 11879702697)) (lf 1745053) (lf 3162451) (lf 891790796242862094))) (node (node (node (lf 1543577607) (lf 909808495569223700) (lf 1543577607) (lf 1543577607)) (node (lf 8389107765) (lf 8707809069770579001418) (lf 8389107765) (lf 8389107765)) (lf 16846332147) (lf 810737553727979550)) (node (node (lf 11812348046) (lf 108856349114404) (lf 11812348046) (lf 11812348046)) (lf 44535120437257) (lf 68727329366077) (lf 1144052854756982908)) (node (node (lf 3691323431) (lf 135247849472038) (lf 3691323431) (lf 3691323431)) (lf 14295916693) (lf 3522845) (lf 909801896485896200)) (node (node (lf 31339638579221) (lf 1107996566926999594) (lf 31339638579221) (lf 31339638579221)) (lf 1876163) (lf 3539297) (lf 891790796242960398))) (node (node (node (lf 110510650499205) (lf 945838390623109142) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228341791) (lf 9224471044914414518380) (lf 4228341791) (lf 4228341791)) (lf 139104664330421) (lf 963864889196724268)) (node (node (lf 954862087519248516) (lf 909834881834975268) (lf 954862087519248516) (lf 954862087519248516)) (lf 1679437) (lf 140204578889919) (lf 8043591158634331406380)) (node (node (lf 12349415560) (lf 1126008766681628710) (lf 12349415560) (lf 12349415560)) (lf 118211661586583) (lf 3309867) (lf 1125974681821003784)) (node (node (lf 31339772796951) (lf 1062957271447273522) (lf 31339772796951) (lf 31339772796951)) (lf 1612353544764571686) (lf 3342709) (lf 675621310516346900))) (node (node (node (lf 13624270987) (lf 82466727870486) (lf 13624270987) (lf 13624270987)) (lf 1614019) (lf 136905775308983) (lf 1135006073083625524)) (node (node (lf 13745439023113) (lf 1107996566926999588) (lf 13745439023113) (lf 13745439023113)) (lf 113813078204559) (lf 3350935) (lf 115454224154657)) (node (node (lf 15839232173) (lf 1099008059235991590) (lf 15839232173) (lf 15839232173)) (lf 67626072694859) (lf 3506497) (lf 666610812726706190)) (node (node (lf 8120639543) (lf 135247849914418) (lf 8120639543) (lf 8120639543)) (lf 68727060930637) (lf 3416479) (lf 891794094777745428)))) (node (node (node (node (lf 2483101701) (lf 945837291111596052) (lf 2483101701) (lf 2483101701)) (node (lf 67623924949035) (lf 9224434994127162933316) (lf 67623924949035) (lf 67623924949035)) (lf 17114456239) (lf 756694358065217564)) (node (node (lf 113809185431691) (lf 3355754532) (lf 113809185431691) (lf 113809185431691)) (lf 4899528711) (lf 68727731871803) (lf 1144026466477916236)) (node (node (lf 10551960982613844549646) (lf 6979665958) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1089988771796639938) (lf 3326229) (lf 74770146426888)) (node (node (lf 11879686289) (lf 1107993268392067114) (lf 11879686289) (lf 11879686289)) (lf 1135026967093543068) (lf 3342675) (lf 1062927584633077774))) (node (node (node (lf 2617368583) (lf 945837292588253204) (lf 2617368583) (lf 2617368583)) (node (lf 12685107381) (lf 9003074068540780544074) (lf 12685107381) (lf 12685107381)) (lf 16846315731) (lf 810740302842593320)) (node (node (lf 46731190542357) (lf 129749620178980) (lf 46731190542357) (lf 46731190542357)) (lf 13490503816) (lf 14020102025498824900668) (lf 6641602571436743295004)) (node (node (lf 3691307015) (lf 945863679390810150) (lf 3691307015) (lf 3691307015)) (lf 16443416773) (lf 3227941) (lf 1098953083654029320)) (node (node (lf 64324987412517) (lf 129749620686890) (lf 64324987412517) (lf 64324987412517)) (lf 1990819) (lf 3260781) (lf 7748515294555805351950))) (node (node (node (lf 110512261243017) (lf 1125982378402283542) (lf 110512261243017) (lf 110512261243017)) (lf 12819325103) (lf 9298262528114529304756) (lf 1135001675037114412)) (node (node (lf 47832446984199) (lf 1098986069003108388) (lf 47832446984199) (lf 47832446984199)) (lf 7315497035) (lf 1056893) (lf 9371756731943835041836)) (node (node (lf 1342104577746755594) (lf 1098989367538040870) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 118211594469526) (lf 3195187) (lf 9076680864566774104072)) (node (node (lf 30239992635415) (lf 108858631045170) (lf 30239992635415) (lf 30239992635415)) (lf 7047028777) (lf 3424633) (lf 81366679322644))) (node (node (node (lf 5167620107) (lf 1098960780235456534) (lf 5167620107) (lf 5167620107)) (lf 1613893) (lf 1117028513516011702) (lf 963870386754863158)) (node (node (lf 101715094462601) (lf 1098993765584617508) (lf 101715094462601) (lf 101715094462601)) (lf 5436465229) (lf 3514795) (lf 6979665953)) (node (node (lf 25841409253391) (lf 1126034055449444390) (lf 25841409253391) (lf 25841409253391)) (lf 1794251) (lf 3227973) (lf 9002677718788222386190)) (node (node (lf 3825541145) (lf 7453376426261984362564) (lf 3825541145) (lf 3825541145)) (lf 1639378441600868396) (lf 3539325) (lf 1062930883167961108))))) (node (node (node (node (node (lf 90117) (lf 882786895388819476) (lf 90117) (lf 90117)) (node (lf 16711622839) (lf 909834883848290372) (lf 16711622839) (lf 16711622839)) (lf 132507057627309) (lf 810737552788455440)) (node (node (lf 5167751197) (lf 891795196571336726) (lf 5167751197) (lf 5167751197)) (lf 1459212463857246212) (lf 113643749955258445145505848) (lf 981886984287633466)) (node (node (lf 12550660253) (lf 137447141605412) (lf 12550660253) (lf 12550660253)) (lf 7583965257) (lf 3244301) (lf 9224011622776840503304)) (node (node (lf 3288719401) (lf 6979731498) (lf 3288719401) (lf 3288719401)) (lf 16846119115) (lf 3162443) (lf 78068144439310))) (node (node (node (lf 2483200005) (lf 7453367392674450538516) (lf 2483200005) (lf 2483200005)) (node (lf 137451705696443) (lf 1062958370959196230) (lf 137451705696443) (lf 137451705696443)) (lf 1974385) (lf 837759151358033948)) (node (node (lf 927837190414786698) (lf 6979633188) (lf 927837190414786698) (lf 927837190414786698)) (lf 117661167575234) (lf 9372081034555501134042) (lf 1135024764781297750)) (node (node (lf 270353) (lf 107756703334438) (lf 270353) (lf 270353)) (lf 64327135158341) (lf 3424537) (lf 1062924286098178056)) (node (node (lf 8855234388183685070992) (lf 1098987168514752554) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6376054815) (lf 3318163) (lf 891790796242894862))) (node (node (node (lf 1122313) (lf 1107966880113295380) (lf 1122313) (lf 1122313)) (node (lf 16980091061) (lf 1126015363751673938) (lf 16980091061) (lf 16980091061)) (lf 68727329169461) (lf 810742501865848876)) (node (node (lf 10182981059645553156100) (lf 108856349179940) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1486230763086635018) (lf 16980549869) (lf 6641611587432091074604)) (node (node (lf 22542605918217) (lf 1126007667169984550) (lf 22542605918217) (lf 22542605918217)) (lf 1761367) (lf 3309863) (lf 891787497708011528)) (node (node (lf 134702859460757) (lf 1126029657402867754) (lf 134702859460757) (lf 134702859460757)) (lf 134156258156740) (lf 3408241) (lf 8707754993589701623822))) (node (node (node (lf 122891) (lf 909809593067290646) (lf 122891) (lf 122891)) (lf 1564861) (lf 8523800631) (lf 819754099167117364)) (node (node (lf 118208171548823) (lf 1098987168514752548) (lf 118208171548823) (lf 118208171548823)) (lf 15906480331) (lf 3195139) (lf 134149076582436)) (node (node (lf 59926403964965) (lf 1098993765584617510) (lf 59926403964965) (lf 59926403964965)) (lf 5973385289) (lf 3522871) (lf 9076707886164538376200)) (node (node (lf 135802102669463) (lf 1098989367538040882) (lf 135802102669463) (lf 135802102669463)) (lf 1941739) (lf 3219847) (lf 81370840072212)))) (node (node (node (node (lf 1335429) (lf 81370840121364) (lf 1335429) (lf 1335429)) (node (lf 12416524441) (lf 945863680867319876) (lf 12416524441) (lf 12416524441)) (lf 9298226494919463764140) (lf 1134996725959720976)) (node (node (lf 1171471) (lf 909809595080851478) (lf 1171471) (lf 1171471)) (lf 8412634141899923931268) (lf 136905708437688) (lf 927853684363739212)) (node (node (lf 119859250954378) (lf 1126034055449444388) (lf 119859250954378) (lf 119859250954378)) (lf 50033618231379) (lf 3293455) (lf 9224038644374604775432)) (node (node (lf 7583703081) (lf 137447141163050) (lf 7583703081) (lf 7583703081)) (lf 1794205) (lf 3293515) (lf 78068144455694))) (node (node (node (lf 13221568645) (lf 891794097059708948) (lf 13221568645) (lf 13221568645)) (node (lf 4094124061) (lf 9224434995226674561094) (lf 4094124061) (lf 4094124061)) (lf 16175177905) (lf 1080953531236483100)) (node (node (lf 3288473609) (lf 137447141064740) (lf 3288473609) (lf 3288473609)) (lf 48933166964805) (lf 9372076526007534436538) (lf 1144034163059310682)) (node (node (lf 1315079681179164676) (lf 6979731494) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 12544308436063486623764) (lf 3440925) (lf 74770146443272)) (node (node (lf 168229171806259) (lf 111057654333482) (lf 168229171806259) (lf 168229171806259)) (lf 12987084340326780502048) (lf 3473761) (lf 1062927584633110542))) (node (node (node (lf 40134926016521) (lf 82466190950422) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564735) (lf 1108015258624950376) (lf 1564735) (lf 1564735)) (lf 139104933028053) (lf 918828892922937388)) (node (node (lf 117110136348821) (lf 129749620244516) (lf 117110136348821) (lf 117110136348821)) (lf 8634004080183119200394) (lf 2089087) (lf 7600869300864496861228)) (node (node (lf 89464347826477860678582280) (lf 1062958370958917670) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 65426781003799) (lf 3162411) (lf 1125974681820938248)) (node (node (lf 134153036538004) (lf 909834881834975282) (lf 134153036538004) (lf 134153036538004)) (lf 974919) (lf 3178869) (lf 1098956382189453326))) (node (node (node (lf 5033287691) (lf 1098960780235423766) (lf 5033287691) (lf 5033287691)) (lf 1548465) (lf 140204444672243) (lf 981883685752750132)) (node (node (lf 117659959230615) (lf 111057654333476) (lf 117659959230615) (lf 117659959230615)) (lf 43435743043599) (lf 3293443) (lf 107756703236129)) (node (node (lf 12617908397) (lf 134148204068902) (lf 12617908397) (lf 12617908397)) (lf 8120901657) (lf 3408193) (lf 1098953083654569992)) (node (node (lf 135252682399894) (lf 1098993765584617522) (lf 135252682399894) (lf 135252682399894)) (lf 1925323) (lf 3342715) (lf 81366679339028)))) (node (node (node (node (lf 1089541) (lf 882786895388885012) (lf 1089541) (lf 1089541)) (node (lf 33539064487979) (lf 1107993268392362052) (lf 33539064487979) (lf 33539064487979)) (lf 17114734767) (lf 918823944382414872)) (node (node (lf 43433863536647) (lf 1107967979624923158) (lf 43433863536647) (lf 43433863536647)) (lf 47834058006599) (lf 2056315) (lf 1080976071694614604)) (node (node (lf 1286293) (lf 108856349114406) (lf 1286293) (lf 1286293)) (lf 185823505596499) (lf 3227925) (lf 9224047651573859532808)) (node (node (lf 11879702673) (lf 107759119401002) (lf 11879702673) (lf 11879702673)) (lf 2072781) (lf 3227987) (lf 909805195020779534))) (node (node (node (lf 2617319431) (lf 8707773011286746021908) (lf 2617319431) (lf 2617319431)) (node (lf 4094009373) (lf 1062960569982451786) (lf 4094009373) (lf 4094009373)) (lf 16443662547) (lf 918823944785068062)) (node (node (lf 11812348040) (lf 111055640805412) (lf 11812348040) (lf 11812348040)) (lf 57729259970569) (lf 14020102025499227619436) (lf 6641602564839673528336)) (node (node (lf 2751782919) (lf 137447141163046) (lf 2751782919) (lf 2751782919)) (lf 134704470319301) (lf 3359007) (lf 945830694041731080)) (node (node (lf 33538661834789) (lf 115455700910122) (lf 33538661834789) (lf 33538661834789)) (lf 1876131) (lf 3359079) (lf 78072305303566))) (node (node (node (lf 92919001391241) (lf 82470351699990) (lf 92919001391241) (lf 92919001391241)) (lf 8523341883) (lf 9298276040563618513108) (lf 981879287706239020)) (node (node (lf 1237015) (lf 945863679390810148) (lf 1237015) (lf 1237015)) (lf 59928820162635) (lf 17114816703) (lf 8855247897879028072492)) (node (node (lf 32438747504683) (lf 945866977925742630) (lf 32438747504683) (lf 32438747504683)) (lf 135804116164759) (lf 3326251) (lf 7453367386077380771848)) (node (node (lf 65424767508531) (lf 1098986069003108402) (lf 65424767508531) (lf 65424767508531)) (lf 7584161833) (lf 3211639) (lf 7305586274501646270484))) (node (node (node (lf 1663115) (lf 891795194289405974) (lf 1663115) (lf 1663115)) (lf 1630403) (lf 140204310421719) (lf 1144013272338382900)) (node (node (lf 84628054252200188107210772) (lf 1126010965704917028) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 13893197967) (lf 3416479) (lf 6979633185)) (node (node (lf 1433647) (lf 1108015258624950310) (lf 1433647) (lf 1433647)) (lf 1558312547588464714) (lf 3522881) (lf 666610812995141646)) (node (node (lf 3825639465) (lf 1099008059235991602) (lf 3825639465) (lf 3825639465)) (lf 68727060930605) (lf 3441021) (lf 909808493555662868)))) (node (node (node (node (lf 4630585349) (lf 81370840186900) (lf 4630585349) (lf 4630585349)) (node (lf 11585104751533025091634) (lf 9224480030123436720196) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 139654084772046) (lf 774708756574732316)) (node (node (lf 113810124972175) (lf 107756703236132) (lf 113810124972175) (lf 113810124972175)) (lf 5839052807) (lf 69827243499579) (lf 981901277938794580)) (node (node (lf 10671546511) (lf 129749620178982) (lf 10671546511) (lf 10671546511)) (lf 1089990970819895490) (lf 3211543) (lf 882780298319003656)) (node (node (lf 16174686381) (lf 1126007667169984554) (lf 16174686381) (lf 16174686381)) (lf 6376087639) (lf 3424597) (lf 1098956382188912654))) (node (node (node (lf 4764852231) (lf 8707809040083765051412) (lf 4764852231) (lf 4764852231)) (node (lf 12685107373) (lf 9224434997425697816650) (lf 12685107373) (lf 12685107373)) (lf 2007157) (lf 918826693899681832)) (node (node (lf 46732801155093) (lf 134148203560996) (lf 46732801155093) (lf 46732801155093)) (lf 13490487432) (lf 139105067245805) (lf 6641602572536254922782)) (node (node (lf 10846928735012546469894) (lf 107759119400998) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 14295802005) (lf 3260709) (lf 1107960283042988040)) (node (node (lf 64324987412501) (lf 134148204068906) (lf 64324987412501) (lf 64324987412501)) (lf 1089999767986520226) (lf 3309933) (lf 882783599270068238))) (node (node (node (lf 900803498022609028) (lf 82466190966806) (lf 900803498022609028) (lf 900803498022609028)) (lf 12819325087) (lf 2023543) (lf 1144008874291871788)) (node (node (lf 10256632915856673923078) (lf 1107993268392067108) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 5436448837) (lf 1056889) (lf 81366410862612)) (node (node (lf 1342104577880973322) (lf 1107996566926999590) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 135254360342678) (lf 3227955) (lf 9224254817156718952456)) (node (node (lf 65424633258023) (lf 1062958370958917682) (lf 65424633258023) (lf 65424633258023)) (lf 66528037642313) (lf 3449251) (lf 882786895388770324))) (node (node (node (lf 3020136465) (lf 82470351814678) (lf 3020136465) (lf 3020136465)) (lf 46734412161093) (lf 1144050111280234678) (lf 981884785264377910)) (node (node (lf 101165338640532) (lf 1126015363751493668) (lf 101165338640532) (lf 101165338640532)) (lf 5436465225) (lf 3547567) (lf 8657895466)) (node (node (lf 34637770743823) (lf 1126035154961088550) (lf 34637770743823) (lf 34637770743823)) (lf 2056411) (lf 3260741) (lf 675618011981463566)) (node (node (lf 8120639513) (lf 891820485338775620) (lf 8120639513) (lf 8120639513)) (lf 1639371844329504812) (lf 3383707) (lf 1098959680723795988))))) (node (node (node (node (node (lf 90119) (lf 891794094777778196) (lf 90119) (lf 90119)) (node (lf 12416622761) (lf 8707773037675025088580) (lf 12416622761) (lf 12416622761)) (lf 139104127590605) (lf 918823943845543952)) (node (node (lf 9887652997286160580612) (lf 8707754997987748134934) (lf 9887652997286160580612) (lf 9887652997286160580612)) (lf 117111747322053) (lf 113643749955257345633878072) (lf 918844286085726280)) (node (node (lf 14698373279) (lf 1099008059235991588) (lf 14698373279) (lf 14698373279)) (lf 5436416017) (lf 3293453) (lf 666607514057605128)) (node (node (lf 3288719377) (lf 129749620244522) (lf 3288719377) (lf 3288719377)) (lf 1794261) (lf 3195211) (lf 891790796242845710))) (node (node (node (lf 4630683653) (lf 882786897804951572) (lf 4630683653) (lf 4630683653)) (node (lf 1548349) (lf 1098987168515031110) (lf 1548349) (lf 1548349)) (lf 13577380161132188991536) (lf 918823944650850332)) (node (node (lf 927837191354310794) (lf 129749620146212) (lf 927837191354310794) (lf 927837191354310794)) (lf 117661570228418) (lf 9372081034555501134010) (lf 1080983768276009050)) (node (node (lf 29140078370853) (lf 108856349179942) (lf 29140078370853) (lf 29140078370853)) (lf 46734814781461) (lf 3490073) (lf 1107960283042971656)) (node (node (lf 32439284441139) (lf 1107994367903711274) (lf 32439284441139) (lf 32439284441139)) (lf 8523603999) (lf 3342687) (lf 909805195020812302))) (node (node (node (lf 22541129293831) (lf 1125981278891212820) (lf 22541129293831) (lf 22541129293831)) (node (lf 12684992669) (lf 9003074072938827055186) (lf 12684992669) (lf 12684992669)) (lf 1675407239156768820) (lf 878300894926897196)) (node (node (lf 117108525703317) (lf 111055640870948) (lf 117108525703317) (lf 117108525703317)) (lf 1486237360156401674) (lf 139104664527037) (lf 6862999537914772619308)) (node (node (lf 57727112241189) (lf 909835981346619430) (lf 57727112241189) (lf 57727112241189)) (lf 65426915254355) (lf 3408169) (lf 909801896485928968)) (node (node (lf 103366442524820) (lf 1108019656671526954) (lf 103366442524820) (lf 103366442524820)) (lf 974953) (lf 3457393) (lf 9224263827654508593166))) (node (node (node (lf 352267) (lf 945838390623125526) (lf 352267) (lf 352267)) (lf 1564857) (lf 69826975031351) (lf 918833290969448500)) (node (node (lf 118209782161559) (lf 1107994367903711268) (lf 118209782161559) (lf 118209782161559)) (lf 15906480325) (lf 3227907) (lf 2818883617)) (node (node (lf 7315234859) (lf 1108000964973576230) (lf 7315234859) (lf 7315234859)) (lf 8120901717) (lf 3359035) (lf 9224281838754483224584)) (node (node (lf 135802505322647) (lf 1107996566926999602) (lf 135802505322647) (lf 135802505322647)) (lf 16846266603) (lf 3244411) (lf 1062930883167944724)))) (node (node (node (node (lf 1597573) (lf 1062930883167993876) (lf 1597573) (lf 1597573)) (node (lf 16711622825) (lf 8707809066472044118084) (lf 16711622825) (lf 16711622825)) (lf 17114734827) (lf 734172511369134104)) (node (node (lf 25839664226311) (lf 945838392099880982) (lf 25839664226311) (lf 25839664226311)) (lf 8412670170696942895236) (lf 136905708437688) (lf 954875282128011340)) (node (node (lf 119859250970762) (lf 1126035154961088548) (lf 119859250970762) (lf 119859250970762)) (lf 1522266157846528083) (lf 3457297) (lf 675614713312362504)) (node (node (lf 7583703057) (lf 891820483057057834) (lf 7583703057) (lf 7583703057)) (lf 1745101) (lf 3342667) (lf 78068681326606))) (node (node (node (lf 13221666949) (lf 8707754996888236507156) (lf 13221666949) (lf 13221666949)) (node (lf 8389107771) (lf 9224471024023693590598) (lf 8389107771) (lf 8389107771)) (lf 16175169712) (lf 1116982328255512604)) (node (node (lf 82209907429036952849072136) (lf 3355787300) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 57729259987013) (lf 2072701) (lf 1135039058432458864)) (node (node (lf 1315079681447600132) (lf 129749620244518) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 14295916741) (lf 3473693) (lf 882780298319020040)) (node (node (lf 1482805) (lf 1062960569982205994) (lf 1482805) (lf 1482805)) (lf 1925349) (lf 3490145) (lf 1107963581577904142))) (node (node (node (lf 79791760605864921497911300) (lf 891795194289356822) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228341815) (lf 1108019656671527016) (lf 4228341815) (lf 4228341815)) (lf 139104933028021) (lf 927836092177694764)) (node (node (lf 810733705035423876) (lf 134148203626532) (lf 810733705035423876) (lf 810733705035423876)) (lf 8634058123378647646346) (lf 14093889002893577273406) (lf 7822230229749414133804)) (node (node (lf 12349472937) (lf 1098987168514752550) (lf 12349472937) (lf 12349472937)) (lf 103367511432038939215052822) (lf 3244331) (lf 891787497708077064)) (node (node (lf 1499191) (lf 945863679390810162) (lf 1499191) (lf 1499191)) (lf 974887) (lf 3277173) (lf 1107963581578412046))) (node (node (node (lf 5033517067) (lf 1107967979624382486) (lf 5033517067) (lf 5033517067)) (lf 1515697) (lf 140204444672215) (lf 1080962877555081268)) (node (node (lf 117659959279767) (lf 1062960569982205988) (lf 117659959279767) (lf 117659959279767)) (lf 12322848423588720623630) (lf 3318163) (lf 108856349081633)) (node (node (lf 129754989985965) (lf 135247849914406) (lf 129754989985965) (lf 129754989985965)) (lf 1794139) (lf 3440961) (lf 1107960283043528712)) (node (node (lf 1515577) (lf 129749620686898) (lf 1515577) (lf 1515577)) (lf 16846250187) (lf 3375485) (lf 81367216209940)))) (node (node (node (node (lf 73733) (lf 891794094777843732) (lf 73733) (lf 73733)) (node (lf 34638576115755) (lf 1126007667170279492) (lf 34638576115755) (lf 34638576115755)) (lf 17114685647) (lf 954852741401444376)) (node (node (lf 81605370723237347941498886) (lf 1125982378402840598) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 43435608825863) (lf 69827377979483) (lf 1117004868713644108)) (node (node (lf 12684861589) (lf 111055640805414) (lf 12684861589) (lf 12684861589)) (lf 120410953392339) (lf 3277077) (lf 74769341120520)) (node (node (lf 16174686383) (lf 1062957271447273514) (lf 16174686383) (lf 16174686383)) (lf 1679517) (lf 3277139) (lf 945833992576614414))) (node (node (node (lf 4764803079) (lf 9002920916466635718676) (lf 4764803079) (lf 4764803079)) (node (lf 8389107757) (lf 1098989367538286666) (lf 8389107757) (lf 8389107757)) (lf 16846348531) (lf 1134996726899245086)) (node (node (lf 1220629) (lf 115454224187428) (lf 1220629) (lf 1220629)) (lf 99135754527527676485861384) (lf 14020102025499227619388) (lf 6641602569237720039448)) (node (node (lf 3691372583) (lf 891820483057057830) (lf 3691372583) (lf 3691372583)) (lf 117112149942421) (lf 3522847) (lf 74773770321928)) (node (node (lf 33538661834773) (lf 1062964968028782634) (lf 33538661834773) (lf 33538661834773)) (lf 1990891) (lf 3178861) (lf 1098956382189010958))) (node (node (node (lf 110511187435657) (lf 1062931982679572502) (lf 110511187435657) (lf 110511187435657)) (lf 4228309039) (lf 9298276040563618513076) (lf 1080958479508570156)) (node (node (lf 47830836387863) (lf 107759119400996) (lf 47830836387863) (lf 47830836387863)) (lf 59928551710789) (lf 140204511772862) (lf 9150395803058917769260)) (node (node (lf 10994520702001000833034) (lf 111057654333478) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 135804116066455) (lf 3359023) (lf 7748515291257270468616)) (node (node (lf 34638307680295) (lf 1107993268392067122) (lf 34638307680295) (lf 34638307680295)) (lf 8121032777) (lf 3252619) (lf 675621314945531924))) (node (node (node (lf 5167521803) (lf 82470351749142) (lf 5167521803) (lf 5167521803)) (lf 1663171) (lf 1144050661371822294) (lf 918834390481076278)) (node (node (lf 84628054252200188107194376) (lf 115455700910116) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 13893165199) (lf 3449251) (lf 8657895462)) (node (node (lf 26941189349391) (lf 1126029657402867750) (lf 26941189349391) (lf 26941189349391)) (lf 16846119123) (lf 3547567) (lf 666610813532012558)) (node (node (lf 3825639449) (lf 1126029657402867762) (lf 3825639449) (lf 3825639449)) (lf 62129722466349) (lf 3473789) (lf 945837291111497748)))) (node (node (node (node (lf 172037) (lf 1062930883168059412) (lf 172037) (lf 172037)) (node (lf 11585104751533025091626) (lf 909835983359918150) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 139654084772014) (lf 783715955829489692)) (node (node (lf 113811198713999) (lf 108856349081636) (lf 113811198713999) (lf 113811198713999)) (lf 118211393167559) (lf 1702428837122097210) (lf 1080980469741125716)) (node (node (lf 270367) (lf 134148203560998) (lf 270367) (lf 270367)) (lf 1089990970954113218) (lf 3277079) (lf 909801896485879816)) (node (node (lf 11879653521) (lf 909835981346619434) (lf 11879653521) (lf 11879653521)) (lf 6376087631) (lf 3539285) (lf 1107963581577871374))) (node (node (node (lf 2617434119) (lf 9002956945263654748180) (lf 2617434119) (lf 2617434119)) (node (lf 16980091067) (lf 1062964968028962898) (lf 16980091067) (lf 16980091067)) (lf 68727597867093) (lf 954855490918711336)) (node (node (lf 29139004465157) (lf 135247849406500) (lf 29139004465157) (lf 29139004465157)) (lf 1663051) (lf 16980599029) (lf 6641602578033813061672)) (node (node (lf 1384489) (lf 1062957271447273510) (lf 1384489) (lf 1384489)) (lf 16443416725) (lf 3309861) (lf 1125974681820905480)) (node (node (lf 64325255864357) (lf 135247849914410) (lf 64325255864357) (lf 64325255864357)) (lf 16443613413) (lf 3342701) (lf 8707745986390446866446))) (node (node (node (lf 900812294115631236) (lf 82466727837718) (lf 900812294115631236) (lf 900812294115631236)) (lf 17114325179) (lf 8121147447) (lf 810743601377476654)) (node (node (lf 10256777044238889312262) (lf 909835981346619428) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 7315497029) (lf 1056881) (lf 2550431777)) (node (node (lf 1417261) (lf 1126010965704917030) (lf 1417261) (lf 1417261)) (lf 5973401685) (lf 3277107) (lf 891787499989942280)) (node (node (lf 65424633258007) (lf 1098987168514752562) (lf 65424633258007) (lf 65424633258007)) (lf 66528037642281) (lf 3506553) (lf 891794094777729044))) (node (node (node (lf 5167620113) (lf 7305793441184017317910) (lf 5167620113) (lf 5167620113)) (lf 1459212463857270853) (lf 2039929) (lf 1116992774085738550)) (node (node (lf 101165338640520) (lf 129749620686884) (lf 101165338640520) (lf 101165338640520)) (lf 7583965263) (lf 3211529) (lf 5534662808028219293704)) (node (node (lf 11142112670088899641358) (lf 108856349179946) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 138003407855819) (lf 3293509) (lf 7305586271203111387150)) (node (node (lf 12416639157) (lf 8707755023276515573828) (lf 12416639157) (lf 12416639157)) (lf 1639378441399271468) (lf 3506559) (lf 1107966880112754708))))) (node (node (node (node (node (lf 141837671120900) (lf 909808493555695636) (lf 141837671120900) (lf 141837671120900)) (node (lf 12416622745) (lf 9002920942854914785348) (lf 12416622745) (lf 12416622745)) (lf 9298240007368016167116) (lf 954852740864573456)) (node (node (lf 9887797121270329458692) (lf 9076689879462610255894) (lf 9887797121270329458692) (lf 9887797121270329458692)) (lf 8412670172896167502018) (lf 136905775554745) (lf 918844288233209928)) (node (node (lf 102265185861770) (lf 1126029657402867748) (lf 102265185861770) (lf 102265185861770)) (lf 7583965201) (lf 3326221) (lf 666607514191822856)) (node (node (lf 7583703087) (lf 134148203626538) (lf 7583703087) (lf 7583703087)) (lf 1794253) (lf 3244363) (lf 78072305188878))) (node (node (node (lf 4630814725) (lf 8707745989688981749780) (lf 4630814725) (lf 4630814725)) (node (lf 4094124085) (lf 1107994367903989830) (lf 4094124085) (lf 4094124085)) (lf 13577380161132188794928) (lf 954852741669879836)) (node (node (lf 1187857) (lf 134148203528228) (lf 1187857) (lf 1187857)) (lf 1646665) (lf 9372081034554964132026) (lf 1117012565295038554)) (node (node (lf 1315079681447624741) (lf 111055640870950) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 64327135158293) (lf 3375389) (lf 1125974681820889096)) (node (node (lf 168228903354419) (lf 1126008766681628714) (lf 168228903354419) (lf 168228903354419)) (lf 105785658223678075989245982) (lf 3408225) (lf 945833992576647182))) (node (node (node (lf 40133315338247) (lf 9003074038853966594068) (lf 40133315338247) (lf 40133315338247)) (node (lf 16980091053) (lf 9076861049233799479378) (lf 16980091053) (lf 16980091053)) (lf 1675405039931916340) (lf 837764099630121004)) (node (node (lf 117110136316053) (lf 115454224252964) (lf 117110136316053) (lf 117110136316053)) (lf 1486237360290619402) (lf 16980549821) (lf 7379508371979579588652)) (node (node (lf 57727112241161) (lf 945864778902454310) (lf 57727112241161) (lf 57727112241161)) (lf 65427317907539) (lf 3424553) (lf 945830694041763848)) (node (node (lf 134153036562613) (lf 1126034055449444394) (lf 134153036562613) (lf 134153036562613)) (lf 860231) (lf 3482023) (lf 909805197034340366))) (node (node (node (lf 614411) (lf 82470351716374) (lf 614411) (lf 614411)) (lf 1564849) (lf 7986667575) (lf 954862087988478004)) (node (node (lf 100066162573463) (lf 1126008766681628708) (lf 100066162573463) (lf 100066162573463)) (lf 129756131049668) (lf 3252619) (lf 3355754529)) (node (node (lf 3288703013) (lf 1126015363751493670) (lf 3288703013) (lf 3288703013)) (lf 5973385241) (lf 3350935) (lf 945830695518486536)) (node (node (lf 135252682408119) (lf 1126010965704917042) (lf 135252682408119) (lf 135252682408119)) (lf 15906726091) (lf 3277179) (lf 1098959680723779604)))) (node (node (node (node (lf 1335435) (lf 1098959680723828756) (lf 1335435) (lf 1335435)) (node (lf 16711622809) (lf 1062957271447568452) (lf 16711622809) (lf 16711622809)) (lf 16175161551) (lf 774708756306296856)) (node (node (lf 25840603766799) (lf 1062931982680129558) (lf 25840603766799) (lf 25840603766799)) (lf 8412670172895966150788) (lf 16712122552) (lf 963882481382768716)) (node (node (lf 1286173) (lf 3355787302) (lf 1286173) (lf 1286173)) (lf 185823237144659) (lf 3490065) (lf 675614713446580232)) (node (node (lf 11879702701) (lf 909834881834975274) (lf 11879702701) (lf 11879702701)) (lf 2072789) (lf 3539279) (lf 882783596853903374))) (node (node (node (lf 1006706695) (lf 9002902902068126203924) (lf 1006706695) (lf 1006706695)) (node (lf 4094074925) (lf 945866979402203210) (lf 4094074925) (lf 4094074925)) (lf 16577896691) (lf 1134996726765027356)) (node (node (lf 9731948680) (lf 107756703268900) (lf 9731948680) (lf 9731948680)) (lf 40136939708425) (lf 68727732084845) (lf 1135043456478969976)) (node (node (lf 3154452519) (lf 134148203626534) (lf 3154452519) (lf 3154452519)) (lf 16443416787) (lf 3490077) (lf 891787497707978760)) (node (node (lf 31339638579237) (lf 1098989367538040874) (lf 31339638579237) (lf 31339638579237)) (lf 1990885) (lf 3514795) (lf 1125977980355821582))) (node (node (node (lf 84122371432581) (lf 909809593067274262) (lf 84122371432581) (lf 84122371432581)) (node (lf 4228341807) (lf 1126035154961088616) (lf 4228341807) (lf 4228341807)) (lf 136905641074869) (lf 954857689941966892)) (node (node (lf 954848893111279748) (lf 891820483057057828) (lf 954848893111279748) (lf 954848893111279748)) (lf 8634058124478159274122) (lf 17114816759) (lf 7896017206044386557996)) (node (node (lf 11812544648) (lf 1107994367903711270) (lf 11812544648) (lf 11812544648)) (lf 135804116164807) (lf 3260715) (lf 74773770420232)) (node (node (lf 31339772796967) (lf 107759119401010) (lf 31339772796967) (lf 31339772796967)) (lf 581671) (lf 3309941) (lf 1125977980356329486))) (node (node (node (lf 1171595) (lf 1125982378402299926) (lf 1171595) (lf 1171595)) (lf 104466222612656) (lf 140204444672183) (lf 1116991674574110772)) (node (node (lf 1253401) (lf 1098989367538040868) (lf 1253401) (lf 1253401)) (lf 13893198023) (lf 3326211) (lf 108860308766758)) (node (node (lf 15839133869) (lf 137447141605414) (lf 15839133869) (lf 15839133869)) (lf 52232909905995) (lf 3473729) (lf 1125974681821446152)) (node (node (lf 3825655861) (lf 134148204068914) (lf 3825655861) (lf 3825655861)) (lf 1941613) (lf 3391869) (lf 882786895388786708)))) (node (node (node (node (lf 1409359877) (lf 909808493555761172) (lf 1409359877) (lf 1409359877)) (node (lf 67624193450035) (lf 9003074065242245660740) (lf 67624193450035) (lf 67624193450035)) (lf 15772278959) (lf 1134996726496591896)) (node (node (lf 81605370723245044522893318) (lf 2818883620) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 5839069255) (lf 69827377979451) (lf 1135019267223158860)) (node (node (lf 1302559) (lf 115454224187430) (lf 1302559) (lf 1302559)) (lf 981902380739748034) (lf 3293461) (lf 74769609555976)) (node (node (lf 11879686313) (lf 1098986069003108394) (lf 11879686313) (lf 11879686313)) (lf 2072733) (lf 3293523) (lf 78072305205262))) (node (node (node (lf 1543626759) (lf 9076707892761608142868) (lf 1543626759) (lf 1543626759)) (node (lf 8389107741) (lf 1107996566927245386) (lf 8389107741) (lf 8389107741)) (lf 16577880275) (lf 774711505823563816)) (node (node (lf 29139004497941) (lf 6979665956) (lf 29139004497941) (lf 29139004497941)) (lf 110514274869385) (lf 14020102025499227553852) (lf 7822194189957278826520)) (node (node (lf 3154436103) (lf 909834881834975270) (lf 3154436103) (lf 3154436103)) (lf 134704470319253) (lf 3178789) (lf 1062924286098194440)) (node (node (lf 29140480991253) (lf 1098993765584617514) (lf 29140480991253) (lf 29140480991253)) (lf 1925283) (lf 3244397) (lf 7305793436785970806798))) (node (node (node (lf 110512261177481) (lf 1098960780235407382) (lf 110512261177481) (lf 110512261177481)) (lf 8523341855) (lf 9150688575524852891828) (lf 1116987276527599660)) (node (node (lf 30238247673863) (lf 1062957271447273508) (lf 30238247673863) (lf 30238247673863)) (lf 5167996997) (lf 1056895) (lf 9297969755648862617644)) (node (node (lf 1342097980676988938) (lf 1062960569982205990) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 135254360342726) (lf 3162419) (lf 882780300735184904)) (node (node (lf 65425170161715) (lf 1126007667169984562) (lf 65425170161715) (lf 65425170161715)) (lf 8121032745) (lf 3408249) (lf 81366410887188))) (node (node (node (lf 3020136459) (lf 1062931982679621654) (lf 3020136459) (lf 3020136459)) (lf 1728707) (lf 1144050661371822262) (lf 954863187500105782)) (node (node (lf 84122774184073) (lf 1062964968028782628) (lf 84122774184073) (lf 84122774184073)) (lf 113813011087502) (lf 3482023) (lf 134148203528225)) (node (node (lf 34637770743847) (lf 1108019656671526950) (lf 34637770743847) (lf 34637770743847)) (lf 1794259) (lf 3178821) (lf 7305577264003856629774)) (node (node (lf 8120639541) (lf 1126034055449444402) (lf 8120639541) (lf 8120639541)) (lf 68726792233005) (lf 3506557) (lf 81370840088596)))) (node (node (node (node (lf 303109) (lf 1098959680723894292) (lf 303109) (lf 303109)) (node (lf 16845873339) (lf 9224281872839343685702) (lf 16845873339) (lf 16845873339)) (lf 131957100495022) (lf 810737553593761820)) (node (node (lf 783713206245908618) (lf 111055640772644) (lf 783713206245908618) (lf 783713206245908618)) (lf 963883583378350274) (lf 1702429936633724986) (lf 1117009266760155220)) (node (node (lf 270365) (lf 135247849406502) (lf 270365) (lf 270365)) (lf 1744981) (lf 3326231) (lf 945830694041714696)) (node (node (lf 16174686377) (lf 108858631045162) (lf 16174686377) (lf 16174686377)) (lf 8523604059) (lf 3359063) (lf 1125977980355788814))) (node (node (node (lf 4764917767) (lf 1062930883168501780) (lf 4764917767) (lf 4764917767)) (node (lf 12685058221) (lf 1098993765584797778) (lf 12685058221) (lf 12685058221)) (lf 68727597867061) (lf 1134999476013858856)) (node (node (lf 46732801187861) (lf 137447141097508) (lf 46732801187861) (lf 46732801187861)) (lf 50033081294923) (lf 16980599021) (lf 7527046293573482151976)) (node (node (lf 26940786663461) (lf 1098986069003108390) (lf 26940786663461) (lf 26940786663461)) (lf 134704470204565) (lf 3326245) (lf 74770146476040)) (node (node (lf 64325524299813) (lf 137447141605418) (lf 64325524299813) (lf 64325524299813)) (lf 15906676933) (lf 3285391) (lf 7748524301755060109326))) (node (node (node (lf 900812294652502148) (lf 882787994900414486) (lf 900812294652502148) (lf 900812294652502148)) (lf 12819292335) (lf 66528440148023) (lf 918829992434565166)) (node (node (lf 10256777044239291965446) (lf 108858631045156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 13758980293) (lf 3162371) (lf 8657354788)) (node (node (lf 3288703019) (lf 115455700910118) (lf 3288703019) (lf 3288703019)) (lf 5973401673) (lf 3309875) (lf 9224263824355973709832)) (node (node (lf 65425170161703) (lf 111057654333490) (lf 65425170161703) (lf 65425170161703)) (lf 62129453998121) (lf 3539321) (lf 909808493555646484))) (node (node (node (lf 3020136453) (lf 882787997316579350) (lf 3020136453) (lf 3020136453)) (lf 1459208065542299652) (lf 66528440393833) (lf 1135007172595253302)) (node (node (lf 101165338624136) (lf 134148204068900) (lf 101165338624136) (lf 101165338624136)) (lf 5436448841) (lf 3326217) (lf 639585916427550728)) (node (node (lf 1450033) (lf 111055640870954) (lf 1450033) (lf 1450033)) (lf 14698569931) (lf 3342661) (lf 675618016410648590)) (node (node (lf 12416639145) (lf 9224263857341322543172) (lf 12416639145) (lf 12416639145)) (lf 139104396091621) (lf 734172510832263184) (lf 1125981278890672148))))))
set_option maxRecDepth 524288 in
private def p21227 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15aa242c4db0909120e26d8482899b135c266448189b61202212c4dd084903d609080f4896b136425a44b989b212e2259c4d9096512de26c84b6884f137421345318aea14c22a3c5af0b010f7e2b383de8a3f159c2b045198ace147a28bc5670a31141e2b3850689ff159c27f45158b46145a282c5a30a09140e2ed859a89fb17c42d043d18bf60f42277c5bf0b9913ae2df851489cb17542db44e38baa140a26fc5e309f9129e2f085ca87a316cc1e843ab8b620eaa234c5ab0755107e2d483aa87f3169c1d543a78b4a0e9a130c57104c1001e26f800687bf13bc003411d89c6001a08cc11d023102b609180ac875308c4570434784e22b62145c27105150b2e13a82ca851309c4144428f84e20a3a18cc27706310c5e13b8316868b13741ef428784e20a1a151c27305450a8613982a0863709dc18d431d84ee0c72164c27505910b3e13a82ce859b09d4166421382960fe413041d383a607740eb817307960f144a4886704262a943cb42138dea1bcc0b1806d02ea0d141d485a30a7a15440ac8213034a09841a383f98ada176c2a343a989d616121a3c12d024e00640a5434582c6161c2c585d50b46139429c85510ae6056410981a504c2049c2b78549029508560b983cb078a25241f48345042a1e5c03782f50146107c169c1a108590856139834706de0db4036816315de0854109821107d21bd4379817302ea129c234830f0b2a165c2df85a30b72157c16981a7075206bc0dc8a9912d60fe421886da88d309cc37a86f302e6161427184ef09d6178c2b385a30ba616f423482d28b0b09cc2b9873505b20b0c17480930542001c15b8027127515ce00c802f000d0b4e2af85bb034e06bc0dc81b705a60fec56882c2894f0fa42c285870b161bac2f185d50b46174c2c985bb061e11a62538365099611a21a3c3130b2a165c2df85a30b12157c53581a705a20b540dc81b7127625ac57587f6868b01b40b18aef042a0fa413986f50de60d0c1a38345054a0ba417a879702ea15cc1b68aec95df06ac2ae815895db0ba40b1806d0422084c37586f785b20b0a375c6f50b0e162c2ea85a30ab616ec0d381af037206dc4b582d308620ff436dc4ad095115ce16385870b1617542d1855b0b76069c0d981af037206dc13085730aea17e416984b507f9108e21182e9083d0b4e16882d305aa1b6c2ecc261075617642b946db8dd61bdc36d8aeb87820cfc56c45698ad20982574c2610aea15ca553c1ab02b61576553855c95cf046c0504ae585ea0a92253c3e9094e12b41fc842308392b1608d8ac4954b0bd4052c06f01492a562e085558bf6155215cc02b057113a627480068a17168c28545e78b7e179a536c49f152a0c4a076c11b01d9029608d80a48a1301b45524097812e001c536850883f3047c05c81f901e910a626e842895c7061c213456b846e12da072c0e503df080407d418187c61082088c23109b206041fb81ef0ad62b82079c11f0456044206ac36101aa03ca570c4d9088612e240ac1b903822052286c1fb06d60eac28680f295bf00b400845c58b8a0a02287c5c90b5e143a27cc23709f12b762fb852f8b5e14ba566c42f0775294e15b805e8ad717bc2b545df87820eea29ac2730866294a27dc4fb0a6913ce08f84f28bbb08dc25a8acd0901171e08f81108ac707dc08f836b016e03ca2a4c5c70a91148e2ed852283c3177c0f084fb0ac514962ee85af0a492b6e03880108a1b148c2ed85a889ef13dc28644f9897217dc27c852f022114ce2fd853295b300b41474a79861e29e40d34ad78052004253dc37114f52b561418ad3959204aa568c2fd15312b3e13f85c5959204a2294c4f70b89148600d827e89e703d429084f30a520442566c5d70bdf17c42f74acb804e0a0c2bf853f02592b2629e857d8b4615f2563c06b058529ee10c8a7a958b01bc0864ac386262b0600385950b7e13a255fc11b02112af61a882a4957701bc0084a578382295a55cc371062109561ec828083df09540f78260956f098424184f50ad92ad61388385070e0a3a559c43515392ac62b58260851b09c41464aaf843206aa2ecc4fb0b6113d627a85d88b5b13e42d683aa8a37178c28d4aad87ca102a555c43507752aa61398010954f16fc2a74aa585862996532815895470efc1dd4aa186220b1454fca870b2515962fd8564953b0fa41dd4a9b899e11ea14fc273053d106e26783e908352a6626e842904c217142e3856e952f136426e83f889c313842c14a958b2617962ea85e48b3f17ec2cf42a584e60a92549c31109db165c22484ed0b9d16d62f085b489c313842da83fc8a3b16fc28e4a9194de0b1a547c4e5000d2a3603682c714ca056a2a9c06902f2056a278c4f10aa52a2e2a88a89800e13b42754a878baa161a2bbc5770bc2155a2a6c0270259139e2a6812909ce14e229fc4f10a7d2a1629b854a9507297c2c84a59800e296409645118bc21442540c1a914f20c4253fc5a30b2d29f62df859494f70c4c0d58a798b2e168c2af4a778aae14de2f0853694eb06e40d445018bc21402539c5bf0ab929c61628a6f800e161c536c5d509c929ae03682c494d3009c0944a6794c209fa532c55114c7168c2c54a618b06297e2f0857694bb04ac52dc00714b314dc2f084de94af008c0964a558baa1532529c351063915062f1854087bf0c0c0c583df0851) (ReplayFast.packedGroup 6 0x2b3a2c0c0030b0206a25ddc1b703510e961d2825702312ee611b84b4976f093c130417180de046c562838b020d05be0b7826b02e12bae16b8aea976b06341838428976707ec2404bb1807200bc3974baf861e2a0e5418280975b01c417882ca95570fb45554bab87d60bcc165434986920c3a04ec193013a02c25d4c2ad04fd2e9e1918b96832b10840ca842c974b0b5c13f4ba3856609fa5d0c0a9009913fe27f857e973f0dc45cec2c7153f2a7c1894b9b8af22a1c56340a785d2029c0514b97972e0a0a5ccc06907bd2e5e541831088eb133c23a4b9586fa0b322e2c0270b892e4e101849088e311c458a4b9186a610dc18c4b8f841a12425c6c0e101f52e2e1aa82a48b4f059459585a716912e261c3838d06352e1e19881cb81a2033c10380fc8393072c13481c8970b29fc2e74b838b520c42569c02715a60a025c0c16516912dfe1c0810896fb043c28880c296cf0b1c1748b6705492dee2f28a5502b20fdc24e4b7983b2069a573c06f15cd2dde1a8831c96c7008c5b14b75804e09fa5b9c2a705012dc653981a696df01b4532ca6514d52db629b812c812b01a404a4b6b89ca0fea285c50b0a792da6039837f05992d9e1a1831296cb009c1414a8d84222a325b1c1c102552d8652f854a959f009c5674b5f95060c3a56cc06d15b12d760138a6696b70ef41dd4ad995b20b0a530c27f14c22d2a5acc3e307752d5e52f828096ab2a2c0ad4b53804e2b52186c32306192d4602880b2969f14a42964b4d86e20c4a5a5c06d058516fe03185be8b17018c2c54b1984f2009c58c459782c2165a5a4c06502ad2d1e032821915dd2d1600480b1015e067402f405980b2082c07f4b43832602ca283c0890a0e1632558c5ef15612c4e16a8283058a0c7c5894b419516056259fc037163d2cf61a88b0187022c0259dc27715752ce6037810a966f00bc58f4b35886211442544b3383b6069a598c3230ff52bfe191827d84fa15e454382c305d22bfc15240df822e037a290c2b30a412cbe54382c4961b0f345864b2d821e022213ec27d054e0a8c57fc34315fd2cae0b2808696530c3c593c2a706860a8a56ccad90b192c9600d871496470a0c18f831a96430b541414b1f951e2bf454385a08aef15dc0d44b1d83562c6e53984e896332c6400d80170fb52c6638d80250e092c5e52d8128962b080c2464b1386da0c6a588c38108720c6a582c1dd03552b861ad82a294a714e4378ca5502b115760ac855d03511bb615b82a28bc710e400581eb851e0e1c18d41e983d609940f445d986da0b445354127879a049c2b6442386da0c6c18f82b18bf60a0a0e9c3310635049e093806d02c62c1416a802707960f341e285e30dde1bb41f4842314a614e42bc812d02520a0c1b182b10aa2152c53185b505860b141fd82fb073a074c1a242b186c607cc16a816300da05640ab8227049e2b840c1858304260b0c16282b1073a17622f1c06d004e0b5458786f10872058c036802705aa0fa452982a705420ba416185830b6a0dd42f146f182c601b40ab8159004e0b5437883e915c2294c2c185a0961f15442be8a6304fe16862d082c2961b0f2c1e289489617008c3f74b05960a2c1c1e68b09878a24ea583c43906ea0cb418d4b05824e0f341e2895e96070ccc18c4b0188720c7257fc30f0b2616445438a5f0586168413e4afd8bf609fa57dc031002e13a257cc2c7153e0c4257bc3e90ae52bd6193830e95e729cc0d44af1953e0b1a576cac1061d2bae13f808715c7141c2bf4ae1849e009c29b8a5f0b6a04b4094827f07f6089c0f9818306062a6256cc4f102ad2b4601582b7051916ce0a185b2952b2a540be4aa5803216aa529c2d514a52a5e07b802900bd294e13f84230af11bae53082c28db7009c00c872c8bfb06e40d345fb94be001a093c3ef079a049a2f8c163025915c60bc8156899b15c426645e382b20ff410886da8bc311fc22345df81e2005c01880dd0a3a13a22eec02f1511176e544855f034d175610f85d48baf06ec0d345d5844209ba2e9c5d70b9b17bc25a45cb894e155a290c2d50a4116fe05480868b73058c2dbc1490b67006409445b1858e0d0c17482a48b5f0a842c982e9150e0b1a2d5c031151116a653f853c8b4f14142a845a585ea0a82211c06d14aa2a1c272815705860fec0b984228b470c9c0dd8a788b430a9c17482a08b37055c2a585978a6e15d22cac431097a12a22c5c02f0152005454784e3010d161e0dc8585834e160653b812c8aeb007c094457384e210c42ef45718b5a17f22b7c16505b20ff2093c1270adb0f144514509861e11a6541828286df110c0d4432188420db417482c6824f049c1e2892a85fb007c0964127824e08561e2896883a714a4234412780da124c0b1821503ba074c0ab85510a9629fc29b85b5152e0f2c23383c5061e0c4c4a486f310ce0c7c1b78127035a06940dc81b7036625ac3fb84310ada14241fe83fb095a12d417e84590bee0f042d683211275049e093812d027a009c011801912761fdc39a80f70ac1074e0e9821582c601b4249821515de055c10885510a96153c53185b514e6069c1e281b9036e25ac3fb83e9086215b416283fd06da1b6a2b6c2d105aa24ec2b5c33f07820d1a286c4d90bb913e6090850c86cf047c27c41f986ce07e22b3c4dd15c515860158a5281ab048406a454989b2)) (q (ReplayFast.packedGroup 6 0x2f52643c323190d33f616b827c95870dc42d8c3df158616342d84cfb85ae05845b74b2986462ca258ec06d04322c7267cc2d1095a102a163c06d058d33de1e4888c951700e410c806915152d5e1538b5699d30c946748af986e20ba457c4cf590b6077448f4b7196e231121d0c069074133ce0178b9899e311ec20a82a499df33043fb4ced80da01ac3c5495d87d22572675c8a9085e229a674c025064a2f52649c0211925339e1e489aa93cb0f344f24ce5867a1162520c3cd1481338e0358b1e99c311642298209091d2fce1f58bf299bf12b40d6845899bb0e0c2554cdb878a221a66cc1bb11c517862ab84a70bc1335e192827c99ab0d5457243a180720e82669c3af06aa11e2545ca8b0aa533460128325190d333e0ec85da999b0f244754ccb879226ca664c3c91035331e0ec8b1c998b0f244644cc3879223d265cc01b197133061e287fc997f25ac1e28976997b24ac65dc3c5126132e6159803115f932de1e48a2e996b058c0ab4cb3869e2b92658c3c9133d32be1948808995b26e41de89ba99571e641de879a8f931f241de87ca8dd71bac5ba4ca985aa16822cec5310b39329e51183bd144932961e48a2099470bd43c54ca18792237a600c0030afa29fc6008282965f2cbc14140d78182035c0d3454995ba152264fc383059932761d783ad099e12fc2514c8d864a323264dc959077a255a12ac255000d32661e48982992f0f244ec4c958792277a1d0ca890741324e16e80630561324601e82b0991f2dac1414c8985aa322258bc03d162d323617a8bd499170d0c5724c8980da09f259fc06b167d2fbe5f78282990f16642bf8b289907320c46f4c8596ca2fbe5f7831099070f2444e4c81806e2e625f8c1690b152eb65d682f117e131fe193831098fb009419482b0962f051458b4c7b878e219a63cc3c712d130fe49e83bd127d292661f83c1077e292263bc8fd077a23fa51fc969077a25aa281c503065528f651e83bd147d20fe41f83bd108131d651983bd146931ce1e3895498e3141429e4c6f80ce0ac214dc323053531b60b2815887c30ca41f04ae395c60222635c9ed077a27ba634c01f00ca058452c4c678306084a632c01f003a1f6a4f9c1c113e5318e0b08a5698230c9414d83df18210a6e14d8299175d318601088ae98bf06740584c53864a314a62ec3250646211a62dc03b0561316603183de94ef29dc0d44c578ff20ef43fd4349864e0d225d4c2dd1751203e0dc81b7101d31560b4891a986706e46194c538646203a628c0631511313e414802311b131361e783c712d5312e01380250fad312601380250fcd311e1c182ce988b008c0db812a8b7300642dc4c43836e20321d0c551074131060dd8a80987f28441de8a0e987b0f3c1e3893a9877008c0db8bfa8be3008c0db85f098730f1c4954c3786460ac25afcb5f16c930d607780c0959f0acc0a48ace986714f40964ad5804e0c940db8ad4986306ec0604c2f8a3e17aa522c329148930b61e78be1878e228a02ecbe100b92dae5b585788b7300c420dca5b0b7106561d684cf032a106a597cb2f0af130ae29e85a18afa298c2d08b74985304b429e8c278afa29fc594cb29050130261e68c08984b0d441514c2387c21642610c4110541307e159814915a50f8601383e0983b081c0674bf5825a0ff4272853888ef0ebc23b4beb97ea2fac3c84c1b963606a23dac2af15f91de626784a28eeb1dd43bc81b70f69306614c8a88982f04ac5b8cb710a751dd60dc81c10ee90f8629b8a5f094e04ac14083e1088d172e2e5844888ef133c23b4c15842229d212ac0270a6e297c12a8b6298270f1c3e54c11804a303e2cc857f061e0a5c1404c0d870a0e341664c0b98160f341e2879698171e74604c3c90f992e565e18b94980f1e4c3e3c3c90f8d301629b855714e9300e3c083c90f0d3006160831097ff04c40d34b7983722de25fec3c90f652fee10c858182c62a142c04bf98686073423e847897ef073454d4bf5879e2baa5c2cb85088d2fbe1b68bee97e70bbc1658bf1870e0b3a5f7c2d105992fb61e78beb87921f025f4caeb0f212b06560831095d70f1c3cb41fb824207ea2d3c06715d50d7e03285a685f70bec1af4b2b80ca2caa27cc4db09f115c600f85708b7f00542df45e38766178a1b3c4d906cd2f461f38bd082a30f04016833f0519053e0a8826d029d2ec601d8bb097cf0dac5d94b8d84022e325cac3ed17292a6e21a8a9a88eb10d423a4be5841e12425f1c01b05660a025f0c20b01f510a60c3842897bf09b413581c497bb0d541514bdb80420ac2213c529084d2f661f18b5a89db06e4276830e8957133c2554a8385e62a0a55bca8b16912a7e54f82c483f707ec1b58ab6969f2d3c2e345d3816a171a242c5d309092f5e1c3859497ab0a8415282a706862eba5e9cbd30fce0c9446c4bd386460c9c3ed457182c204a21d0c0690ae1048e0ec80da810b047c091806501090d7e1af83a107552f4617082cc8b03058c2c08158979f0564542ca8502592f3611f81c496b710bc5ad4bcb87ca10c425d84a894cb01940b282d914c9156e2ad859303520c440d68bc9863e03425e3c16f0c952afe0048abe978b0ed41d68453041211625e1c43917112f06192831095070fac167457582d215d2186c32315060c325cbc325172d2efe0018ba68b4707642d14bbd8286) (q (ReplayFast.packedGroup 6 0x165400783b7059a24541dc83711242128c2258ce283d3216c487891f03d233d41a586788b2b2bcc1c68d3d0ca216541f782e69a73088c12d8108982b003c2464595871a0e541dc8af3063a245c69e89110b2a1a6c19283930d5218a4065843b06cd16563288915112e2bcc1c68d3d12220ecc1dc80cb072611640d6890f063a245c16883b706e224842ca82110352157c2be8b75054e32ba328c38d07722bcc18e8917112e0b8c3284af38196243c44b83b907660e541c68b89072611640d68c15122a0b7c1718911123605bc0138169025a194c32c853b08fe2bca60ac3b30772032c2298459041206b448789170686002c00783b70dde08440d4855f14fe0c4c084823906e2071449080cf09462fe6071846d06b51bbe007810a89db147c06181a9021e1236108810a850b0c7c67140cb921e225c1dc800b07660edc48e8bf90686032c4888c15122e0a14147838709da0c9c3f5848d14ea157c53f831305be24541b8892107261aae254821f072a033c37780d0891b13b45fc800b019624441d98285051e0e1c4878897123a06e41dc83b7042234e433583930d5212a421e89210d4e125c10486ab08da123269cc00b019624441d98285051e0e4c00580cb12220ecc142828f070e084460a891707720edc254892106e20b7c48a447f84220ee41db84ad08fd13b65fc800b019624441d98285051e0e1c4878c15122e0d0c48e889707720edc18784ed0d361664256851f14ea084423fc49909522482142cc15122e032c4888bf9068611fc44b831f050a0c3c2c88d39003234ec3944c15819624441dc800b07660cb40f540cb88fe2fe41a182a7123a225c1dc8c15122e032c18f831586ee0c6a065c897121e247423f82a717f20d0c60a8917004e06e4140857f0af614fc28f84ef025a11246a18a7517f20c54256890f112e24740dc83b9076e08442548921093219ac06581c89a8712b40ae83b907660edc18d83870d1a102c1fb891a8197084400780cb062a042a60ac323175d2fe623f82a7112e247448781b9182a24440138d43122e0c8c5d782810afe15ec28f8a7d09de2fe42234d439a8607241dc83310631350e44b8c151222009c23f82a7123a243c0dc83b90cd2350c18f82810afe15ec28f8a7d09de111c5fc8917070a0c725fcc897121e06e41dc8bf9034e117c48f4d43921e225c0dc83b90632199c19189169a830e2c0684c15982a34f269fc239021534f61dc8319122e002c1d9828f112e2ad4172865182de246c0b486530c9e0c2c3284c1588fe243c44b891d00160ecc0078285156a0cec1c887eb004634e42ab8c15021534ee15b8c9e9a730c7c44b891d121e06e41d983b70a6e129c096844902ba12b4611c40b18a911fe48c847f078e244a23fc91d121e225c00583b305460d0c23f89171846244433ec28d071a0a2a23fc91d121e0d441a781e919ea247c23f84890cf9308e0dc832318460c3a671cc851226338c1d9800b051a24440078bf31a6f0b5c48a4ce38766002c14689110542225c013800f1a622f7442d8ca3006e2fcc6718914995f0a8c64fc913190b0f1c48c4c65864632ba627c16107410bc610c8a80810b00841e4808482a70bc42d54085879e054c0428c6511bd054e0428c9f07d6313c0328152989f002463281d9189e321269ac1d9007a34d264fc08518ca267a642c75d005220aa632c00917e5313e0db8325034e147c6424085879e02125d4c0211751169e01085a6955709d45554c499892313a623c02118c92c0e2198b02969301cc64f45ab80e6311a042c543010a237a086c21102190216042854380e62fca0a9c14303b200c42d58bd50a7a150c2d98153027502160428b4903b2050c01885ab17aa14f42a185b30276054c4cf4d3580d20474667854102f204ec09283a08ddf081c0e3408580e602143778bf311393376108811702191bbe04286ef04ea00441dc83b717e61e14458806917aa0f34108821911ca337447340858dde2fcc69a8791122600dc03180849a6b267c01e806501091bbe13a8011076e2eb43778b4980ca267a377c3b7175a34d44cf88df010b001c29b8a8f14aa138c0b08c690ae202145a48159035e06cc0c1812f049e1bbc1094d35807a2522699c3c90eb934c648f83c5123134be4ad8a37879228da696c4bb09452e861598149174134ae4a483c5129d34a61e489bc9a4f0f245274a278792289a692c8a5077a229a691c0290e5d34861e487a89a3f0f244dd4d1d94b616ca68dc27315ad333e01e8cce97f30c8c0dc8447061e2fe40d34bef8b3215fc5f74c858b3215fc6424adb84ea2b6a5d6c07117592ab625d8aac8efb00e43be4d1987960f1c4de4baf804e2eba64fc3ed193d311e1f68c46843b159410e4d1780ce267268ac2dd12d12dbe0b1837105aa2dba617c3c712dd119e1e48a2888c30fac56642cb85e60b2a0d5c46708c230bc0d54d13885e337e53985e70352337c24e4d1186462be2687c03700d60f7a617cc2f093d343601b8d0b80d62a224b2c3c512c92ffe5ff8c449a130f244804a79981a11622b6c1dd069629e2234c56d11510b2e192802505960b3c168836d08d1341e25d84589a0b00e45cc446988d22f02681c3c512a9085610a897281bb00c407880dc9a03332c48b4255865200dc12a45ab803616aa67fc2d7163d331e1e488b697ab00f46634af995f2) (ReplayFast.packedGroup 6 0x20c348861303be23dc47681fd86e215242e341df810608cc0b08075132a26d45a9814102862d7c1b084f28243003c1c883851a7e04820ebc161138504861fa844f067a10ec1db83b3071e0e342058391038a07b4102820703fa0994317862d0c32183431084d9046a12e40c481210be617e457484f517ce077c0eb892c84cb0cf40e2820517be113c21d83b707660e3c1c6840b070a08cc61080830d221a54132863b07ba1212610c0830d2d0fd619e8bdf076e0ecc1c7838d0816308434b83f5085a1ab2610c38d071e0cf45ef83b70766102c1fb83f3090b10b43494265838a09940f682070c260dac24284930932088c3404bcd8c5e0fdc3124bb78772002c1d98339051e0e4c2294187830e2eda5dfc18d015907ae016833503d503a608d80e897570dc467d4b97947206e447644ab886a0fa4255468789861162273c4e702b11a16342868707752e4e5df8323165d2a865df832315412df61e788b096e30e1418c4b6d86e22a7a541c07115052d9e1e2897a96970adc6124b3598e216fa598c34f16012c6e1758ac695e70dc45cb468983721a22564c1610b152ab616b82b095470ef45564a6f80e22eaa529c06502c2294c2b84a6b8052033a3dacb6d0b051de616b8a6a8df305840ab46f780762a22372c3e504e22a8a353c3bd16b11a2600f8a588d07318c0b08a528ca3019c37b404d89be01322cac01506ad15ee013812a8aef06dc5b845678032050c52e455794ea006458d44df89be0472006c00b001a0eea289c02f14b616da27eca5706522b245b244878066347203cc43500f1120e01a87b488ff01b45378b4a88f329fc5318b6683c30784241445785ae2cba228c4c907120a2a226c19d01650fe623c84d486e70afc1fc84fd06e50916122816a833306640b5444b89c6144a1abc03918a10c4e2bf803918b10a8e37283c90df10a2e19780d4850b14a42b341e9802a0e82078c0d9127224fc19387ee81b3036459887f481b30ca4192896281ab10cc18d40cb81e2005c06040c588ea2e4c54d407987d21de203ac0c5070a031403a8377122d01d6062836d00ea0d0c18985910a6e0e2406a80c5112e002c1d98ab5070e2444145854c80eb0354062836d121e225c1dc800b07660c6448b80cb190a244c151838b054e0e1c55a8389051624440138585025a14f429f857d14fe334413f83130fd60aec07b805510b6036452c807500f217fa065c0c50016032c1c580ce81970ee418c8917019607a406287eb038a2f34121838700160ecc147828b1222080e192864e8197031406583b907660e2422c41e987720c6448b80cb07660a1422b8487040607a2142c3b903fa082423c81e981d607a206ac0d506f2031206ac0c5070a245444b8285122203141b6806705ae03521a5c06705ae0b12142c90f112e06dc3f581ad01960ee400583b3067e11641cb80d081ab0b142c18a5f16ea0a9c67140c5819603541ab82851242225c48781b701aa003c1db8595059a245406580c504222cd45e5866512360b5419c8910818b031428a855f112e2eec48740c5912e008c48781b701aa0c7c061834b14ee032c06a8897121e06dc0118595018a1144096828b912e0ecc1db815d184503161428921112e243c0db80c5001e0edc2ca82cd122a032c1dc83b308aa199425d82d912350a1644b8023121e06dc06a831f050a13ac53980c3069606a2142c89701aa032c00783b70b2a0b3448a828506e2245c1998911121e008c18f853b0af6311414083d912310a1606a831f0196243c44b82850fd606dc011828b12220ccc48b8311150216445be8c1485170a2c06580d5112e243c14287eb036e19ac22880230b2a1a4418f800f076e0b3448a83b305aa246c205815d047e2f3409682650a7a088c28a868301860d2e0878c148517032c06a8897121e0a143f581b70cd60c7c1db8b3504222a041978916850b031435380d5063e032c44b833f066e244448b80270622164452f828107aa246206ac00f076e1654166891500160ecc147891105ae0352081c25b0445035644b800b0b2a0ecc1478911004e0ee406280cb08ae06b422984ad0636245c00783b7059a24543488371124212ec48d816917e903162ca80cb121e225c00583b3050a0a9c062828f122203540d6844d02061a4434b8b7508fe15da081c00b0b2a0ecc062828f1222003c1db82cd1a6d03561dc80c5001616541d9828f1222003c1db82cd122a032c22c82d70772031418d89170b2a003c1db82cd122a1a441b8834b1241031600783b70b2a0b3448a80cb0876243c44b831f0896113c14586910d2e199423f81b7035e06cc34087eb067e0cdc488891716be0dc425a85f30bee148c29785c70c4a0314081861301aa18ca145c0cb089e112c1458357867a1faa145c31f121e225c0db80230cd619c423f81a90abe155c28a85370186020c096428581960ee41428917065e0c6a142ccaf06860a2c142830e8697032c44b84bb123605a45e3428b8b22297c671800f076e165416689150ca20dc4490834b061232bc44b800b07660a2c488802701960ee418f844b1642128c48d83571842101a328c00b0b2a0ecc1458911001e0edc166891508db0b5c348434b995e0d0c44b800b0b2a0ecc1458911004e003c1db82cd122a24641a583130d121664156891305422f746518d0f10b50d2e0658caf08da)))) (q (q (ReplayFast.packedGroup 6 0x10ec03b800b0766034414783990fda1fbc1bb81b901b2199a0e2c43b00ee0ee4005838d17120b9406880f10fda06e4333412380ee0ecc1db81610c8619640dc8443125a193c1c6840a820b041403b800b0ff225c419e80d0820b01dc1dc83b3001e0edc09187fb020a1162091c07700160ecc00783b701a204161c6838501b7102c04ec10b010308ec0cc407f8c7e0d9c30c407780ee081c00583b903be0ecc0e38453041201fc1db808117ae08e40e280cf070e128c12e826f042204145c4809d035a036c0b281610246075c4524123801e042408b80ef0466232c0d485590abe146c11a812310a908d608d80f70f12165439140db8016033c077800f021201d411a88ad116a06a42ac855f0a36036c0ec884b023603dc3c185950e2d036e03a811701de036c42580e301c219e433d830b0ced036e01e80da846b01d40078109022e007c0b48233130a06a42ac855f0a360d5c3d5811b10ee048e01e812284670edc1d981d788561022040c07f070e081c00780810215041603f8387040e02740eb8104842f2b745dc4081801e02020ebc09d03be1964103861b046e01fc1dc80770766071c229820908760edc2498bd7177208e42fb81c50a5e174a082c00f182a191c040c2391a7101fe10381df013a01dc0d6800b07660edc14783990816041403f864b0cb2186c323807d0c020dec0eb83f10caa068404041d786f60d6416b81d706f226b20ebc1d706f227820ebc21906f228ea0b3c9d105ae278203fc1df040e01fc610862e80ff04141db83b3013a077c2058207038e10ec0d6823504661894340824104ce12e40eb85f900fe08640b088ca80ff01fc08f823509b201d445c898502ce085c5748141039e305a133c233040e18940ef809d076e0ecc20583f30d260b6c169860484b305a40b28cc700e908ce1fb807703be081c005809d076e0ecc2058399051e107a0ebc1d7120d04161db83b3013a077c205800b040e01dc1cc828f06f20bec0828625179a0f72082c2fb04720904111825904ba099c0ef8077040e0e6408283b90766071c2298209038a02d421d82330b8e149c2998427089e1ac431a8661074a022c04780b10c15113e1fb8366884f1a64319865f074a022c04780b10c090bee11c82410446099c0ef8077040e0ee41d981c708a608240e280b5076e0274205843b0c96196430d842706cd09060ef8077040e0dec1cc42078772077c03b83b3038e114c1048241022607120e3c1c90226002c1db80770392033c10381c704720ee40ef82fb06f612a217dc0770392002c0678207038e08e41d9800f05f62ad408542fb80ee072400580cf040e071c11c800f05f60e1c085439b84c214bc2e342fb8736077c17d844f010605a40b28697117612bc45f444f85f60edc1d9809d03be102c00580770392033c10381c704d6192c32c842787e210b432a40818c9601f416e82d9010218040588a6f1412272c4c78bfb11a10bee1db83b3013a077c205800b073601dc0e480cf040e071c11c826b05f6192c327864700fa180405980550c9209ec1acca19132a08644e842fb83be002c03b8399073607240678207038e08e4112826b016a01ec04186050d2e02c4059805509b20ee41db83b30d0a047c00785c70a62041c1bb809b02360a84345835905f61a3a1cdc39b0016077c04e83b3076e186c3148387156a102c3128bcd083f0de41ee439b80ee072400580cf040e071c11c800f06da042a0efc0770016090c1cb81df039230740e341df8712003c1cb81df0212096c08541df871212f4121839703bd0dce32780830d190b6e03d807d0c9506661d983b705b605ba063c3ef02dd027611f83b3076e05bc0cc816b07de099c0bf826d0336071c21d84c3080e0e541c380c706e61a943548609046e0c1c04e84b886e708fc0cc816f07de05ac133817f033609b40e3843b09860edc1d98407072a0e1c063811f00ee2f7c00580cf07722e2422980b5001e0d9c350860b0d5a0c1c26e81090216088c251837317f21a8a1b9c39b06160d74281841e818f18a431785ff0c56031c18384b3013b109c2fa407787660edc1c6838f013a01dc0b7823f05b7101c0cd816a83bf003c111810a82430e7417c8372818f124c24c82230c45027619c833b039101de03b83910c360e34325807d0c0204841c28653076e0ecc1c7840b001e031c16b82bf127a2654326809d0c8205e43de809b0211031e1db800f181a0ecc1c7838d0816048403b864b04ca0e4430d8081070a194c18f81ad12ae278450282db025a14f429d85150afa29fc53984ef0502077c0e48a39016a0cc40638b791462183c22384f907360c3a0efc3b707660e3c1c6840b001e303409089e112ae0e4403b861b0cb208dc18f81ad08760cf422784b91066195c2f980c106d22ccc27a8bb282430e4403b838d0c960edc0078385181a06b409081c9089e2edc62382dd05b2272c468898f091a1602090c39100ee186c1c78659070a0e34325800f076e30340d6833d06760ee41db82dd05b202044e588d1140e263c2c084af042212a45044077801e0e441c68385071e0edc606831f0242072419d8331018e077c5e6816500ee020c0b48075116a22cc45783f5879e09f445841df876e0ecc20581df0c4a0f76132816106c326b416b899484cb235c16b88ec83bf072405a83b70766102c0d682331842) (q (ReplayFast.packedGroup 6 0xc6c1c880770c3e0ecc00783b7071e0e142058103021503664e0807707720ecc00783b701b230341c6838f07220e144d7840b0c3e19ac1b881030952271a06cc0770cce048c03fcc53132d01661d983b700b20e541cb807f0177101c205819b048901fe02c83b907220ecc03b839708b201fc08980d880ff01641ca838b07720e4418d83b300160a3c03b839708b2199c03f80bb0446317452240bb8226016203fca0d142e0c9c089882680b301fc02c8197032205aa02cc07700b2081a04ec23b02d5016605d809d00fe03d40b6800b00ee016406680bb013a003c1db817701b230341c6833902ce06dc0cf405981ea02ec04e807707720ecc00783b700b2071422c833d067230341c68407033f209c0cf8832838b03d405d809d00fe01dc00783b702da05dc06c8c0d071a0cec0b381b9172e285c0cfc16105ae2f1a0b6c3b3001e0edc10f405980fe082c07a80bb013a01dc05a81b7017e016407d819f02d9059e0b08167178d067e03f820b0176027409e807707720ecc1db814d17ca123c0cb845906722f7420489db13a227b40b082ad0b8905b61dc83b3076e11540a680d9032e102207ac07f033e03d4105814c81eb01fc0cf814d017605b404e8617016e07d40058077019a01fc1dc83b304d207fc106867f0d5e11541b580d901ea207c3fd81d903b6158c292848081eb0ecc1db844101ea1a820b6c07f033e02ec04e83b3076e05342168269041a082c0b68367087e110c07a869e82db0ecc1db80b7017e185407ac38d01e905060a081b7038227ba0a0c1c51081039611d81de817701fc0a080e501760e340b6819f07660edc21680f58332102a05dc62f033e01dc30f83b9076611643138b8f075218b42f981f706ca148c0a6814f0416010c30680bb01e9039603f814102da01dc30f800b001e0e241c780d101ca07ba0b6c19f0321050603f83b3001e0edc0a0816d043f101c2048387032e075c0b5416d80ee187c0a0807f02ee0e340b6826b032309a40a641778772002c1d9845901a203620b6c0770c3e050431782310c5601fc005816d019a034419e820b070a18a40bb81df0c4612644fa81b914a105de31283010c5e0ee41db84930952128c25b825d02ee17d20b6c62b0c4a0c0403b861f028218bc118807f07720ecc1db80d90876116422a84b9070a08342fa816d0952128c12e817784de0644142861c82db0e14100414180ee05b430f4125898e07ba03fc0770016003c03f8389071e034404e861f0c320394092861b048e07ba04ec3b300160e3c1c9828f00ee03441dc83890636003c0bb86670cd60274135826d043e12f425f81410942042433982230172184407d8b8d01c6198c334847b08ca0c2c5234223904e317441d421f8712080600781ef83be042a0bbc07702db002c1c780d1071203940a0823d03bd05061c486ee81cb12f425f80d981b206dc4f940d9903a06e4423409d801e0e240858077071208f40ef84bf02da081a03fc077013a01fc1c280d901ca19c430f8639046e047c09f8141028a05dc0ef823b040d05de03b867109b20ee41db8493094612dc2fa85f90a522ba40bb865d0826109433640e581b201fc1c2838d076e003c606809d0766039409f8141028a0494040840b0cb2186c3258653023e07bc329865907720edc32d84a3092a27d40db81b906cd07be11884d903de195420984110c8219340bc8177073a0be415f8ae90b1e0bb20f7c2310602109454c85c302ee17bc32084b9083206e432682bf13c1077e0078d3881cb0584040863681b301fc1c286ee80ff027403b800b01a201fc06c80e50c7a199c0a281c58372206a072c0d900fe01dc00580d10772039440e812310260c8c18a88188247002c1d982e5051d039606c807f00ee002c06883b90766116404e81b90ce2187c31c84d9046e10f409f8141028619bc072866308e22c5423786690ce60d7408f80770b8e13cc297861104c22e3412b863081cb050409f811f046e13640ea839a81b301fc03b83b9076611640e08671043e187a03fc09d00ee01fc06c86390c3202fc31e40d980ee002c068813f0282051406c80e50ce202fc35040e5823e01dc26c8237097217b42fc859f15d2092c09181b703aa199c33180b90c2203941008b8d03de0f3c33481e70c62034c1d1835d08b60d32091c3b9076611644f740d9828a01dc1dc83b308b2187c0db89ee80ff01dc00580d1013a01fc03b83b9076611640a28840813b01dc06c86390c7e186404e863d017e110c082409d80ee036431c800f076e30341c6863b013a048c0db892f124e0ce416b89228247036403f809d870a0e34007809d0245036603b80d9038a0704338861f03be10ec03b821f8cce10f405c866f17ca18420efc077001e0e14103810b070a0e3403b861f0207003c11d810903be040a103c1610c85077e03b8665043e020c0cc8642838b036401183b90766003c1db81c5063e30341c6838503be04940db892f125a249c19c810b0212102c203806d1246084411d825b02b2088c2a884a30afa24ac1408411055a0a9c150892483bf01dc0078161013a190a0ebc23b0215071605a807707720ecc22c8971125e06dc33381c517120b9407841c580ee0ee41d9845900160a3c1cc837701e104161dc800b0766116406887fa81b3003c082812302de07140cc823b01b2071e1c2810a81b3) (ReplayFast.packedGroup 6 0xecc03b845900b2040c47788e906460b74346410387720e2c18d83b300160e54147807708b2016416a81030d19038e1dc80770766116406c8059001622b445d81bb0fb2036e08980d081b3016403b800b0766003c1db810501c6036406d839507160e44332828f059a22bc16a88b281b7041407180d900ee19c402c83b900160ecc06d84590cce034445d87d9095e0c9c09288bf116a178c45740db820a0e1406d4125820a038c02c807707720ecc18f832908b222ea082c05900ee0ee400583b3001e0e4c1c4838f072e0a3c18d866701a203d4072c4bd0249038e02c80770772002c1d980e508b2199c071839507160a3c18d8103822603d2071c07701ca199c1dc83b308b2016400580d1020a038c0818ab506ea03d2081c0e5020a038c24980770016034430f866707720ecc22c867100b2003c18d839901ea0b94146816f0c8605b405c86110212016403b8b8d0206198c0f6820f0cde10f41b2850d114e076c466416d82ca1f92081c07701fe015403d860281c701dc00580d10cce0ee41d984590ce2016400781030cd60c6c1cc81df021203d4131826905ca038c3f4890b064e23ea071c0770016034430f866700b20ee424a867301c6184405c87e7095e1f92071c0fb171a038c24883f88207016400583b30205041603b800b01ca034433383b90766116402c86ef02072ad41bb80f597a6234c47c83290fc103961c2839101b71bbc03b83910c3e0e341c283b3076e036c081840a81b701dc1c8861f071a19940b780f480b3036c02c83ef00ee05bc0b4864281b7016406d80e5020a05b2072c0db00b20e4c0b640db81ca036c0db80770016003c1db819107260e241c78397059a0344403419181ca036c0db81b900ee0ee400583b3001e0edc0828191181a0b3422c838b01a2203a0c8c07707720ecc4038ce5135d041607280db00ee0ee400583b3072a0e340688459101d039606d81b70372016403b83b900160ecc00783b702c603941c38393072a0e34068810508b2064441a82df059e31241d082f30ee9064606d81b7077203945c4839300ee0ecc1c684590372002c1ca80d1107a0e1c02c816303660fbc0b786590c36194c1b88187842e171a0bbc391038d039602c816301b606dc0dc83ef00ee0ee400583b3001e0edc0b78bc701ca19641f8865502ee061c147845905ba281c4148d410599061e1f7816f0722186c16d82d30c0105de0b6805881cb016403b800b0766003c1db8389071e0e5c166828f01a205b416e882281b701641f780770016003c1db80db02ee03941c98389071e0e5c16680d102de25fc40b8163022905de02c83ef00ee06440c3816302ed064606d805907de01dc00783b703220e24166816f12fe058c321419180ee199402c83ef0ce20fdc0bbc16f0c85036e02c807701b605dc0c382d90cc9061e03b83b900160ecc5c48393072a0e344c084590cce03444c38327100105de06d805900ee058c063864281b7016406d816d87de05a416c8bc681b701641f7807707720ecc1c98395071a036c22c81c1130e058c0b781158c9e02fc30d40e581b6070402c83ef00ee0ee41d980e5071a2e2422c89eb130e278c0b182df13a605bc10140e581b6070402c83ef00ee0ee41d9800f076e039422c833914f225fc4e5816305ba2f1a072c05907de002c1d9800f076e261c4f18163181a2f1c14782dd13a5036e02c80770772002c1d9800f076e036c22c80e501a204541ca838b03320a3c166816d05b20b744e5416d8d2e1a34325844302c6261a072c07707720ecc06d845900b20fbc400881f02c60394221816f0c9d03961f7816f0cb1036e02c800f076e0c7c606838d070a036c0728801102e05b4409832d02ee206425783710d5105b6036816305aa059c34b86910af2126437840e589260e141c8838d076e003c6068059067a0cec198816d095e1a5c354818712fe058c32c80e50215061e16a8371139905b64e989e313d60b541b8869081b70edc0078c0d01b605b44f1833d102d05b60bb8385063e01641dc83b7030e0cf44c389d302da27da0c3c3b9076e2004410881302db058c0b6417786720cec40f40db837e06f406d8cc90fd9059e0138b2081b7016406d838507220e341db800f181a0c7c19d816682db12a40368027042205645b08b2082cf059c49389e700f227920b3c16713ae049c03c89d482cf01b40b1802705aa2c8464786250af2137408f85c714aa14bc0ac818702ad036e1c2807513160f3403c898880b30ecc00783b700b203640b38c0d071a0e3c1c8838502da0cf419d833102ee06e406d898482ef26bc4cb89b702ee271c1b8846c82ef0edc1d989c10816101c0cd83b9013a12a20b6c167070a0e441c7838d076e016406c83b302da102c0cc800f03ad059e02c80d902ce05b40bb880f130e0704400417780ee0ee41d9868682db310c4c2416780b2036403b83b900160ecc1db80d1022a0e541cb819908b2102c4c281b91381036603b800b0766003c1db816701b2034408a839507160e5c0cc8665051e0b34205836081b301dc0b386670772002c1d9816d01b2116426184bd0726131c4068451051e26d4192899482db059c1dc831500ee059c333816b024626d4193880c82d731944c883271005059e03b838d071e0e441c286650c3e1bbc08180f58106190a06cc3b9138203644db8b8906ee))) (q (ReplayFast.packedGroup 6 0x1e4252836d04220dbc18840e781ee039a0c8c37f150504061ef8c86819b0404066418186e20bc2001c00302ff08642ae4177887209dc54e40bb869e02ea0b6c45f088d057e1e789a0824b06ec2f08b3282470b5c375412185ba05941fe4109872a042208cc1b9003e05842c241158a7a15ea082c36d165d040e1b68b2281ff086452140f5828a15ea079c337162103961d783ad06fe01cc071cc0d063502fe1d780bb96e20c7205cc37d063502ce26783e90839026e15b82a080fb0cb40598317053a026c03e40b783b6176a04dc32d013502ce143809b875e0c6a045c16500ce04b429e853914c6295427280bb058901f614782b9050d015e5da850f01b101560108c6e80a7092412382430d7208f4362826900aa1b1c059807d0da60e3c263838909221b4436a83db00ae014c3654057848e090c02a86c700fa1b4c18180b304921ae411e86c504d209ac1c9838f0d921b3413d836300ae1b6420c86c308521724297854701e60ad405a80b7008603fa029c6cd06c60c0c08f839d0b5a0eac2e48531068a2ed407986bd0d6602dc029844c80fb091c121805504d602fc36c840d08220e3c216824704861b3436586c70c8608f4362864504c6130420083ff09aa1b2414383bb04f611cc367829f052627244ff82191319015e17f811f093604841cf80b90d960eac04584fb00ae1aec03e809b0d6502fe123823d04861b1412980550d8e02fc36a83690166092435c811f07260e2436486d105fe126c1cf84cc817f09a4135842d098a1242059c243048e190c32284dd09ae136c36986d90daa09ac0598269085a0f8c26283bb08d6122a059c3ff0859015e128811880ab092412382430d7209a4112826b07260e3c36480e30a56148c05f805700aa02ca02bc6b90d9a1ad4059804300ae07e435e40bf8d7202fc36440e38b8e01f405a80b70d66015407f40bf80fa1aca05cc07d01621aca05bc0b70d6a02e436640b7817e02dc35b40e1957e2aea06cc307177d031e063816102d22682063c8e102ca22c205eca7314fa179c0d483110886127205dc1650ade12640ac409d893e056c26581730301020e08d80e681031f5c0a387e280f7051438340779612250203ac16315b101661e489f0801f058400f8ab68017002c1c6838f00ee01ec00780750d2e020c32c400f876e002c1c783b3071a01dc03d840b001e0e4460680d900b2189430d8bcd1196099419c833b120a06ec3f24075876e002c1c783b3071a01dc03d840b001e303402c8075116622e416c8259178d01d603a83b700160e3c1d9838d00ee01ec205800f181a0c7c06c805900ca020445288cb11da24140dd87e506760cc413288d711ee0f3c13e88e0810301dc03d83b7001e002c606838d01b201640b2809d0c960cec16c808080eb0edc005838f07660e3403b807b0816016419c8075115a0274465407580160ce419783b7071e0ecc1c6807700f6102c0078c0d063e016405d8075116622d445c88af00ce0b641fa40bb80160cf419c8c470876036411883b7071e0ecc1c6807700f6102c0078c0d00b2019404e826509722f1c2fc815f0fca0edc005838f07660e3403b807b08160164452811f01b208c426c8391070a003c0d880b70c26042457483b700160e3c1d9838d00ee01ec205821100b22f5442a80e103aa19d204ec07700f60edc007800b181a0e3402c81650c960b7416c88d0810323143ef81bb11dd01ee005838f071a020203bc00f02ee002e02c80770772002c1d9807b07260e241cb828f0636034404e80f50176193c1238201097e05ba05dc07b072601641d9800b051e01dc1cb80d107720e2418d809d01ea1a340418626813b01ec1c4800f072e039203dc0d900b201dc1dc800b0766116405d80d102061f9c03d809d022a041407a812302dd027603d810300ee002c05d80d107720ecc22c8059076e057404e89050816048c5c480f4813b0594071407b80b20ee403b83b308b2040c07180c700f60594482407b818e057404e80d900ee002c05d80d107720ecc22c805902061f9c31380bd119a229c071800f076e102c1c386ef00ca01ec108860717aa04240d080b10236215a063c09d00ee02ec1dc83b308b20164081864f018e2414091840311b20e6434682d706f223ba063c0c70c9d027603b83b90766116402c81030d421a74092864f018e01641dc80770766116408186a10d3a049432788cd001602ec06887e701b206c40da86e30dc2229c07183b7120a12e420382e30bf20e1c477806d0dde084404e8aef02fe0754574412587660edc0ae83f308122412081c103020b0ee418a410380ee002c05d80d107720ecc22c80d900b2040c1c38ab501ea1a843138373087e066434f82690921040e0718077001602ec068806507720ecc22c80d900b20e641688103020a1a843138231024a0fbc17182e5188e05b43f081fd0fbd05b606c80590376231c462889911820ac4020827d1185049603b800b0176034407180d900b205bc327816d02ca06ec465410581b2016422180f50c5e0b9405f816f02da1962081c6a908861a6a05dc3b900ee0ecc22c80d900b2002c1ca828f0176230446c81bb02261f6a05dc3b907160c6c1d9800b072a0a3c03b845900b2040c05d811301ea0b5c34640bb876e003c1c58395059a0ecc02c80bb11d9040e1dc838b06360edc0078395059a) (q (ReplayFast.packedGroup 6 0xe7e0058aba873b002c2b94011801600421cdc1330272305a1c5c02714ba04c42ed419d82c60e2a02fc19d00bd0e660058271077e2d621cbc00b15ed0e2e03682fe836306c4581438980161b921b9c35106e50e1e159803315f90e1601c8d0a86fb0b5c5ed437b801609c45ec41158646009c0dc8c27022907fe01582b70cf907160dc836881cf0adc073419d838a067454b40e7838a2a5c073819d833a07fa073c00b1a3600a402fc05f01cd0de62fd8be283630d3c19981b086e710cc5b8853486df0d445b88b7686d300640a181d9182d01760058aa880b7017402d4367836e306a137c1b70ff907960f2826e86cb01940b0801f168102ce1e780b286c305845a3435f83e224da071c43701c5056e036815a86b30d645b4435d80560adc1968288846706ec1194177801605da18bc387071a0c5a1acc3b506350d360b2816111ed06c61e0843319c20e240d8434780560adc5688289075e2e221a2c3c10cf90c2e0b184e68327058c18540a1957601bc05280a103262d42082cb9106a60c7c082820e86730c9c0dd8a9285ff0064243423b856e05420a3c23b028e0bfc0a4893a86630f343ac432f803a007c00a8704863b0b745b5827e862b0c541e48964862b29044af430b8292139a111c3c50e6902e617780b9071a088a182c02115c609fa181c01f002a1c6a180c02700361c7a17fc143028d0bee1e4876685f3050c2bd42f18b2e152a16dc1b718d10a6e0368019083506ae036816105ae012c128412985aa0ff2043c371043206ac10c837114f6118c536404b803e15442a585050afa14dc0438b75009604a2102c29b07be303a0f8c94306e224e204cca9705420ecc68d81c50132317a07bc0f714d5053601481f0819b0c8c16d405f81ee071402f819d029a081406642ed864e2bb2171c07317290b6e188859116ae16ba169c00b156508260dc800283e30ecc1d88aba817f0d3c05f41e1888e09340f881e0800b001451f411d82e60942002c11d18ea292463b8209000a010465382d7195a16842a8853d023a31d463b8571025e0942104c3cf194e047463a806714920b5c63b8027163d069603682d7185615c208eccad00ca047417682e318ee292401383b3147e06943e4807115b600a441f82f905e1069663b81610412292209dca770a9904761698c771492009c52d82db0f920b4c63b8a49004e0474547854114aa28fc0a181790af604ec2a981a518d50be61d6832517dd0b6e1d682da85c70eb417187c905b72eb416d8ca685e3039451e42e385c600e451f42ed8ed60ef43b442e398ee29240138c5885b70f3c51f42d3875a00bc01a87c9175a329a167ca8f07be2a1c2bf8b12859b0b740b48b350ae90b2600b8714857f331c44b42b98792240a15accc31141014e02984c8827b008c376834302790a7e15b85a4853b0a7c01e829c853f0a7c3bd80330df90a7e01c8037053d04f619381c115ea0abc2c8813d0a2230d42b042af96c616a457a40eb86aa334c5f280ea853f00bc387429d806e00c437f400382c6000c5fd4293828a008c52d8c44851f0c9c54d8477068611f45c28af4851b11e42af4287836e29dc622428586f612aa0cac2f5032909ee1e48934825704ac552853c84d704ac0f6853c84d32bc463f4267879a236a132c21106da12aa065cafb09d6032a131c3c9132501fe18f808100fd09860dc812a84bb002c13984310d4d08ce10c84af0465096e03382d7197104ae0a480190255022e00f808a801f01940074259805e2e82091c0670245095e00d8482824b0c9c092423780ca1a0a0c3c237030d082e193820a84a701b465a425180ce1be2125c27508c1011e1828046817310e405c424980da055a123c4370175035e00080d6845b09c456f4183804e0b540b1806d164215e42bf8a5509ca14fc0ac815707fa29a4096824f030608b425a81f3156109160b485b284870b64033837114e108fe1e783cd134908e615782ad00ad07fe0ff814c84430b741af421d91be0f3c45141fb89b607ea104c027074102ce05989dd102a230a0e3c2f30b5506fe4a783c712d906f6436819b878a219a0c7c21d0ad102ce05981b7037220ba059ccd90fb9020621884bb037a0ef42298209037e08fc0cd84bb077a06f421884530412123c0de8431077a12ec2298209037e0f94059823f04de134411084a480f701ec0e38080816706fc0c780b283370f9425d8431033609bc26985d5094906fe551838707ca0ef425d84090862114c0de8209036a2f2c12e8239037d09061de843107ca08f600583ba8477051c3ab81450e5908d60b285be8467172c0d4423186ee0cc418b422580522cea111c3ed06fa0b2210fc1b90b9629d210bc57d14fe2ca2107c4370639083619d834684172e0c52b4207804e2122101c3c510d908064338273078e21820fec2d7172507e66258b0b113507de2c18501165507d60348cb4838b03dc0e241ef84ee10dc5ac41ed803217720efc50114be0224141810f1791076e0b482d90b7d075e01683930511071e0a181490fed0716004805a837f10ac13741478e3623540a3889a80f71c2403d870482d722d445d8323115d01fe0b5807f136d02b61e48a32808f011c0c2808d015906f621883bd1a0d06d621883e51a5906c619980d4834301c45ca419f85aa2d74162419989c20b120cbc4ad14fa29cc1f48435099e) (ReplayFast.packedGroup 6 0x6d403f8095053e0ccc158874900ce107c1cb89ba866701fc22980e0853f26ac14f8a1c81c3007c0704321836e0c9460f40e1836a0c840708333007a019c1e48ccf037206dc249899313760b5c648818708bd03861e7832107920ac4070445f863e02044dc40e180fe21d44cf8cd501c10c861e4809513560c84199888a86430254190807f07ff09cc005c5a505ea002a0dac01f19320f241ff809500fe117c18481b5007a01b45478a87151215440698161001e05640b9821115ca07d41ad445f93be01940b08b1687ff0f3c00f807f07fe325c66a8455879221ea229c06f080d10b61e4842c853f0cd414f876087ff10ac15883fe889b0f34509442397ba2e2c091c2a705d2048a070c3cd137903261cf80c901c1037e08781d901be2dfa20ec16105ae2b2a1b1c39101c10d5e037822c866b01941f9400b8236002a199c03d04c70194131410d836e0e6c08642f185260432151c1d505b5073e03382d7038d063e1ef858d05ae108c1a5414583720e6a09fc1b9083903d60b482dd038d033643f843f104901fe00f807e815b09cc169407f81ea02b403f80cd17da0f3409f806d03aa09c4544855f0792302c22683e9076a078c3e58b790efd04fe04a80ad0f8d03d669080ad989e02b403f80cd00d60e142af803909260a8c1cb8d1f037217f452c8a5d039e04fc0a286fb01e902b603f809500c600e4544853d079a28dc17780ac80ff063c04a807f0f8e0ac60ea806d04c72a2429e8262852704e4099857684c7003c097857083ab04dc09982f104a1063e03f8d20821b0c940db810d180214f42af8bfe81eb069c0d481d5031d01fe62780cd0072098c07a806b05260e1429e81b7132602d416b854d056205a418f8325162201fc4da40f5819a098c04a8c4f036e0d5c29e82df01ea26aa131cc4f04c50cae3b383b91441098e0318039019a02542498ce7030e0254673826300c600e416b82b1063e2c441e78ccb00c600e416b82b1063e0c8c67f89a3010226820c3c0070a020f7c2de82d902d20ff452c80890372061a190c3cf14390bae0b082d70a9a02245b28b75037206cc2e383630b3a0caa066c01f019a2ff20fac3e9099e0c8425540cd879203320b3c31f13da05e40fa82530afa059c4e78333066a0502066c0cd012a277c4c1838503e903365fe80cd07920baa1d5cbcb0bb22a8a175c9e908322cc40dac3cf13b103361e4842508a6260c21a806b02f2133c1cc89cf036a27bc1e789d904e603341d541b587ca097425d81b513b212941b682eb1519114e04a8c94880f09c4203425384a6058c5424451904a20ac0ff8708889b0b4c3e6443f836e333a216c3cd1125074e21c81d288570f346944425879210661e689f0880b0f243b643ff812a0e261e68a3680bf00b402f83a883eb05e42a881f4815b00e41cb80ad02d215d452c8145146a06e44ef431387921092177c43507110b7e1e48a02848b096427f8ba2838f10ac003411787be0ffa086c1b7071502561e785431942071c04a4097879e329204acb491786043404a809705be1ee2086c095012e10445a48bc305a201cc13a87a713220b844da810d080e1d1a086c169166a091204bc3cf012a2d245e18ccb021a16ac1c182e900e6009c0348096821b150c3df4095879e071c04a82df169102565a485ab05d201cc1c18117012a0bbc21f88cf0042043406383cd08a223940aac40500f1025e0bc803916aa337404b4117889a02560e383cf012a007c5a482e105a201cc13a8543018e101c08b8065189e0bfc38041178f46162c3a1410d80ca0d5c0bc80970aa2045c0868154812b02545a483830b560ba41898073003e150c3db8097022e0422189c54313190256039809504ea16ac5a4838305d20c4c20c83a917e6058403282ff1a6510661688109022e2fcc20c409780d2025a20cc02702c2019404b8777070f0c940db8aca812f00e40bc8096862702545a482d106262fcc01387a30e86018c1c3899e862709d41d483130ee62b540a287a88627009c184803900c60d5c158853d064a01fc2164095803e0c4c03984190b560ba45f9874d0f6200cc0a180a902f215c4285809488332fcc4be431380e609d41d4831317e62722189c31317e61062189c3ed0626332419284531a0a2fba229cbf30f610c4e5a482d1061201fc3d0831316c9114613a854305a62392227c0150e2d11362a188b088870c7c040816a888300743ee443f8a861e1221ec3c9139d07d61e481f513d910b6405842d1019028e0b980a2885b05142ba442b94b206b40ef442782c60bfa212c3cd1499107e0dc83f4883b3014096441b879a289a20cc9db12fa058c4be83a10f61104e0dc8323183d104600f8c4e881b0cfc040418f8452063a205c337010110261998ad0880f00ac00842fd82c20bf2201c273075510061b88a9087ff16341a543f9842212aa1bac02f00d616c20e9c37503a50fde0ee80370bb50ed613883c107690fd6019856687e7058417f43f194fa2bea1eec1b7034d0f6e05f81ee840b0ee40308b1e83c70d54075847503c61242066c0cd06da3272050c3230409002e00580a0845b002c11641ef801607ba112c00b04490eee00586a681c3002c070424b8016092a1dcc00b1a350ede0058ada876b002c56643b380162aaa1d8c00b17b10eae0058b588753002c56b43a580162d6a1d1c00b1675))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc47a41e780422e9207cc92f076224b2076c3cd121903a60b38468813f10c41dd825912d101f601081fc809f046c037839f01d203b407c804f03ce097c04f405980b20d44572807c80b301f465980588447019448a42078a86263a0dec02105d502e614f889e8147081c0db822280b3028c65e805901460f3465e40a3814610b405180b9063201f42a183a300260a02051c0b901760c6403e85a50a860bd40de83a300de028c4bb897b12b6086403682250e7600c42ab88a8844b08943fe82371151028e0ee8d0300da0f14009896f0606086402880a3154d0a060a0821905010c0e4b7895506061cd205cc31900fa02ec05c806f062e0844216807d0746004c2a1828197aa01b41c4418f8042063a05cc07d160e169415381bd00de0e8c588831700260c7c108828112ee02e42bf851f14ea22a2140cb050abe15f41408b08863310ac698431787022c441c8810a8173250403e83a300262c4405c831f12b60b5c14143138042115a181c03116390bae16b8a67069501f62a1807c848f0ef411e407d80fa0bac1238d2e85d701f41e283cd12a90b3e21b823c853f06dc3f9426f8042007c4684255913e009c49b423180320cc2111c1bb114d081e3eb81b90ff502fe00f889a816f088c39d407d848e01f405b8351169602fc1188c4680fb02dc03e8123017d07ae3a08019115d03ce36d80f28363081c42f4141879a349a04ec09d12e503ce592889a8193005439340b781e602fc05b801301920cba079c0f3017e050400f88da828302fc00f83c511a903ce01080be81bf0ba41538a60817f02fc06f807f1662059a05fc247017e302406f40bf81be0f2413980bf08660eec06f81b100d600e41e68a4b059e284a05fc0f307b602fa079c0f3084a037a079c0df01e601f4605814102cf0f346844141862606e40358039079a0f241c58a1281e7037c604842d00d6333c1e683c9120206e452640bf817e037c079843706de11541e48895111e2244429820910e903ce60580bf01be10b46128abd054e0ba403e83cd0792292c50982d501e502fe12a8437069e09cc05f823d02820734678414184aa10dc1a780df02822ff41e489831192059c18c414184aa037c0a0803d07921ea458e87ce828301ac21b803d0bb60f2413780bf03d6050445b8b1d120509be0358437007a09bc16789b91a6a23f2137ca0f11aa284450a82091325095606f82551816016468683c90abe24045bc8a4c84ab0f3406f42038f3e00dc43741d38ca20b645c0809116550746174809c81e72e6c13f40df81be2cc460581d301be03cc10180df03a603cc12a81d10362248a0e8c06b08720f144a081d107821cec0f5826f04d5095606f81d301e632ec03583c512ee25040dc826b0e762f0c1ae40f3914624ac4b6893b01e606c44b540f380d603ca0e9cc0b04aa074c101c3c51151074e0e9825501be2c041a8820300d610e413982cf04b30f14120897283a7095406f8b0106a2074c101c0370405074e0358007078a25dc12c81d30ff9095603580df0872228c495896d04aa2cf44338037059e09744b4425580d625ac079c1b907ee2cf443340df848e037c12a82eb11521e74498806b06e625dc07981b9128209ac5a5873a81e703cc454425581be080c12a80df053e0f144bd88a912821e74498806b006e34342e781b112ee12bc0dc844507ae297214fc25501be0b541e28b3f0f39095606f820304aa037c14f82eb115225043ce8931077e343429e81b103fe25dc130873a85d70f1406f425581be080c06f8273053e0bac12a8433077509561e288a912ee1e743fe806b04a90bae17580df075e0f143ce806b006e063a175c3e301be100c2198cbb078a22a44bb879d037201ac01b8d0d04d6296452e85cf0e7605741eb820519f2111214fc3c512e5091601082448517008418e425983820f82045c2d9011508be010825883bf007c63041d1878210220e2c3cf0835048e010830281c300840ef405585ae015203ec35100fa0a9206fc0df123101f61a8831700f9037e06f8351125601b4451896f043203cc49d8b0301c225aa079cc2502462af206fc92b01be01b414887811156212436f86dd043200dc5aa8a89163a05ec0ba85510abe07440ee8159035208bc1e8856881c305840dc8bce81bf24ac036827710ce1e5c4b780371a16086458e85510abe07740ac8a7512da058c4b583b112d103260898b8681770ddc145407d86ee01f205bc32d068d01fe00f83c9017602544d580bb0792038403f8041007a26cc4cf8b3d10e901fe1e780bb07920a7c03f80b701be09dc1c08b1101e608940648875137607143a440b781760f2414f807f01be10e40378381133e202c5bb8067016d037e05d83c901c226ca05dc3cf01be0f2404a8a1d01c228bc21c80bb0711037e1e780df00fe01bc1e480e103a60cd419540df87920a7c070807f01be0bac0dac27703690bae151883881bf01b41e4833301be00f41e6841881bf0a7c1e4806d0666038403f806f00da124c54480070a7a157c2808a5f087e02dc3ea8b79030e0bac0028450816f13a428e80070a222c4418f8b01068606dc05b80c301be106221fcb0106860f3420c81d917aa177c1088285108510664418b3111250cce1e4829f01c2223421f8838853f0f3c1e480e113d227641238418836b0e041b18b1081c30f3c1e4801f01c2) (ReplayFast.packedGroup 6 0x1440b082d7064a13f4075825f030603e2058c09900da016c027804312461ba4373878d113205840d282d70b4214f42a8854d04a205640f9817502f6089c10985690aca086c1b883d903790266027890e80b7013c02c8928809f00140278ccd009e016c0158005013209cc008806f08221f1a04fc01f04c50266027800519cd013e002889f00b60014027809903fe0f043f9813d12b10266002805b013e00ac15b827302a208b41cf806103fe02643c9816110c6256401b868880b7001402d8ccd000a016c05c80b101b60f240138831036e0e6c16d40db882209cc014839f0f8d02e60028ce700b502c600282df00b70014139805b013e03dc073893704aa227c4ad816101622564217823d017209cc4ae83b10432255c2c0833d035a036a05cc7f301720c9461440f7813e016c002826f126e227c11181610162256464d82dd070e1fcc014814d038e1e4c19e8113006e03dc43140e7800a340a058c2171865027e0028914811b0c94613405b800a013e02c8952800b013c002802b056e09cc02d808d17ba0e7c04f8c0b082203a2046c05b009e001401582b7016201b42d282a10dda0ba41a18b9f173a02341b683c901ce0a241c98079120610443e740e7871e0cec03c88450546240a058c05b009e001404fc02b056e09cc15086ed05d20d0c0088061173e0f2415f807f137d016e00282b700b2016c5ee831480b70014027805903fa016c03681ff19ee0efc0ec834d15de0f2407f405b809e0164665404f800a00ac15b809f009e101c0738bdd03fe0d141df84890392028c0b780e902c2007c36386d50b0a11741ea896c809f001415b85a5009e027c036800500560adc13981ff0dda0a841d683af07820d0c1748011173a2e7c1b6812f00b62d14058826d01f504be015833b0512075c06d86ab035a080c63488aa822f1944483409f809e001401582b704e6019c69881ff17ba1bb415083c1077e0d0c1748011173e01bc44b878b10b6247448d801f006e04f40c3408d856e0164570404f800a07fc15b805907820efc15082e90449001608b809f011a0014097802105ae0ac41e4814b00da09cc481878704322db45ea834310a63354027414b9516240a097c005011a027c08b83c9025e01fc036878700de052a097c2d7004201fc03683a102ca23f412e818a822f027c02c808d000a00841e488f5021b0b5c0368b0f04a204bc0d240ad8042045a04fc09f011a02b400281df03e20ee40d7810d036507c61e4806100de07c407587ae83e3077c01c88b7151e043454381f105ae08120f8c81106e20d2a066c02119fd027e04f8059136502b6002809f00fe22da046c005011a03341e481f1015a11320f8c27300520e7c46a84110f75033604f8992815b311c05688d500ce285406683711716335417487bb00722a42056c0591415027e1e48004811b00141e4807f11a90016002808d03e2027c13981f7015a01b401082d701d62c7c13e831f064a1ffc014839f022603dc10141f780b202b44b3821900b20b5c010806d161e05640b088a0813f07dc04f820b00da03ac4b7420b80da03ac5b3409f84160b5c036827304fa0c8c4b68127013e25aa105c20b05ae01b413e83251981082e1398029073e0b5c010806d163e03a41408c0a83ef01644af805912c907c604680051a6207c4033827305a603ac49041f180b2245a046c00504e601dc169808d0fde244402c893904e607c44a1821903ee24f41d8893f01e231020fbc9431876226a046c91104e60b4c014806d00b224e40f889430432299449e81130ab62954543808c83670b5c03380eb04fa0c943f441af80ce03ac408418b95fe23fa0a5c2d70772335c3f1412980ce03ae1b882d7037a2c9c5b6408d8bca0744163407582c20562002c259000a116c03a80eb05b204a4046814d0fae019c66b408d829601b413e83230119052e0a6806719ae1faa094c2d9113601bc0a68067003e05a43f781b7025a14f429d850514c629cc04482c50352043c1b6848c81d701d40a680670296016444d8c3f0fde06e448881610232082c0e6828f03e101d622d80eb00ce0b6403a827d064602340108b0f112e019c0b281590422086414288aa811b0a4401385a1161e14f42dd808d123205a42ba83d307f502360b1854d02b229a409483fb0366086425a83d307a217b203ac0670f1e226c16c8911003e001c42f8b8b05d201d4328847f011a07da075c0eb04e6008416b8067075a052c102827d063e0c8c6558037022603dc43583a510d103ae13983ad0f1e24f461f83a5113624440dc811918d2073401b80eb10bd001e01b8c811a1a001c2c685510a02074a06dc02901b5001612c8005029a01dc033814b05b209f41928cee82970b5c13e8323064a315a002c259000a11a414f82d9004e010c0338ca904fa2c3c29e85bb064605a42ba854d02520fec0d981af03160f4c48c814b02b2151410c85cc853f25044888127010e250a002c06700ee008416b8b1f04fa0c8c65580051a4a0a0603382d700422c3c69881a502c209441ec808d0b4d096602c827304b20a04037814d0022004c49c87f511420b5c03381b70b4214f40968161122d0a0602c88a100b2019c49c8795004e0b5c58f80370846219212fc05915ce0d6c152425980b20c5211bc139026e2a9a112c8a112c625840dc81690ca2007c3da41fd8792)) (q (ReplayFast.packedGroup 6 0x1f5c453832718fe09a42c8859905d2297c058809b0542226c0fc8b7281631c540978cf2800f02c4616804f113a001c07d8897113a0af4088889b00be03cc38a802f173215fc12e88a50a42228a088c273078210341698244800f013c616889d01f6013c616889d112e229c034800711360c8c07eccfd1135001e02782bd185a227402f8715002a013c616889d112e02c4034827301d20b4c17781e3114a001c42440bd85de03a2058c04f185a227405e80fb1156225c03486dd057a0dc407e889900be08640798715005e02c42748b4116aa0f7c58e855f0bd229f42c681a9093a2ae408882c481fb0dc421d8897078215ac19f889905a208641628b6d0b1229cc2f38cdf155e127c2328cea817b013c616889d017a03ee2a1889e817b013c4558371057a229c44b8069185a227444c805f04321c5405e802f002a13a2064c3bf0419013e6168ca10a8633342a18099009e032412e839701f60e5c09140fb8a860264123803907be15fc07d88af117222dc290871681f700e40bc80fb06da2d5410884ab02cd03ee01c838507be2a3c2a8858d09c6071c16240c98192150c66640c98192150c1238099065e00e456182b881db0f040ff40c9809e03b42a180990416113c09180c904320f342a983c1067e0dc407d8d130a9d03b62a18247009e00e407e81170b620dc407641178a860264123827300720ec41c283df151e045c2a8858d09c60ba412a8b8b02d60b141b888bf120e07f442c416b838e0b5c45740fd8a86013c12380390ad60b441ef858d058a0f2411240cf8ad60cfc0168273085e0ed41d8816f02260e4c06780d1178a070c07e83551716105c20784150346079423d404f985a3284027825f009e025404c806b04b200e4091816b04ce08bc1e6890882d7013c04a809904b2048c0358039013a0e141e4855104a208442a988af02d62ab2128c4ab06da094212fc09519990966027809501320f240b38721116e0bbc0f4816511f9013e61683c9009e237a128c8d500fa23fa117c2d7186d013e12882bd0792331448188b7009e08bc54541c785ae071a106c2e50419095638b81d30e4509461e488eb0a8608761e4821c848f01a403588b2848b225c11ec8a9024e229204ec059013908c64288059109908be00a8720844b240c1b888ea83d7009c0f5421b82c62f3a109c43904260c6a08bca8f150e0af42008116842f26c41d889ae84270e3c03c420f87d608f2105c0150e31076e38b801b115d06960ed82d9095e14142dd81a4840b086405b41af80c6007c0d7420380e60ee2026c02f00c601320fec069002a001a0fbc021005e0de20f8c1b914b1077e1708b4883af06e463441c783a6235a054c383169201cc1ca810a809b02a402640df85aa037a0d9c543013106be01784df045d03d600f80f482370b5c07041078236041a0d5c2770866091a0d2c16307f9066e09388e483170f2c4e24187843205d20c1c981008a26a20a0c141118d05ee16e806515f905d60db80b780ca02da0b6c53d0ae1043613a810c80eb019403a414d806600f4386414b864e30c20a0c04511d104f63eb83251135029601980311091002e00580a4825f0b243eb40e386fe038a08bc11711e50426038827706fe046c084836306b104b60128c10821b0f9c1d240ff86a6083a07dc0150e4903de1f8834881d7019463640b980e6101a04ecc2d1905002e5a18ae6800b02740058045000a01b4694400580fe001400c803307922b0c5274005800a101204ec3cd001703dc005896d0172011404e80fb0f39027607b800b0172011417a8ae5123e0d0c03680eb12ee0e5c4bd837104322d345b6859316f629542f2809c81d72b941a1896d029209cc15780eb19dd03ee00c806b06ea09ac1b881b912f60e5c4bb40f78016001439d400b801601141e2896f010e34c205bc1610ab9002e07d81b7078a02dc00c80b9008a09cc1f480f7064e15b407c819b0016302a07dc3c5016e02e413987f707d200b407b8d3101f60e7c60540fb837200bc63440f980d600bc05885db15da173c0b640f7873a25aa075c02d073d02e605c804501d604a403f814081d702e41e6807f008a00141188759143600cc1b885b100da2662073c06701d61d2a06fc02700d62cda06dc371005e16c205cc059016e01dc698816105ae06ac2c5817318160bd457280a506b502de00280b6816300bc685405185ae0912024c05117b9011602c8045198601644508045808a02e40028049066a02c2024c059009205840028733003201b406d802f00621e54432806f045a1fd40db812d0a7229540ac821102e1036e0b08a8f14b20b6c52a81b90fea05644b18219081a259a024c16100b20014399801900da258416c8bf10f2a01bc024803110ca08b408d80df036e17c42c0853d042214145968106809301644b080050e660a6c4af40458172036c19a801900da016449c82d702c2069458f8049008a169a06fc7f5084e20ea06dc00500b21ccc3aa8301021902e602c8d008163016417d873281330264027805f19290266027892700bf013c0088c990792232402dc01f0561014606f8b8a8023014401582b7009e0164139801100de24a444c890f0f1a007c0ff82a107820efc174892f125a04f432887ed0b1a017c640885c80a3016c0278273013201b4058806f077200442d282f512461ba437388990fda) (q (ReplayFast.packedGroup 6 0x8b60dc82fc82af026411640ab8476254a00dc1650036323c141857909c6295459585bf02ae03ac0558bb5049e2a5211dc95500b20f1c4a2422d98e62512069c78d045a034c3c7820b0f262fac13982c9000e0ec4002422d8f32034c3c7820b0f260b543cb8007078e05a43c88acf01321bfa069c007045a1e6411d879f01a61dc43c68c3b0f1508b6116837b181508ee1cb822d81a60ad43b882b10f2a0c9c105879305962faa069cbeb0f1a1e5c069877b045a01846058bdd17160adc17486ff04161e4c13782b50ad60b4400382c30292160c2cb878a81a71e34069826f0475034e3cb82b5000e034c11dc20b0f25034e11d86ff0032034c3c58ced0b720b3c3cc840d0f3d0b3e1588795053a2b0a137c43b05921e3c02f86ff05621e543cb82cb064e302c3b8800704c214f4531826f0ef6019c552426f97160ba4064826e8597017c3c686ff0f2e0ac43ca8c0b000e06e4130853d0a7629fc2778ab90892065c3cf42c9856a0ac4128879485832bac2a18790856b1f2c1e4879a815b019c0564203840604ca107c277041d0ac602c8be8855f01fc00342a5802e0bb2078c31f010203c2151c947174e2532150c06919da2452143c0630f5909760118366846f00844a1412580fe025445983cf0249078e03f821c824b01fc0038493057a080402c80990e2e00cc09283e9046e013c1ce81e30fb108de45c82bd013222bc0ed82d500ce2c7a092c07f057a026438b80330222001c02c825d0b4a2b9409288bb054e0d0c457844303b6321c186850905820f7a092c07f04ba22ec02782ef0fb222f409288b68447150c019822301321c9a111c2370a86026411142378066150c04c8765046e1d4466a8004850b1d6c027870a84d3237c03f8a28840322c403f89a6826f1fdc4aa8797026e1cd20c9c03b173105ae43082a110b62184433884900221c3c0a48019000a01b40c9886902d60c2c43781b184220a120c9c86100fa219c42480110e1e052400282ef10de086414380c90fa101f642f8861109206cc387807d10de064c434854310c60b5442d8163159e219a03ec85f10c2016443282010a86218c03e800510d60ec4434885b033308645b7419383660164432870f04ba21ac19181b9183e219a0b5c85b10c2219c02c88650432150c431809900da01f4387816b032621220b5c16b0fa2008c424416b83620054134407d90c205ac430806700fa0efc424819910d105ae0d8885f1a2201b442d407d86e205ac03e885e82d7019c0ff870f054621a416c8b6d02d60d0c572829c85470dc442e80c910b61f4410c832718810a862a18862853f251c14dc3c712bd00de01d803710c10a3e02c804512a50a2618f832304d90a0621b831a84fb019c0de8299015909be328879884db2534040895084d321ac11d870e83db018c0f6426785ba2ef2099ccc500ca04ca09bc029076d04ce04f8133026e05842cd426387d60b2a08dc06d02c201d408d854a84bf06b404542138702084a12cc01315120f7c54785510b1a138c004425587920f3c441417f80da05fa128c32300ce33f2123c1bb06520a0c5d3857f06da145c27641e387922b940f189b313760d0c2d18874848b2c6412287528083010401c87c2848b2c6400b8822846f00cc01e8712845f0194117400b85e6002a117c067131d0746544855107be17ac10c837103a21002053c05915ca0ffc1ad400980122e0416c865102e6029c59540e181d601940b282dd01c108961f58277059d07be02c888703de2212111c03900661c0a0c1c18312f9080e0368219046e08640368b1d026a2d52066c067019907a616b806706e20084538417b804205ea070c0e10a95040e01082d702061de20f2c2030131070e2a18a00834b0c8c1be405d80de01720d1c4cf05ee10820cec0650445013e027807f04e2001c10e816705de065416940af808200f43be404f8192013c05781c6809f02bc1e483cf14460f3c1e4804f015e073c0e281c313b20fac10483b51449033e0dc8204809f02bc0e380af019e0f241e78453009e1f02067c0af039e0f241e78a1d144606743ae40af8a86026405781110792068c4dc89bf03ca1d22057c2250132073c1e480af07e61da2057c3c9044a0264016827102c606942b58395073e07a4057833f029e00b406881ad0006033c212422580c208b20d2c099005a09c41cf816303d208940d289de844b058c10482ff0ed506964f7874f034a1eca0f4c76f03d21f3a0ccc371095e0b640b481988447019c03187a4841b0f3c470420b8a862faa0fec21901d50796019816a83c70f341e48cd51379073e1ab8006838f0f3c65841c3879e119a0d1c3c90a8626aa0c1c54312fd05ae00a824282830e242a181c4825f150c51741178032144a088c059030503f60338312809b005402640fb80b2050207cc067044502fe01080be81c7007c2204011857a0042058c07301c5017e15e805e813700840e7404f8822001e601809d056a30b40278007013602c444e8543113e04f403580fc81631f5c00e889d0a86227c44b87d707d20e74453832700d6226404c81bb0e2a02c401785990bb60c3c0e6834301f22a6c454409b809e30b444e80070136225a06dc0990e29026e2a1889f11560dc43eb809b01b6226c5e08599013202c206dc8ab0a86227c03580ed0e2a04bc06d409b8a86227c455837100d6) (ReplayFast.packedGroup 6 0x26408d873c83330b5c03380210afa298c54481e7052a0b0a0b8c05d002a01b4015896f0e7a058400f81490b6e139c29e8211154a05c44374081861209e411b80a10101063e033825882ef07ac0ed415d804208820a2c059038503161cb80c4820f082c60340018002051201cc3cf02b900de01c803680df01bc083411780020e6a040c9510102259a035c15b002a01ac0b0811712dd056e2a181a682b3141c162411b915609e402c896704e625bc0d780d3078a25ec2a18cd507620054490886f023625d20aac3270465054e1e7829a829f008c1498ac2828f05ac42e412b879e31ea093c031054903b62a1801481b70af406d40df87de0af404c80050db603b403682d902c605bc173814f0d7e051c0cc8b0f033e037c39e826502b103b615e80990db6049c48882d500ce037e002829101be2c7c069803101d9049e15e80990e51047602c8045125101f608e801900da049c03e892a824f016466a8b8b125a24a406982e9005e100403b893280fb21740a4806d00f904760b1804300da24ac08e811719aa034a08ec85d0e5616e4495411b80da0af408d893b113616e404c872c823701b416a811b000e22ac6458b6c823701b408d8371033d046e16a806d057a25bc65c807981321cf2006c951001a254403382d70042252c08d82c506da244c0b280790b7616f428284f103a602240758791021e084459c40799226019c16b82c506da15bc2568079024e253a08dc58314be079c29b894b12920f642ba889c817b228402c889c8103150c128801480ef020403b8153013202f415d85a480ef020402c8273052202f4157807701a624a4491892b048206cc2a180110e560054191806b03ed020604081e3001b0034492408183c630e40f1808116920e0c0ae81550765020600a8067017a02fc03b811b02560204008811d01420f1c0bb895e823b24440dc8067045a02dc29e85390422298c52a811d02b5020603b80bd187a020418f84bb00ee0b5c5b280fd0af20db452a83cb1796084403a8079123d04ae5f08076823702f405f8077077a00441d78067187a02841e3815d04fa257c1b680ff031e00fc4334077817a0f94006827300ee0e9405f801103f207940ef8015051e019c08d8251113606e403381a501a633540b580310256040449d411b8e5a0c8c08d41a580ce09ac01781a5127507e6006827300ee0f9402c83a5017a03c41a081c90146150c00a8099051e019c0a78cfd028e1b020efc543001901de0068543001a02f41398241002a004403b805904a20c5208dccfd0e59020e00280e8801b227405e8935001a251c1718b11002a0c7c489841d037205d42058010801b02f449a8493001a00545a4891305a205841448275159606e41208010801b244c05e893507ca124c0ef801104da020c1de8431063e1fc407e841d06da06b45e58211001a046a0efc0bd126a06e4191841c817b08541778cbd017a08540ef801503f20bbc0028d2a842b0bbc03f816683f30f3c177815c83db09c4229839f005a1c1a0adc3cb03ea2502049c325004a0c240fc801105460db41b8828312a215e452a8a870126034c03781ed1249024e0358ac718fa024c489815b042212ac69541f9924a10ec012889d15e62544489808302a107b6012824683c309e40fc81e10fa20b5415e80670fee32e404c870683c31f5c16a87ed000a01243f5419f85aa2a7c593819e839b228c1e3889c835301640d3cc2f12a105d63f881b7124905b601180190e0d05761e383cb12d9055e099892481df0e341c9845881af31e44a540ab9a62005416b80d704e610bc1dd889712320b5c0558acf03661ca206bc011064634c42a1801515420dc41b68921095601e410884ad121e087c44b40c1835207840d34083836e02dc03680d710c206dc0118011042208644a8826d17960c7c1b68ac10622164c2c8859914aa2a1c288851f07560b1c06083dd02ba03bc0e682490106024c06940d7836e008c0088175042208644a8826d17960c7c1b68ac1062216442cc85110a3e035a0a8c06d129622740938023036e17c44a7821b04a614f4108817314c607d2076ccd502d501464b48067125a08541e3894b00be1cdc0a4805101da034c135804d037206dc153801102a21fe2076ccd510d2246c03ecaa502d901464a5893d00a2096c0698cd500f900464538cbf01da24fc00887390032055c00a8c4d129a2474036896b056607b416b8afc83db00bc01880d319aa21aa076c23b03da0e640088739003224740368c4d129a01644b180ed12f22b0c017803101a621ac66a8cbe81db10d40764011802208ee0ab801483db31344a681ed03661ce20f6cc4d129a24742a1801500da25c40b1896b0b72045c43580d3078a33544bb40ed800a24ba008c01101d903d614c83de80c7018c07a41578a8603b6626894c8157058462a40158156227c4aa83c7128a026439883c512b6249c00a895904c206e429e81ed01a6335443180f9025500560768015126d03b644f8955124e055c398841312b20f1c1e2894512b609cc07688630762255c48a80650b7103b6076832312b225540ab8731029209cc1e2895b076233544ab82cd01a503b64aa81570e620acc5d7834315ca034c15081f6802b24540b080f901da1cc400a81490b6e139c29e8211154a218c11d817101a508ee07681ed0e6103b663980ed1289)))) (q (q (ReplayFast.packedGroup 6 0x1ccc000804f016a006c18a803d1142150c00a804500f900f6000829e80470dc44df401b8002202402789168003006c1e7800100b22fac0118059038e006a011c01b013a008c0b180e30741008e000801b055e027405780590082008c51589a10f8604cc0bc806904322d5412e8021105a013c4fe4023879e006e04e801f013a016401e80550176004401f891302c6249401185870412006a01fcc85013a02ec008800101a600ec034805502c630e40f8809c80370d4c5fb807880030164023801b16fa011c1e780af00b2011c063801b040201fc000816f007e263405d804f1346201425781c100a6072436b403f80b2006c4be80590036000416e804701c6008c0c880b9133a041411f401b807e011c02c801b010202ec02780b30266045c634401b807e0004023807f0266016400d8175011e016c50f408f808e04cc0848022810300fc023813300460164084809f079e07544fc403f811e011c09980230002016404880650102233c01088e705ba025446e8105007d024602381330432023c000805900ca05945a383cf026a04e4467802116a9023e02381330002016405d804f011e0864032816501661572047c047010201644738095042600fa040c3cf008d000602380af00b208340238059015e057c02380af026602ec04081b900010206099807f02ea2942000c133000231a2023c0af008e06fc02c81cd011e01e40da8080811f02ec00880590412015e61c815680ab02bc023c05901ad00fe0578059116223840cd88dc803700fc04783c700360ca402a8b81008e03aa02ac16500ca0b7401085510a9614142da8b2b011204841fd8bb509622d3a023c03f00ca0b740108091049e023c00d8329078e0f3c01f816500ca0b740108b2b0112061411585c70a4e14b42aa84f70a5205f45da8235008e0a2a00dc3c7079e00fc0b2806505ba00841418c8f003615e42bf84e300ae2caa01fc03f06da0f1c13e80d8807f00fc1408d18807f008416e831f050615e4543803f1636019c1e580d5020a015405840d584ee26243d68363004500fe01082dd063e0f2c13b803f06c603fc1438c5b0f5900fe18f80230162035401f8c930f410356541897e811f023c05d80d5135e03941e5822513890356047802105ba035418f82830af22a1c05d80fd04ee2c6c609836310f2015601f805481ab023c16e802101ea09fc2bc8a87020603541b681bd078e0362081c0fd0502062a07ec36d06fe0d2c4d740f5855a023c05d89ba81b30dfc4d5408f85ba00840328165011e0c1404484e3033d023e03282dd0042023c09085bb0afa306413f408f82ca019416e8021011e2ee42fa825709ee03d413f828b02f615e401d84e301b22caa07acbb90bea14a427b806505ba095c0b2802105520ab4023815d165614142dd842907f5011e0b28065008e15442a586f70b6a03641fd404782ca01945c08047151216ec5da83fa811f059403282dd004203f4595808f05160fec07a85bc81fb019416e80210123138c0d2408f80ca0b7401080fd04fe023c04880ea811f008416e80fd04fe0194047809198321542047c4970932008416e80fd04fe0aac5d48b8104720c1c26c811f0122023c5da85c90b5a064c14b83a681fb063401085790afe29545c080eb03fa093c09983c7176a17042aa819302f9015e0c980568163008c43840af820601640958103015e0164058827b13f502c602c803700b2040c0108c83020606bc0118b91063e03fc1b6807700b203f40b58175143e0f9c058417584320d840988a5282d705840d7805912a20864102813f02ea0cdc00841198e5e080c3af4103985a0f3c03b8079190a0f1c49583e30356033c00840b980b2019468b40af80b20e6421b80368103008c4958023078e06ba01ec059006f07140404023806e02bc05c8023020600dc08c803d013d04660c88006806f040c0118037190a2f8408c82e300f1046601f821906c902f661d8736806f01640818037113a0164489836504320b8c4a8403780b2244c08182bd004609dc1848037006201c40b5872f0752086405e80b782ea02da081c059015e040c44e801f03420164057810302c2005401180bb002206e408c813f02fe07741088951129e0e042554103804600f40ec81a1015e016403280e307be2a242c6857f0abe2abc0d385d716f21f7446e88e7038610e408141a780b2069c03f80bb11c5069e02c80bb1459038e02c802101c6007c0e141a1815e0164095c9130173016465840af815e0f3c011803f017600441e381d71145008e0118c7b079e008e0a3802300b21c444398309066a08c2011c02300b204ac44080b900b2008c0958881034210cc0728059004604ac10788808343008c09580591102220c0d080e507de074a0d0c059004604ac44188810786089466d416b802a068403c4023804631ec1e7802380b20c24439816b046201fc44481a70046080a0d3c0210405008e01181a683a70f1c1e281ee8387016418480bd009e233a0dfc059193d02be1e78c84806f00dc05780d2835f01640d4c15712f905a60b081691359069e3e9804f10f906962bc827f033f0a645474171958601e20adc1e10ff1024e16a809282370b744a54081961a06fa03cc1a900d722ac0d3815b0102034c490806b00f102060ad808102e22482040c94312ce056c00a806701020044617815b12a2) (q (ReplayFast.packedGroup 6 0x47400a40178a86003e00080050016000c3f88947122624d40128325001e01dc4a58093002a0fb40398bef0a7e17c444e400f801601e444e800b1226086400180b6800b000400d836d002e00540058005128e003c00880030fe20c9c0dd891300e62f444a5815500d62d241688065003a05942ae82110216043c044844b0185006e0008017002a002c0028947001e004400187f1064e06ec4898c7f06722a042c88599095a084410c84a70a3e01ac22385d707da0e0c22e84a9086a253a00bc001001e002c0028913000600443f881bb128e0c9c0c0806b00ee0542002c00f0022002c00180a30a86005404c828f003e001438a80070fae03a466a83270196051a002c0030a86005404c828f003e003c0518011000a05b422d801714b2297454484e90bb6306c114807b0312173c275824d064e111c0a583d703f5005e0008543002a001404c828f001e004400d8729019e00fc03582ef00a1003e0008003001e0f0400587f103fe1c1c3fa87eb0fae00642a18397002a01e4036802d0009003e000800f0016005c011803704e20ec44a58c3b1139005e01183c104e200a41d8854303fe0a3c00b80bd0e29005e2a18015003e005c01640298a86020c00a4027851a2eea011c3c10016244c0ff8729002e0e5c03c80ed0002002c489801f03fe1ca448b8ac3003634c200fc2bd01f1003e1cb806a80170f3c1488c9f003e0f1c1e7800300721fdc0078c3d04e224ac0058011072e0ec403c89691876228a005c3cf078e002c01a801f0046000c3fb892b002e13a42758a890abe0f7c2e883cb01ee0c9c0dd814b01820dac2234023879e0a440328c9e803f00040a9400b879e0f1c148800312321cd43fb803d001e30f422983cf078e246400187f700ca1bd437980d3003a1bdc0058006801f0f3c096806100da01a400a826301a5002e2a8853d0ae20bf403a86f903e6089c1278c668007002c00780030046007c013807f026605d4111809e804f02641e6800701f6009c019814d19aa1c92013c0070b4a0a9c032802104e60404066817b11de23c41d888ec8047002c2a18003001e002c04c8111004e049401180e70e89008e0198023019a22ca011c3cd04e6050c0118029033a169408a82a7042e05a413389ac8053107c17f821702d1008e01981250792008c05640278522060c456873f00fe00cc0f4898a80070004007800b0006245c00f80aa8007002c2a180030016003c01481e50062034c013801505ae00ec3958005009200ba01dc2d7159100c60b08065004e150c00a82d7161e01d4108802f00de2b14087836d02b100be0008015023a0a440a380cd025200c4035872b00ee037c39b4029801e002c00180bf01da0004450827301b6094409480cd05ae004403580a50482012411e401f8a86002a007c003001e248c001800f0016150c00a805f0e5a0034488806d01e6007c49e807700f2021c0e8801b1281007e16c81650b16034c053805d0036063a007c0030016003c103854311a2026419a8752801f000c21e82bd0006002c0068099001e04944cd81770e820dc401982bd045e16c2007c00b057a02641e48003016a048c10188d500fe0cd4142400d800224e44c88133008a0512005c00d043a002c00683c9079e05844cf400b801a0f241e7800313f600341e483cf13b2002c00681c700fe0f3c0078175143d003e006802700fe0f3c03682ff023200a40ea809a801700340078027038e0e841e78275057a021400f8255020e0ea4005401f80fe01c40ba87c4801f000404b800d807a00340018c3d0002000c05f800d185a00dc64f8065014200440078015033209f42a8836d06e201d41fc806a801f0f1c05a82bd021a25a468a82570e6a04dc014803b00c5003644e80011226055c0018935001a00540078211043202a4035400f800624d44898157001a005413a8161004204ec09f81ad0022003c1f383a5006d003e489807502c201944a5811b01c2012c691400d8002244c4a3800d04322eaa001c04f005e003c4898057005e013c0078913161a253c0e78271003e00441e0856b085e0ec41cb894b00f203bc0d68002803f000400f8161019e04fc0d8806a807f0004116853b0372007c0b082d904122fd40cb806a801f06cc007402f805e0f1c148800f0086013c05a8c2d193e25a4032801f007e0bf410d853d0a7229545c081730082015c0008011185a007c1488c9f00ca00e4067806b0dee07b416083e90345010602783971256086403c403f8072013c0d6803f00220f042b5842f01dd00fe0278291193e06e402b402f878e013c138802f185a00e41d8892b03720042017c04f077e0a441388c2d0072327c1698057040a01e2007c00f039d00b6561801b852200bc01880d319aa051a007c04f001e00dc2a18015000a32ec0078037009e150c00a80051255003e00d804f001e246464f87290a86052407c802d005e00c40698cd510b500b60278543002a007c54480410a7a15d4028400f809e00fc007854307d6015c1da81d70021003e000803f00ca007c00d804f002a00b402b8365001e0f7c108821902e616340fa806a805b013c00a8065003e010401680508083013c1778170805b00b4027833b0226072c0688355035a03140458078807f013c016835701a60a745d883550a86005419d80c90226031402880d104be01e200dc001009e) (ReplayFast.packedGroup 4 0xc5ee82a71062006c00785430132000c13c8245036e0c940468ad30abe006200ec01b0a8602641e4801d111606dc1e483690ec100761e480031061006e007854301320f34001871d000e1f7c4788ae519aa33441a1884f0a32076406e401982620f7200bc2f9011a14f2007c543000232da006c001000a0f240068045025d00360068543000a05041e4800311d620c404c81b70ec2050c1b4888b17ba3354153804d020d0036002800d00fe017c1e48003001e1dbc42281b700ce0fd2007c005001a017c1e48003001e1c2400c82031015003e033814f001b0f2445b800300be0cbc1e4820311aa0ae4006827305a6059a006c007077e06540b340058002000c002800f002e01e400d800d12221fbc2a1835f0432005403680271135006e007801d001e03b400b80790036003c0368ce90239007600089170a8602aa00dc00f0006008400d815b01d9006e00780ed0002000c3fa801700f21fac0078273010e01b43fe8d110762004200bc00f0006005c00a801f003601dc0ad401b803600140078017002a01dc00e891b01be225a00ec00f003e006c00b809900ee005400e8c890e6e22941908968803f006c002800f002e005444d80df00ee24f200ec00100360014001800f002e0054078801d127a037c44d401d864a056a00dc00f002e))) (q (ReplayFast.packedGroup 3 0x4f40968af9002d002600c801d0036005444d88a505aa02fc003800b002e01742d282a704fe15e42718a55150e002200ec00f00330afc00283c9001a260a002c01d000a006c00a8019013232f403e872a803b0014487401b8a8600660058017801a06a2007c133001b002c0018005079200344158005001600341e48269001a00140e38187001600346508004801b00141e48003001a005c3f180070006003c02f8b19191a011200bc005001a003c02282f1000a01fc00183c9108a0014006800f0006017c58c82030792000c405400f8036003c2a18099000609e412283cd003220dc3b181b7002d006600e85430792) (q (ReplayFast.packedGroup 2 0x3c003800b039a0064000800900ca00ac38a80130022000c3eb88a1000e03a466a8ae510920d0c093401380020024450800701d209c41e083970762092c45588a5002a005c009802b0e2a090c0528cd50399005e003800b80ba0732004c0030032000400e889b017e006c00a800900ee22ac450806d0fae) (ReplayFast.packedGroup 0 0x6800102660062000c0050032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21227 : (runProg 6 (evenMask 217) (s21227,get4 s21227 0) p21227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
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
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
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
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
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
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h85 h89 h110 h116 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s21227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7227 u85 85) u89 89),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1445 96),Z7741,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2774,Z3990⟩,⟨⟨(R u6 Z265 6),Z7362,(R u6 Z265 6),(R u6 Z265 6)⟩,(R (R Z1736 u33 33) u50 50),Z3075,Z4518⟩,⟨⟨(R u77 Z646 77),(R (R Z7555 u82 82) u116 116),(R u77 Z646 77),(R u77 Z646 77)⟩,(R u48 Z2044 48),Z3372,Z6739⟩,⟨⟨(R u32 Z1203 32),(R (R Z7636 u85 85) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u77 Z2340 77),Z3658,(R (R Z7082 u82 82) u83 83)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z7247 u89 89),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u77 Z1508 77),(R Z7776 u116 116),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u119 (R Z2839 u115 115) 119),Z4142⟩,⟨⟨(R Z348 u67 67),(R (R Z7494 u82 82) u83 83),(R Z348 u67 67),(R Z348 u67 67)⟩,(R (R Z1814 u67 67) u115 115),Z3135,Z4666⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7577 u83 83) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2138,Z3433,(R (R Z6800 u82 82) u116 116)⟩,⟨⟨(R u96 Z1247 96),(R Z7655 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2406 48),Z3735,(R (R Z7107 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7280 u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1557 96),(R Z7821 u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2962,Z4314⟩,⟨⟨(R Z483 u9 9),(R (R Z7512 u82 82) u89 89),(R Z483 u9 9),(R Z483 u9 9)⟩,Z1880,Z3193,Z5345⟩,⟨⟨Z991,(R Z7595 u83 83),Z991,Z991⟩,(R Z2186 u108 108),Z3500,(R Z6819 u85 85)⟩,⟨⟨Z1327,(R Z7679 u85 85),Z1327,Z1327⟩,(R u113 Z2556 113),Z3826,(R Z7139 u116 116)⟩⟩,⟨⟨⟨Z194,(R Z7323 u83 83),Z194,Z194⟩,(R u32 Z1642 32),(R u51 Z3016 51),Z4414⟩,⟨⟨Z544,(R Z7534 u82 82),Z544,Z544⟩,Z1956,Z3318,(R Z6389 u82 82)⟩,⟨⟨(R u6 Z1101 6),(R Z7613 u83 83),(R u6 Z1101 6),(R u6 Z1101 6)⟩,(R u48 Z2249 48),Z3561,(R Z6857 u116 116)⟩,⟨⟨Z1385,(R Z7707 u89 89),Z1385,Z1385⟩,Z2648,Z3866,(R Z7208 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7231 u85 85),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1452 96),Z7747,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2782,Z4030⟩,⟨⟨(R u6 Z272 6),Z7369,(R u6 Z272 6),(R u6 Z272 6)⟩,Z1760,(R (R (R Z3099 u108 108) u116 116) u128 128),Z4570⟩,⟨⟨(R u77 (R Z666 u73 73) 77),(R Z7564 u82 82),(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,Z2083,Z3385,(R Z6758 u116 116)⟩,⟨⟨(R u32 Z1212 32),(R (R Z7641 u85 85) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 (R u110 Z2377 110) 112),Z3666,(R Z7090 u82 82)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7254,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1521 32),(R Z7786 u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R Z2865 u55 55),Z4170⟩,⟨⟨(R u6 Z354 6),(R (R Z7499 u82 82) u83 83),(R u6 Z354 6),(R u6 Z354 6)⟩,Z1819,Z3156,Z4702⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z7581 u83 83) u89 89),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2156,Z3452,(R (R Z6806 u83 83) u85 85)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7660 u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2465 48),Z3760,(R (R Z7112 u85 85) u116 116)⟩⟩,⟨⟨⟨Z151,(R (R Z7307 u82 82) u83 83),Z151,Z151⟩,⟨(R u96 Z1561 96),(R Z7834 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2971 u50 50) u57 57),Z4330⟩,⟨⟨Z503,(R (R (R Z7516 u82 82) u89 89) u116 116),Z503,Z503⟩,Z1918,(R Z3206 u128 128),Z5434⟩,⟨⟨Z1005,(R (R Z7599 u83 83) u116 116),Z1005,Z1005⟩,Z2204,Z3512,(R (R Z6823 u85 85) u116 116)⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R Z7688 u89 89),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u51 (R u49 Z2579 49) 51),Z3831,(R Z7158 u116 116)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7327 u83 83),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u96 Z1648 96),(R Z3022 u57 57),Z4446⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z7539 u82 82),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1977,Z3323,(R (R Z6407 u83 83) u89 89)⟩,⟨⟨(R u6 Z1114 6),(R (R Z7618 u83 83) u116 116),(R u6 Z1114 6),(R u6 Z1114 6)⟩,(R u48 Z2259 48),Z3614,(R Z6869 u116 116)⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R (R Z7712 u89 89) u116 116),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u119 (R u113 Z2718 113) 119),Z3871,(R Z7214 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R Z7237 u85 85),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1466,(R Z7756 u116 116),Z1466,Z1466⟩,(R u119 Z2821 119),Z4070⟩,⟨⟨Z310,(R Z7385 u116 116),Z310,Z310⟩,Z1765,(R (R (R Z3104 u108 108) u116 116) u128 128),Z4602⟩,⟨⟨(R (R Z694 u13 13) u46 46),(R (R Z7568 u83 83) u85 85),(R (R Z694 u13 13) u46 46),(R (R Z694 u13 13) u46 46)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3412,Z6770⟩,⟨⟨(R u96 Z1232 96),(R Z7645 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 (R u110 Z2387 110) 112),Z3697,(R Z7098 u83 83)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7266 u116 116),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1532 32),Z7798,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2924 113),Z4202⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),(R (R Z7503 u82 82) u85 85),(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,Z1831,Z3176,Z4730⟩,⟨⟨(R u51 Z945 51),(R (R Z7586 u83 83) u89 89),(R u51 Z945 51),(R u51 Z945 51)⟩,(R u110 Z2169 110),Z3458,(R Z6810 u83 83)⟩,⟨⟨Z1310,(R Z7665 u85 85),Z1310,Z1310⟩,(R u113 Z2509 113),Z3764,(R Z7119 u89 89)⟩⟩,⟨⟨⟨Z180,(R Z7313 u82 82),Z180,Z180⟩,⟨(R u32 Z1575 32),Z7847,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2991,Z4346⟩,⟨⟨(R Z510 u73 73),(R Z7523 u82 82),(R Z510 u73 73),(R Z510 u73 73)⟩,Z1924,Z3250,Z5438⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z7604 u83 83),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,Z2230,Z3524,(R Z6838 u89 89)⟩,⟨⟨Z1363,(R Z7692 u89 89),Z1363,Z1363⟩,(R (R u51 Z2600 51) u55 55),Z3849,(R Z7175 u83 83)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7332 u85 85) u89 89),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u113 (R u65 Z1695 65) 113),Z3035,Z4462⟩,⟨⟨Z567,(R Z7544 u82 82),Z567,Z567⟩,Z2016,Z3328,(R Z6421 u83 83)⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R Z7624 u83 83),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,Z2312,Z3618,(R Z7040 u83 83)⟩,⟨⟨(R u32 Z1420 32),(R (R Z7721 u89 89) u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2748,Z3875,(R Z7218 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7241 u89 89),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1484,Z7762,Z1484,Z1484⟩,(R u119 Z2833 119),Z4126⟩,⟨⟨Z330,(R (R (R Z7490 u82 82) u83 83) u89 89),Z330,Z330⟩,(R u51 Z1775 51),Z3115,Z4618⟩,⟨⟨(R Z748 u13 13),(R (R (R Z7572 u83 83) u85 85) u116 116),(R Z748 u13 13),(R Z748 u13 13)⟩,(R Z2133 u73 73),Z3420,(R (R Z6795 u82 82) u89 89)⟩,⟨⟨(R u96 Z1241 96),(R Z7650 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u110 Z2399 110),Z3706,(R Z7102 u83 83)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7272 u116 116),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1546 96),Z7809,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2936 113),Z4262⟩,⟨⟨Z472,(R (R Z7507 u82 82) u85 85),Z472,Z472⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z3184 u46 46),Z5089⟩,⟨⟨(R u51 Z956 51),(R Z7590 u83 83),(R u51 Z956 51),(R u51 Z956 51)⟩,(R u110 Z2179 110),Z3491,(R Z6815 u83 83)⟩,⟨⟨Z1316,(R (R Z7673 u85 85) u116 116),Z1316,Z1316⟩,(R u113 Z2519 113),Z3814,Z7130⟩⟩,⟨⟨⟨Z187,(R Z7319 u82 82),Z187,Z187⟩,(R u96 Z1600 96),Z2997,Z4362⟩,⟨⟨Z532,(R Z7528 u82 82),Z532,Z532⟩,(R u6 Z1934 6),(R u48 (R u32 Z3280 32) 48),Z5442⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z7609 u83 83),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,(R (R Z2237 u108 108) u111 111),Z3555,Z6846⟩,⟨⟨Z1374,(R (R Z7699 u89 89) u116 116),Z1374,Z1374⟩,(R u51 Z2638 51),Z3860,(R (R Z7203 u82 82) u85 85)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z7340 u85 85),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1712,(R Z3049 u115 115),Z4490⟩,⟨⟨Z599,(R Z7549 u82 82),Z599,Z599⟩,(R u48 Z2032 48),Z3337,(R (R Z6469 u85 85) u116 116)⟩,⟨⟨Z1160,(R Z7631 u83 83),Z1160,Z1160⟩,(R u110 (R u77 Z2330 77) 110),Z3635,Z7050⟩,⟨⟨(R u32 Z1430 32),Z7733,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R (R Z2756 u50 50) u53 53),Z3879,(R Z7222 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7228 u85 85),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1446 96),(R Z7742 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2776,Z3998⟩,⟨⟨(R u6 Z267 6),(R Z7364 u116 116),(R u6 Z267 6),(R u6 Z267 6)⟩,(R (R Z1737 u33 33) u50 50),Z3077,Z4534⟩,⟨⟨(R u77 Z647 77),(R (R Z7556 u82 82) u116 116),(R u77 Z647 77),(R u77 Z647 77)⟩,(R u48 Z2047 48),Z3375,Z6747⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z7637 u85 85) u89 89) u116 116),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u77 Z2341 77),Z3661,(R (R Z7083 u82 82) u85 85)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7249,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7782 u116 116),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2840,Z4146⟩,⟨⟨(R Z349 u67 67),(R (R (R Z7495 u82 82) u83 83) u116 116),(R Z349 u67 67),(R Z349 u67 67)⟩,(R (R Z1815 u67 67) u115 115),Z3152,Z4686⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7578 u83 83) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2144,Z3434,(R Z6801 u82 82)⟩,⟨⟨Z1250,(R Z7657 u85 85),Z1250,Z1250⟩,(R u48 Z2408 48),Z3756,(R Z7109 u85 85)⟩⟩,⟨⟨⟨Z141,(R Z7281 u116 116),Z141,Z141⟩,⟨(R u96 Z1558 96),(R Z7822 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2965,Z4318⟩,⟨⟨(R Z484 u9 9),(R (R Z7513 u82 82) u89 89),(R Z484 u9 9),(R Z484 u9 9)⟩,(R (R Z1894 u33 33) u53 53),(R u110 Z3201 110),Z5418⟩,⟨⟨Z992,(R Z7596 u83 83),Z992,Z992⟩,Z2189,Z3505,(R Z6820 u85 85)⟩,⟨⟨Z1352,(R Z7681 u85 85),Z1352,Z1352⟩,(R (R Z2574 u82 82) u116 116),Z3827,Z7140⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),(R Z7324 u83 83),(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,(R u96 Z1643 96),(R u51 Z3017 51),Z4422⟩,⟨⟨Z545,(R Z7536 u82 82),Z545,Z545⟩,(R u110 Z1958 110),Z3319,(R Z6391 u82 82)⟩,⟨⟨Z1102,(R Z7615 u83 83),Z1102,Z1102⟩,(R u48 Z2253 48),Z3579,Z6861⟩,⟨⟨Z1396,(R Z7709 u89 89),Z1396,Z1396⟩,(R u119 (R u113 Z2708 113) 119),Z3868,(R (R Z7209 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7232 u85 85) u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1456 96),(R Z7748 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2785,Z4042⟩,⟨⟨Z300,(R Z7371 u116 116),Z300,Z300⟩,Z1761,(R (R Z3100 u116 116) u128 128),Z4590⟩,⟨⟨(R u77 (R Z669 u73 73) 77),(R Z7565 u82 82),(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,Z2084,Z3388,Z6763⟩,⟨⟨(R u32 Z1219 32),(R (R Z7642 u85 85) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 (R u110 Z2378 110) 112),Z3668,(R (R Z7095 u83 83) u85 85)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7259 u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1522 32),Z7790,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u119 Z2870 119),Z4174⟩,⟨⟨(R u6 Z365 6),(R (R Z7500 u82 82) u83 83),(R u6 Z365 6),(R u6 Z365 6)⟩,Z1820,Z3157,Z4706⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R (R Z7582 u83 83) u89 89) u116 116),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R Z2159 u46 46),Z3454,(R (R Z6807 u83 83) u89 89)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7661 u85 85) u116 116),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 (R Z2471 u46 46) 48),Z3761,(R Z7113 u85 85)⟩⟩,⟨⟨⟨Z160,(R (R Z7308 u82 82) u85 85),Z160,Z160⟩,⟨Z1572,(R Z7835 u116 116),Z1572,Z1572⟩,Z2984,Z4334⟩,⟨⟨Z504,(R (R Z7517 u82 82) u89 89),Z504,Z504⟩,Z1920,Z3211,Z5435⟩,⟨⟨Z1014,(R Z7600 u83 83),Z1014,Z1014⟩,Z2205,Z3517,(R Z6828 u85 85)⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R Z7689 u89 89),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u51 (R u49 Z2589 49) 51),Z3842,(R Z7160 u116 116)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7329 u83 83),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1649 96),Z3026,Z4450⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z7540 u82 82) u116 116),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1990,Z3325,(R Z6409 u83 83)⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R Z7620 u83 83) u116 116),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,(R u48 Z2261 48),Z3615,(R Z6871 u116 116)⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R Z7715 u89 89),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u119 (R u113 Z2719 113) 119),Z3872,(R (R Z7215 u83 83) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7238 u89 89),Z35,Z35⟩,⟨Z1471,(R Z7757 u116 116),Z1471,Z1471⟩,(R u119 Z2822 119),Z4086⟩,⟨⟨Z319,(R Z7386 u116 116),Z319,Z319⟩,Z1770,Z3105,Z4606⟩,⟨⟨(R u110 (R u77 Z704 77) 110),(R (R Z7569 u83 83) u85 85),(R u110 (R u77 Z704 77) 110),(R u110 (R u77 Z704 77) 110)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3415,Z6778⟩,⟨⟨(R u96 Z1235 96),(R (R Z7646 u85 85) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 (R u110 Z2388 110) 112),Z3701,(R Z7099 u83 83)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7267,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1533 32),(R Z7803 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2927 113),Z4218⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),(R (R Z7504 u82 82) u85 85),(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,Z1834,(R Z3179 u46 46),Z4800⟩,⟨⟨(R u51 Z946 51),(R (R Z7587 u83 83) u89 89),(R u51 Z946 51),(R u51 Z946 51)⟩,Z2170,Z3460,(R Z6811 u83 83)⟩,⟨⟨Z1312,(R (R Z7667 u85 85) u116 116),Z1312,Z1312⟩,(R u113 Z2510 113),Z3784,(R (R Z7122 u89 89) u116 116)⟩⟩,⟨⟨⟨Z184,(R (R Z7314 u82 82) u116 116),Z184,Z184⟩,(R u32 Z1576 32),Z2993,Z4350⟩,⟨⟨Z512,(R Z7524 u82 82),Z512,Z512⟩,Z1927,(R u119 Z3252 119),Z5439⟩,⟨⟨Z1044,(R Z7605 u83 83),Z1044,Z1044⟩,Z2231,Z3525,Z6840⟩,⟨⟨Z1364,(R Z7694 u89 89),Z1364,Z1364⟩,(R u51 Z2635 51),Z3852,Z7179⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),(R Z7334 u85 85),(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R u113 (R u65 Z1701 65) 113),Z3037,Z4466⟩,⟨⟨Z588,(R Z7545 u82 82),Z588,Z588⟩,(R u119 Z2019 119),Z3331,(R (R Z6425 u83 83) u116 116)⟩,⟨⟨Z1148,(R Z7625 u83 83),Z1148,Z1148⟩,(R (R Z2319 u13 13) u46 46),Z3619,(R Z7041 u85 85)⟩,⟨⟨(R u32 Z1424 32),(R Z7724 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2749,Z3876,(R Z7219 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7242 u89 89) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1489 u13 13),Z7768,(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R u119 (R Z2834 u115 115) 119),Z4130⟩,⟨⟨Z335,(R (R Z7491 u82 82) u83 83),Z335,Z335⟩,(R u51 Z1785 51),Z3121,Z4654⟩,⟨⟨(R u77 Z761 77),(R (R Z7573 u83 83) u85 85),(R u77 Z761 77),(R u77 Z761 77)⟩,(R Z2134 u73 73),Z3424,(R Z6796 u82 82)⟩,⟨⟨(R u96 Z1242 96),(R Z7651 u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2402 48),Z3710,(R Z7104 u83 83)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7273,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1547 96),Z7811,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2946,Z4278⟩,⟨⟨Z475,(R (R Z7509 u82 82) u85 85),Z475,Z475⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),Z3189,Z5209⟩,⟨⟨(R Z957 u17 17),(R (R Z7591 u83 83) u116 116),(R Z957 u17 17),(R Z957 u17 17)⟩,(R u110 Z2180 110),Z3493,(R Z6816 u83 83)⟩,⟨⟨Z1317,(R (R Z7675 u85 85) u116 116),Z1317,Z1317⟩,(R (R u113 Z2521 113) u115 115),Z3816,(R Z7131 u116 116)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z7320 u83 83) u85 85),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1601 96),Z2999,Z4366⟩,⟨⟨(R Z533 u9 9),(R Z7529 u82 82),(R Z533 u9 9),(R Z533 u9 9)⟩,(R u6 Z1937 6),(R u48 (R u32 Z3283 32) 48),(R Z6181 u83 83)⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z7610 u83 83),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,(R (R Z2238 u108 108) u111 111),Z3557,Z6847⟩,⟨⟨Z1375,(R Z7700 u89 89),Z1375,Z1375⟩,Z2645,Z3861,(R Z7205 u82 82)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z7347 u89 89) u116 116),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1723,(R Z3051 u115 115),Z4494⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z7551 u82 82),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u48 Z2035 48),Z3339,(R (R Z6471 u85 85) u116 116)⟩,⟨⟨Z1162,(R Z7632 u83 83),Z1162,Z1162⟩,(R u110 (R u77 Z2331 77) 110),Z3637,(R Z7055 u83 83)⟩,⟨⟨(R u32 Z1432 32),(R Z7735 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R Z2757 u50 50) u53 53),Z3881,(R Z7224 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7229 u85 85),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1450 96),Z7743,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2777,Z4014⟩,⟨⟨(R u6 Z268 6),Z7365,(R u6 Z268 6),(R u6 Z268 6)⟩,Z1749,Z3078,Z4554⟩,⟨⟨(R u77 Z660 77),(R Z7558 u82 82),(R u77 Z660 77),(R u77 Z660 77)⟩,(R u48 Z2048 48),Z3378,(R Z6750 u82 82)⟩,⟨⟨(R u32 Z1209 32),(R (R Z7638 u85 85) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 (R u110 Z2375 110) 112),Z3663,(R Z7086 u82 82)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7251 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1519,(R Z7784 u116 116),Z1519,Z1519⟩,(R Z2862 u55 55),Z4154⟩,⟨⟨(R Z352 u67 67),(R (R Z7496 u82 82) u83 83),(R Z352 u67 67),(R Z352 u67 67)⟩,(R (R Z1817 u67 67) u115 115),Z3153,Z4694⟩,⟨⟨Z894,(R (R Z7579 u83 83) u89 89),Z894,Z894⟩,Z2145,Z3437,(R Z6804 u82 82)⟩,⟨⟨Z1255,(R Z7658 u85 85),Z1255,Z1255⟩,(R u48 Z2411 48),Z3757,(R Z7110 u85 85)⟩⟩,⟨⟨⟨Z147,(R Z7282 u116 116),Z147,Z147⟩,⟨(R u96 Z1559 96),Z7824,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z2968 u50 50) u57 57),Z4320⟩,⟨⟨Z498,(R (R Z7514 u82 82) u89 89),Z498,Z498⟩,(R (R Z1896 u33 33) u53 53),Z3202,Z5432⟩,⟨⟨Z993,(R Z7597 u83 83),Z993,Z993⟩,Z2192,Z3509,(R Z6821 u85 85)⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z7685 u85 85),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u51 (R u49 Z2577 49) 51),Z3829,Z7144⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),(R Z7325 u83 83),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,(R u96 Z1644 96),Z3018,Z4434⟩,⟨⟨Z548,(R Z7537 u82 82),Z548,Z548⟩,(R u110 Z1967 110),Z3321,(R (R Z6401 u83 83) u85 85)⟩,⟨⟨(R u6 Z1105 6),(R Z7616 u83 83),(R u6 Z1105 6),(R u6 Z1105 6)⟩,(R u48 Z2254 48),Z3589,Z6862⟩,⟨⟨Z1405,(R Z7710 u89 89),Z1405,Z1405⟩,(R u113 Z2712 113),Z3869,(R Z7210 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7233 u85 85),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1457 96),Z7749,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u119 Z2815 119),Z4050⟩,⟨⟨Z306,(R Z7377 u116 116),Z306,Z306⟩,Z1762,(R (R Z3101 u108 108) u128 128),Z4594⟩,⟨⟨(R u77 (R Z670 u73 73) 77),(R Z7566 u82 82),(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,(R (R Z2105 u9 9) u33 33),Z3395,(R Z6765 u82 82)⟩,⟨⟨(R u32 Z1221 32),(R Z7643 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 (R u110 Z2385 110) 112),Z3670,(R (R Z7096 u83 83) u89 89)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7260,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1523 32),Z7795,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R (R Z2892 u104 104) u116 116) u128 128),Z4178⟩,⟨⟨Z378,(R (R (R Z7501 u82 82) u85 85) u89 89),Z378,Z378⟩,Z1821,Z3158,Z4714⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z7583 u83 83) u89 89),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u110 Z2167 110),Z3455,(R Z6808 u83 83)⟩,⟨⟨Z1307,(R Z7662 u85 85),Z1307,Z1307⟩,(R u113 Z2507 113),Z3762,(R Z7116 u85 85)⟩⟩,⟨⟨⟨Z164,(R Z7311 u82 82),Z164,Z164⟩,⟨(R u32 Z1573 32),(R Z7840 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2985,Z4338⟩,⟨⟨(R Z506 u73 73),(R (R Z7519 u82 82) u89 89),(R Z506 u73 73),(R Z506 u73 73)⟩,Z1922,(R Z3235 u55 55),Z5436⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R Z7602 u83 83),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,Z2214,Z3521,(R Z6830 u89 89)⟩,⟨⟨Z1360,(R Z7690 u89 89),Z1360,Z1360⟩,(R u51 (R u49 Z2590 49) 51),Z3847,(R Z7161 u116 116)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7330 u83 83),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1652 96),Z3031,Z4454⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z7541 u82 82),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R Z2001 u55 55),Z3326,(R Z6413 u83 83)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z7621 u83 83) u116 116),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2295,Z3616,(R Z6872 u116 116)⟩,⟨⟨Z1413,(R (R Z7718 u89 89) u116 116),Z1413,Z1413⟩,(R u113 Z2724 113),Z3873,(R (R Z7216 u83 83) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z7239 u89 89),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1477,(R Z7758 u116 116),Z1477,Z1477⟩,(R u119 Z2827 119),Z4094⟩,⟨⟨Z323,(R Z7387 u116 116),Z323,Z323⟩,Z1772,Z3108,Z4610⟩,⟨⟨(R u110 Z716 110),(R (R Z7570 u83 83) u85 85),(R u110 Z716 110),(R u110 Z716 110)⟩,Z2110,Z3417,(R (R Z6793 u82 82) u83 83)⟩,⟨⟨(R u96 Z1236 96),(R Z7647 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 (R u110 Z2389 110) 112),Z3703,(R Z7100 u83 83)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7269,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1534 32),(R Z7805 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2930 113),Z4246⟩,⟨⟨Z459,(R (R Z7505 u82 82) u85 85),Z459,Z459⟩,Z1844,(R Z3181 u46 46),Z4953⟩,⟨⟨(R u51 Z954 51),(R Z7588 u83 83),(R u51 Z954 51),(R u51 Z954 51)⟩,Z2171,Z3467,(R (R Z6812 u83 83) u116 116)⟩,⟨⟨Z1313,(R Z7668 u85 85),Z1313,Z1313⟩,(R u113 Z2515 113),Z3810,(R Z7125 u89 89)⟩⟩,⟨⟨⟨Z185,(R Z7315 u82 82),Z185,Z185⟩,(R u32 Z1577 32),Z2994,Z4354⟩,⟨⟨Z519,(R (R Z7525 u82 82) u116 116),Z519,Z519⟩,Z1930,(R (R Z3260 u111 111) u128 128),Z5440⟩,⟨⟨(R Z1063 u17 17),(R (R Z7606 u83 83) u116 116),(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z2235,Z3536,Z6841⟩,⟨⟨Z1371,(R Z7695 u89 89),Z1371,Z1371⟩,(R u51 Z2636 51),Z3854,(R Z7182 u116 116)⟩⟩,⟨⟨⟨(R u6 Z251 6),(R (R Z7337 u85 85) u116 116),(R u6 Z251 6),(R u6 Z251 6)⟩,(R u113 (R u65 Z1704 65) 113),(R Z3046 u115 115),Z4478⟩,⟨⟨Z591,(R (R Z7546 u82 82) u116 116),Z591,Z591⟩,(R u119 Z2022 119),Z3333,(R (R Z6427 u83 83) u116 116)⟩,⟨⟨Z1151,(R Z7626 u83 83),Z1151,Z1151⟩,(R u110 Z2327 110),Z3620,(R Z7042 u89 89)⟩,⟨⟨(R u32 Z1425 32),(R Z7726 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2750,Z3877,(R Z7220 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z7243 u89 89),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1490 u13 13),(R Z7770 u116 116),(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u119 (R Z2835 u115 115) 119),Z4134⟩,⟨⟨Z336,(R (R Z7492 u82 82) u83 83),Z336,Z336⟩,Z1796,(R (R Z3130 u53 53) u57 57),Z4658⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7575 u83 83) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z2135 u73 73),Z3427,(R Z6798 u82 82)⟩,⟨⟨(R u96 Z1244 96),(R Z7652 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2403 48),Z3715,(R Z7105 u83 83)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7275,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1549 96),(R Z7818 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2958,Z4286⟩,⟨⟨Z476,(R (R Z7510 u82 82) u85 85),Z476,Z476⟩,Z1871,(R u110 Z3190 110),Z5314⟩,⟨⟨Z989,(R Z7592 u83 83),Z989,Z989⟩,(R u110 Z2181 110),Z3495,(R Z6817 u83 83)⟩,⟨⟨Z1322,(R (R Z7676 u85 85) u116 116),Z1322,Z1322⟩,(R u113 Z2553 113),Z3817,Z7132⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7321 u83 83) u89 89),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u96 Z1602 96),(R u51 Z3008 51),Z4370⟩,⟨⟨(R Z536 u9 9),(R Z7531 u82 82),(R Z536 u9 9),(R Z536 u9 9)⟩,(R u6 Z1943 6),(R u48 (R u32 Z3284 32) 48),(R (R Z6349 u82 82) u83 83)⟩,⟨⟨Z1095,(R Z7611 u83 83),Z1095,Z1095⟩,(R u48 Z2243 48),Z3559,(R Z6850 u116 116)⟩,⟨⟨Z1376,(R Z7702 u89 89),Z1376,Z1376⟩,Z2646,Z3863,(R Z7206 u82 82)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z7353,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1733 u33 33) u50 50),Z3052,Z4502⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z7552 u82 82) u116 116),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u48 Z2038 48),Z3352,Z6732⟩,⟨⟨(R Z1173 u55 55),(R (R Z7634 u85 85) u89 89),(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2338,Z3639,Z7059⟩,⟨⟨(R u96 Z1440 96),Z7736,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z2759 u50 50) u53 53),Z3885,(R Z7225 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z7230 u85 85),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1451 96),Z7745,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2781,Z4022⟩,⟨⟨(R u6 Z270 6),Z7368,(R u6 Z270 6),(R u6 Z270 6)⟩,Z1759,Z3082,Z4556⟩,⟨⟨(R u77 (R Z665 u73 73) 77),(R Z7560 u82 82),(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,(R u48 Z2050 48),Z3380,(R Z6751 u83 83)⟩,⟨⟨(R u32 Z1210 32),(R (R Z7640 u85 85) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 (R u110 Z2376 110) 112),Z3665,(R (R Z7089 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7252,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1520 32),(R Z7785 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z2864 u55 55),Z4162⟩,⟨⟨Z353,(R (R Z7498 u82 82) u83 83),Z353,Z353⟩,Z1818,Z3155,Z4698⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z7580 u83 83) u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z2146,Z3451,(R Z6805 u82 82)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7659 u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2427,Z3759,(R Z7111 u85 85)⟩⟩,⟨⟨⟨Z148,Z7284,Z148,Z148⟩,⟨(R u96 Z1560 96),Z7825,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2970 u50 50) u57 57),Z4326⟩,⟨⟨Z501,(R (R Z7515 u82 82) u89 89),Z501,Z501⟩,(R (R Z1897 u33 33) u53 53),(R u110 Z3203 110),Z5433⟩,⟨⟨Z999,(R Z7598 u83 83),Z999,Z999⟩,Z2201,Z3510,(R Z6822 u85 85)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z7686 u85 85),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u51 (R u49 Z2578 49) 51),Z3830,(R Z7146 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),(R (R Z7326 u83 83) u116 116),(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,(R u96 Z1645 96),(R u51 Z3019 51),Z4442⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z7538 u82 82),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R Z1973 u70 70) u104 104),Z3322,(R (R Z6405 u83 83) u89 89)⟩,⟨⟨(R u6 Z1107 6),(R Z7617 u83 83),(R u6 Z1107 6),(R u6 Z1107 6)⟩,(R u48 Z2255 48),Z3613,(R Z6863 u116 116)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z7711 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u113 Z2713 113),Z3870,(R Z7212 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7235 u85 85),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1458 96),(R Z7754 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u119 Z2816 119),Z4062⟩,⟨⟨Z308,(R Z7383 u116 116),Z308,Z308⟩,Z1763,(R (R (R Z3103 u108 108) u116 116) u128 128),Z4598⟩,⟨⟨Z671,(R (R (R Z7567 u83 83) u85 85) u89 89),Z671,Z671⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3397,(R Z6766 u83 83)⟩,⟨⟨(R u96 Z1229 96),(R Z7644 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 (R u110 Z2386 110) 112),Z3688,(R Z7097 u83 83)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7262,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1530 32),(R Z7797 u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2921 113),Z4182⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R (R Z7502 u82 82) u85 85),(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,Z1822,Z3163,Z4722⟩,⟨⟨(R u51 Z943 51),(R (R Z7585 u83 83) u89 89),(R u51 Z943 51),(R u51 Z943 51)⟩,(R u110 Z2168 110),Z3456,(R Z6809 u83 83)⟩,⟨⟨Z1309,(R Z7664 u85 85),Z1309,Z1309⟩,(R u113 Z2508 113),Z3763,(R Z7117 u85 85)⟩⟩,⟨⟨⟨Z178,(R Z7312 u82 82),Z178,Z178⟩,⟨(R u32 Z1574 32),(R Z7842 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2988,Z4342⟩,⟨⟨(R Z507 u73 73),(R Z7522 u82 82),(R Z507 u73 73),(R Z507 u73 73)⟩,Z1923,(R u119 Z3248 119),Z5437⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R Z7603 u83 83),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,Z2229,Z3522,(R (R Z6833 u89 89) u116 116)⟩,⟨⟨Z1362,(R (R Z7691 u89 89) u116 116),Z1362,Z1362⟩,(R u51 (R u49 Z2591 49) 51),Z3848,(R Z7162 u116 116)⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),(R Z7331 u83 83),(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3032,Z4458⟩,⟨⟨Z565,(R Z7543 u82 82),Z565,Z565⟩,(R u119 Z2015 119),Z3327,(R Z6415 u83 83)⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R Z7622 u83 83) u116 116),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,Z2306,Z3617,(R Z6873 u116 116)⟩,⟨⟨(R u32 Z1414 32),(R (R Z7720 u89 89) u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2734,Z3874,(R Z7217 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7240 u89 89),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1479,Z7760,Z1479,Z1479⟩,(R u119 Z2829 119),Z4114⟩,⟨⟨Z326,(R (R (R Z7489 u82 82) u83 83) u85 85),Z326,Z326⟩,(R u51 Z1773 51),Z3109,Z4614⟩,⟨⟨Z724,(R (R Z7571 u83 83) u85 85),Z724,Z724⟩,(R Z2131 u73 73),Z3418,(R (R Z6794 u82 82) u85 85)⟩,⟨⟨(R u96 Z1238 96),(R Z7649 u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 (R u110 Z2390 110) 112),Z3704,(R (R Z7101 u83 83) u116 116)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7270,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1535 32),(R Z7806 u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2933 113),Z4254⟩,⟨⟨Z471,(R (R (R Z7506 u82 82) u85 85) u116 116),Z471,Z471⟩,Z1848,(R Z3182 u46 46),Z4959⟩,⟨⟨(R u51 Z955 51),(R Z7589 u83 83),(R u51 Z955 51),(R u51 Z955 51)⟩,Z2172,Z3488,(R Z6813 u83 83)⟩,⟨⟨Z1315,(R Z7670 u85 85),Z1315,Z1315⟩,(R u113 Z2517 113),Z3813,Z7128⟩⟩,⟨⟨⟨Z186,(R Z7317 u82 82),Z186,Z186⟩,(R u32 Z1582 32),Z2996,Z4358⟩,⟨⟨Z520,(R Z7526 u82 82),Z520,Z520⟩,(R u6 Z1931 6),(R u48 (R u32 Z3274 32) 48),Z5441⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z7607 u83 83),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,(R (R Z2236 u108 108) u111 111),Z3553,(R Z6842 u116 116)⟩,⟨⟨Z1373,(R Z7696 u89 89),Z1373,Z1373⟩,(R u51 Z2637 51),Z3859,(R (R Z7202 u82 82) u83 83)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z7338 u85 85),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u113 (R u65 Z1705 65) 113),(R Z3047 u115 115),Z4486⟩,⟨⟨Z593,(R Z7547 u82 82),Z593,Z593⟩,(R (R Z2025 u104 104) u111 111),Z3335,(R Z6437 u83 83)⟩,⟨⟨Z1159,(R Z7630 u83 83),Z1159,Z1159⟩,(R u110 (R u77 Z2328 77) 110),Z3632,Z7044⟩,⟨⟨(R u32 Z1426 32),(R Z7731 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2754,Z3878,(R (R Z7221 u83 83) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z7245 u89 89),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u77 Z1502 77),Z7775,(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u119 (R Z2836 u115 115) 119),Z4138⟩,⟨⟨(R Z347 u67 67),(R (R Z7493 u82 82) u83 83),(R Z347 u67 67),(R Z347 u67 67)⟩,(R Z1812 u115 115),(R (R Z3131 u53 53) u57 57),Z4662⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7576 u83 83) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2136,Z3430,(R Z6799 u82 82)⟩,⟨⟨(R u96 Z1245 96),(R (R Z7654 u85 85) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2404 48),Z3716,(R Z7106 u83 83)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z7278 u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1556 96),(R Z7820 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2959,Z4306⟩,⟨⟨Z478,(R (R Z7511 u82 82) u85 85),Z478,Z478⟩,Z1873,(R u110 Z3192 110),Z5318⟩,⟨⟨Z990,(R Z7594 u83 83),Z990,Z990⟩,Z2182,Z3496,(R (R Z6818 u85 85) u89 89)⟩,⟨⟨Z1325,(R (R Z7677 u85 85) u116 116),Z1325,Z1325⟩,(R u113 Z2554 113),Z3823,Z7138⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z7322 u83 83),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u96 Z1603 96),Z3009,Z4386⟩,⟨⟨(R Z538 u9 9),(R (R Z7533 u82 82) u116 116),(R Z538 u9 9),(R Z538 u9 9)⟩,(R u110 Z1955 110),Z3317,(R (R Z6351 u82 82) u83 83)⟩,⟨⟨(R u6 Z1098 6),(R (R Z7612 u83 83) u116 116),(R u6 Z1098 6),(R u6 Z1098 6)⟩,(R u48 Z2247 48),Z3560,Z6855⟩,⟨⟨Z1378,(R (R Z7706 u89 89) u116 116),Z1378,Z1378⟩,Z2647,Z3864,(R Z7207 u82 82)⟩⟩,⟨⟨⟨(R u6 Z264 6),(R Z7356 u116 116),(R u6 Z264 6),(R u6 Z264 6)⟩,(R (R Z1735 u33 33) u50 50),Z3054,Z4506⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z7554 u82 82) u116 116),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u48 Z2041 48),Z3359,(R Z6735 u83 83)⟩,⟨⟨Z1201,(R (R Z7635 u85 85) u89 89),Z1201,Z1201⟩,(R u77 Z2339 77),Z3641,(R Z7062 u116 116)⟩,⟨⟨(R u96 Z1444 96),Z7740,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2771,Z3978,(R Z7226 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21227 ok21227)
