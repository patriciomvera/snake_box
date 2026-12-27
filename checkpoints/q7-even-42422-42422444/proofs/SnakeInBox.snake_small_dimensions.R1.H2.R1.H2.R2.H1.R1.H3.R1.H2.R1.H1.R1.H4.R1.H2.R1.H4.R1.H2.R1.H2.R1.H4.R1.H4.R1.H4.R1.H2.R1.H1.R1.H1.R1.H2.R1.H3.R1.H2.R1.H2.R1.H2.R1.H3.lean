import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s34179 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 89464347826477860678565896) (lf 7895918118056491204636) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8486466154191170060422) (lf 8855419053356566134862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 8560235080896750436360) (lf 1908841) (lf 1908841))) (node (node (lf 122891) (lf 3211639) (lf 122891) (lf 122891)) (node (lf 11879702697) (lf 7379535385880762466334) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 88520081457164) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 9224470992137856385036) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14295441541) (lf 918828887084204067) (lf 14295441541) (lf 14295441541)) (node (lf 12416622745) (lf 9298140890235679752232) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101254) (lf 945844442769276954) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140467) (lf 1125984577425457174) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 34636696838159) (lf 7379508356586416799760) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 9371927874227233570870) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 1157559260223012968) (lf 6376087583) (lf 6376087583)) (node (lf 3375377) (lf 9076680879959936892964) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122437) (lf 3244363) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 6863008536317934354460) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 9298140915524447191126) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063176) (lf 738667307118805004) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918820095555379332) (lf 3309947) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16241868980) (lf 8043708244528061857822) (lf 16241868980) (lf 16241868980)) (node (lf 185823505580115) (lf 1157552656979132428) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440148023) (lf 8559982882616152113166) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252047977422454807) (lf 1080966172666970147) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16845889723) (lf 9371756733043346669614) (lf 16845889723) (lf 16845889723)) (node (lf 14564368537) (lf 1157533966891794468) (lf 14564368537) (lf 14564368537)) (node (lf 16980549853) (lf 1107994367903711254) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319065) (lf 9372026932528314974224) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 8043735281518988918842) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 9076428662987640897544) (lf 778329) (lf 778329)) (node (lf 3244315) (lf 9224254833649393369126) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 7822338307344378200092) (lf 12684992677) (lf 12684992677)) (node (lf 181425459019786) (lf 88521021857818) (lf 181425459019786) (lf 181425459019786)) (node (lf 138554573095084) (lf 6125057699778824273932) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 96216999387271) (lf 711647908310794256) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416622757) (lf 7895990182247599030312) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230532) (lf 1157532865903755278) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204310192311) (lf 9002758783581515202574) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673615371) (lf 1080981565829988387) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107741) (lf 9371873826633658515502) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 1044926383820439590) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 9076545766473557393434) (lf 1056889) (lf 1056889))) (node (node (lf 810742502202318980) (lf 7379454317788934766616) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 11953868503918762827780) (lf 8043708267617806041160) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1810593) (lf 891787497707847688) (lf 1810593) (lf 1810593)) (node (lf 3309863) (lf 9003056050843736145988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187370117) (lf 3342697) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745419407) (lf 7600815249972386922526) (lf 11745419407) (lf 11745419407)) (node (lf 5302181903) (lf 1157516372826439688) (lf 5302181903) (lf 5302181903)) (node (lf 16846332147) (lf 7748515293456293724172) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907356971112272592904) (lf 981870486713819164) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515577) (lf 7600959370658021179432) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 107762944606230) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456473) (lf 9076743918260092289038) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119859250970779) (lf 7895891089861657165840) (lf 119859250970779) (lf 119859250970779)) (node (lf 8523341879) (lf 9371927873127721943092) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 945864784204152902) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 9003056027753991962650) (lf 3326211) (lf 3326211))) (node (node (lf 127005875364007) (lf 9371873814539030609944) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762757857351) (lf 9372026963314640552008) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16443580645) (lf 7748371176069194350600) (lf 16443580645) (lf 16443580645)) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 9297870667660967264284) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 9150666037728258162766) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 9224479997138087886856) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 24740957921293) (lf 3342711) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 7896044219945569435678) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 1157515273583230988) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 882783596853772302) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295670941) (lf 963865983540641827) (lf 14295670941) (lf 14295670941)) (node (lf 16711622809) (lf 9372026945722454507560) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 1098966830100152346) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663513306) (lf 945846087204503574) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 122606218076303) (lf 7379535378184181071888) (lf 122606218076303) (lf 122606218076303)) (node (lf 466993) (lf 9372080996614564446262) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 1157562559563251828) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 9076689887159191650340) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 12550791341) (lf 9371765730346996776988) (lf 12550791341) (lf 12550791341)) (node (lf 8560262142083443769540) (lf 9372062999808240975958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 945832893064855564) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136868) (lf 8043735266125826129950) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 133605361361107) (lf 1125988426924900364) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684415537855774774) (lf 6125057700878335901710) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10330428900450345598984) (lf 1144024269602144328) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16845856923) (lf 9371765740242601426990) (lf 16845856923) (lf 16845856923)) (node (lf 1794139) (lf 1098968479837356068) (lf 1794139) (lf 1794139)) (node (lf 8523800671) (lf 7231862351899992031258) (lf 8523800671) (lf 8523800671))) (node (node (lf 1351717) (lf 6198808653873847435288) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 8855419042361449857082) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 6124958618387998687240) (lf 1056857) (lf 1056857)) (node (lf 3473693) (lf 8560235097389424853030) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 40134926016521) (lf 40134926016521)) (node (lf 1548461) (lf 9371900838335818137628) (lf 1548461) (lf 1548461)) (node (lf 114912724033677) (lf 134151224172660) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751503) (lf 8560027917512914272268) (lf 8523751503) (lf 8523751503))) (node (node (lf 113810124955783) (lf 918813493921341456) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 7379517376979811090472) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 1044923633766301710) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968232630) (lf 7748515294555805351950) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10404224882845128286218) (lf 1135026961187029027) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091067) (lf 9371909855430677545006) (lf 16980091067) (lf 16980091067)) (node (lf 999920078253867162) (lf 1157562554328760358) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105593) (lf 8560172040397571784730) (lf 2105593) (lf 2105593))) (node (node (lf 1026919682631049348) (lf 7527046284777389129752) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747322053) (lf 9371873840927309676616) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 6051225685288554807304) (lf 2105553) (lf 2105553)) (node (lf 3457321) (lf 9003056058540317540434) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110512261177481) (lf 3309935) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450033) (lf 7527046288075924013086) (lf 1450033) (lf 1450033)) (node (lf 122059751022790) (lf 1157533965012746248) (lf 122059751022790) (lf 122059751022790)) (node (lf 16577880275) (lf 7748524300655548481548) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 810734797835231262) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639543) (lf 7896134297435675148328) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907479) (lf 141302814277654) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812229816) (lf 9224416950041839468558) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164998020239958042) (lf 7379400270195359711248) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325111) (lf 8043618185729653817398) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 1157559257941311558) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 9224470999834437779482) (lf 3482023) (lf 3482023))) (node (node (lf 1035923583082487942) (lf 9372062965723380514840) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393167559) (lf 8043708269816829296716) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876165) (lf 7305658325498614562824) (lf 1876165) (lf 1876165)) (lf 3424567)))) (node (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 8043537106642709839900) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 9372081009808703979598) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404841) (lf 6124958620587021942796) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 9297996769550045495326) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 1157532865769537548) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513076) (lf 1098956382188781582) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 116560313417880) (lf 981883680853491747) (lf 116560313417880) (lf 116560313417880)) (node (lf 1414164371881811994) (lf 8043618180232095678508) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 5973286937) (lf 1157562553523453978) (lf 5973286937) (lf 5973286937)) (node (lf 1144052310303523002) (lf 945847186716147734) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 999903581619609742) (lf 8043681215233716191248) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564861) (lf 9298059835337991585850) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 630578716099051528) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 9003056033251550101540) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 3227987) (lf 13221798021) (lf 13221798021)) (node (lf 1523884) (lf 7822257242551085383708) (lf 1523884) (lf 1523884)) (node (lf 6107553869) (lf 9372026973210245202010) (lf 6107553869) (lf 6107553869)) (node (lf 16980517069) (lf 6051225687487578062860) (lf 16980517069) (lf 16980517069))) (node (node (lf 25840603766799) (lf 3359103) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515701) (lf 9298140884738121613342) (lf 1515701) (lf 1515701)) (node (lf 1089990970819895490) (lf 1157509776159227918) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204444672231) (lf 8560027918612425900046) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12416393353) (lf 963883575726948387) (lf 12416393353) (lf 12416393353)) (node (lf 4094124077) (lf 8855337970971087274030) (lf 4094124077) (lf 4094124077)) (node (lf 6376087579) (lf 1125990077601628196) (lf 6376087579) (lf 6376087579)) (node (lf 1153061709118619870) (lf 9002749782979330211866) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10773132748219717271556) (lf 7895909108658213191704) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1614019) (lf 9150666026733141884986) (lf 1614019) (lf 1614019)) (node (lf 1827037) (lf 8559928836122088685576) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 9224416963235979001894) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432583) (lf 3228003) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611185293) (lf 9298140883638609985564) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 725157614459142152) (lf 14832738445) (lf 14832738445)) (node (lf 201219084517454) (lf 7231871351402665394188) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 927837190414786694) (lf 1143993478645309456) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11437512784544570728486) (lf 9150404808059149271080) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564368581) (lf 1125988427059118094) (lf 14564368581) (lf 14564368581)) (node (lf 2039929) (lf 9224254820455253835790) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 1144046255204073507) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331868826) (lf 1157533969039278148) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195139) (lf 8560181047596826542106) (lf 3195139) (lf 3195139))) (node (node (lf 1324083581899038754) (lf 7379535382582227583000) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 117111747289221) (lf 9150548940839411433544) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 7748326140072920563720) (lf 1892581) (lf 1892581)) (lf 3457325))) (node (node (node (lf 7379454313395251101828) (lf 3441009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583703087) (lf 7600842271570151194654) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378695822) (lf 1157552656710696968) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1990867) (lf 8560235083095773691916) (lf 1990867) (lf 1990867))) (node (node (lf 7674566190327676371080) (lf 981871586225446942) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 9298086847040151207976) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 141304022384662) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 738675003700232214) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8117414157133615939724) (lf 7379409277394614468624) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 9371864823832450269238) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1157562556476244038) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 7748380198661611896868) (lf 3211529) (lf 3211529))) (node (node (lf 22542605918217) (lf 6420178592157042720796) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 9372026965513663807564) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 7305793433487435923464) (lf 15369543845) (lf 15369543845)) (lf 3350935)))) (node (node (node (node (lf 2483134469) (lf 3457353) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 7379481341585722294300) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 9372062998708729348180) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 8559928838321111941132) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112710479126669) (lf 3195259) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308986039) (lf 9150485867354883948574) (lf 16308986039) (lf 16308986039)) (node (lf 1728595) (lf 945844441829752844) (lf 1728595) (lf 1728595)) (node (lf 9298276040562678857908) (lf 6125012664882062114830) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30238650343447) (lf 1144014369366392867) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107355) (lf 9372026947921477763116) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 1157516374705487908) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 945863679390810134) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270361) (lf 8855364976076177129488) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 7896134307331279798330) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 7231754255613330292744) (lf 17114587343) (lf 17114587343)) (node (lf 3473689) (lf 7748515307749944885286) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 1351112876781576204) (lf 9297996768450533867548) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 181425459019852) (lf 9372063014101892137072) (lf 181425459019852) (lf 181425459019852)) (node (lf 16980418733) (lf 7748326142271943819276) (lf 16980418733) (lf 16980418733))) (node (node (lf 9961593097067841052682) (lf 107212852977692) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16443220149) (lf 9372080983420424912926) (lf 16443220149) (lf 16443220149)) (node (lf 64327403610181) (lf 1157515273717448718) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775308983) (lf 7231871352502177021966) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 32437673631771) (lf 1080977167783411747) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 8043708253324154880046) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 891803996489564198) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153061708849987774) (lf 7305658335394219212826) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 99517145063557) (lf 7379409281792660979736) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 9372062984415078187066) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 693629111150755848) (lf 1826977) (lf 1826977)) (node (lf 3162407) (lf 7748524331441874059332) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110511187370119) (lf 3178857) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142112670088899641358) (lf 9372080982320913285148) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989319) (lf 725164211529007112) (lf 6375989319) (lf 6375989319)) (node (lf 13577380161131920359472) (lf 9002758782482003574796) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 9346855575561) (lf 878288799225069596) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 8855274917277769089064) (lf 16577454263) (lf 16577454263)) (node (lf 9003002018649834406084) (lf 90170758299670) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445950812216) (lf 9076689875064563744782) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102265185861787) (lf 1144052852273938467) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341791) (lf 9371846808334429126708) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 1157559257807093828) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 8560235090792355086362) (lf 3260675) (lf 3260675))) (node (node (lf 96218610196615) (lf 9150485864056349065240) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670170696942895236) (lf 9150566955237920948296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 9224065665972369047560) (lf 1892547) (lf 1892547)) (lf 3408175))) (node (node (node (lf 1006739467) (lf 3539313) (lf 1006739467) (lf 1006739467)) (node (lf 3288670225) (lf 6863008537417445982238) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 1157560353292206088) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 9003056020057410568204) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537345157) (lf 1144001175226703902) (lf 10537345157) (lf 10537345157)) (node (lf 12416639145) (lf 9150548923247225389096) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 1157516374034399258) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702429936701104218) (lf 945840589646282774) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 52228882915351) (lf 7379454313390888255504) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325167) (lf 8043744286519220420662) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 1108000967859552338) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 9224119724561060380708) (lf 3244301) (lf 3244301))) (node (node (lf 89462576903014139050622984) (lf 7379409283991684235292) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127008023044231) (lf 8855401038958056620110) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 9224254817156718952456) (lf 16577781959) (lf 16577781959)) (lf 3473729))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (node (lf 97318121824421) (lf 8043492070646436053020) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 9150566958536455831630) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 9076743914961557405704) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 11879702673) (lf 7527109338470707314718) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 725164211797442572) (lf 7583965201) (lf 7583965201)) (node (lf 136905641320629) (lf 693632409685639182) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14295670937) (lf 981879282806915107) (lf 14295670937) (lf 14295670937)) (node (lf 16711622837) (lf 9371927866530652176424) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 1157540563290570778) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067032763) (lf 747687700647411734) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798358) (lf 7379517363785671557136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499769) (lf 9150666024534118629430) (lf 499769) (lf 499769)) (node (lf 6376054863) (lf 1157560359734657128) (lf 6376054863) (lf 6376054863)) (node (lf 3408145) (lf 9224254832549881741348) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 7379517370382741323804) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 9371927891819419615318) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063144) (lf 747674506507763724) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918828891648401540) (lf 3375485) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16241868982) (lf 8855364983772758523934) (lf 16241868982) (lf 16241868982)) (node (lf 185823505596499) (lf 1157559254048997388) (lf 185823505596499) (lf 185823505596499)) (node (lf 69826975031351) (lf 9002704740385986658318) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047979033067543) (lf 1144016568389681187) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16845889723) (lf 7600878309163263246382) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 945846092506480676) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 1099005860212703254) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319057) (lf 9372062961325334003728) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 8043744288718243676218) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 9224002615577585745928) (lf 761945) (lf 761945)) (node (lf 3277083) (lf 7748524314949199642662) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 13745036271621) (lf 13745036271621)) (node (lf 11611185293) (lf 8043699236229295472668) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 141300398063649) (lf 1679437) (lf 1679437)) (node (lf 131956697825452) (lf 7231862344203410636812) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 113809185431687) (lf 774698303698001936) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443187381) (lf 8855220874082240544808) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530437) (lf 1157533965415399438) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805189939383) (lf 9076545759876487626766) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 50029859659787) (lf 1144031961552699427) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107381) (lf 9371900848231422787630) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1157552658723962918) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 9224119719063502241818) (lf 1056881) (lf 1056881))) (node (node (lf 1026919682631073957) (lf 7527028270378879615000) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1459208065542299652) (lf 8855365006862502707272) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1777873) (lf 945830694041600008) (lf 1777873) (lf 1777873)) (node (lf 3326247) (lf 8560235114981610897478) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261111941) (lf 3211631) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819226767) (lf 7895963155152276619294) (lf 12819226767) (lf 12819226767)) (node (lf 6375989263) (lf 882794046778015752) (lf 6375989263) (lf 6375989263)) (node (lf 16443662547) (lf 8560172032700990390284) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849072140) (lf 981891931620196380) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 7896107275837910876200) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 141300532297750) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238745) (lf 9224317870850037137422) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1286173) (lf 5829873768000938803216) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 9372026952319524274228) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 1157540566243360838) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 9076843004048964386842) (lf 3350935) (lf 3350935))) (node (node (lf 127005875298439) (lf 9371900836136794882072) (lf 127005875298439) (lf 127005875298439)) (node (lf 179225630408775) (lf 9298276015816687157320) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638241477) (lf 9076536749378697986056) (lf 15638241477) (lf 15638241477)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 9371657643955939688476) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259986953) (lf 9298239990318203011150) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551554600) (lf 639588114377064460) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 42333143965709) (lf 3408249) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 8043618172535514284062) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 747686058225090572) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 891790796242731022) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295670917) (lf 981880382318559267) (lf 14295670917) (lf 14295670917)) (node (lf 1531963) (lf 9298275998224501112872) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1107974029354909722) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513274) (lf 1107975676205760534) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 855771900802187406) (lf 8043618164838932889616) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1056825) (lf 8043681238323460374586) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 1126035157578367094) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 9224263839749136498724) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 12483674284) (lf 7379535384781250838556) (lf 12483674284) (lf 12483674284)) (node (lf 7969930299079227113608) (lf 9372081014206750490710) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 1044912086343401484) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 17043571204107) (lf 3473789) (lf 17043571204107) (lf 17043571204107)) (node (lf 1387172460931514421) (lf 8043744273325080887326) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 133605361377491) (lf 1157562552583929868) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672243) (lf 7231862345302922264590) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10330573028833030774806) (lf 954875284275494988) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16845856923) (lf 8043618181331607306286) (lf 16845856923) (lf 16845856923)) (node (lf 6241869907) (lf 1157559255659610148) (lf 6241869907) (lf 6241869907)) (node (lf 115457138711704186634616894) (lf 7305649328194964455450) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29140078370853) (lf 6862891440528599253016) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105521) (lf 9150566947541339553850) (lf 2105521) (lf 2105521)) (node (lf 1056849) (lf 7231763262812585050120) (lf 1056849) (lf 1056849)) (node (lf 3490077) (lf 9002956955159259398182) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417357) (lf 8043744272225569259548) (lf 1417357) (lf 1417357)) (node (lf 14027432077) (lf 137449759055994) (lf 14027432077) (lf 14027432077)) (node (lf 8523751471) (lf 9002749775282748817420) (lf 8523751471) (lf 8523751471))) (node (node (lf 113811198828687) (lf 927820693310300176) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772698647) (lf 7896026211044618059816) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 1157552657113350158) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150697582724241866934) (lf 8560172033800502018062) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10404368998033204142090) (lf 1144034160575987747) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685058221) (lf 8855419035764380090414) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 891820483057057825) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105585) (lf 9076680874462378754074) (lf 2105585) (lf 2105585))) (node (node (lf 1368103) (lf 7379481339386699038744) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 9371900862525073948744) (lf 112713432342661) (lf 112713432342661)) (node (lf 1712289) (lf 6125012661583527231496) (lf 1712289) (lf 1712289)) (node (lf 3506473) (lf 9224416987425234813010) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110512261243017) (lf 3342703) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719405) (lf 8043555122140730982430) (lf 3288719405) (lf 3288719405)) (node (lf 999913480378695822) (lf 945844441561317384) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2023667) (lf 8560181039900245147660) (lf 2023667) (lf 2023667))) (node (node (lf 97316511015049) (lf 837756396002107422) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639465) (lf 8043708250025619996712) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 141303619682326) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302006923448) (lf 9076897040647423164430) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10478164998020239958028) (lf 8043483056850111528976) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325103) (lf 8855337975369133785142) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 1107994370789785670) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 9224480007033692536858) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981128999046) (lf 9372080980121890029592) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007486189767) (lf 8043735291414593568844) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876133) (lf 7748380183268449107976) (lf 1876133) (lf 1876133)) (lf 3473719)))) (node (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 6862963500321660567580) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 9371909876321398472788) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 7231763265011608305676) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550856885) (lf 9371783745845017919518) (lf 12550856885) (lf 12550856885)) (node (lf 16174948553) (lf 891801246301208588) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618382004) (lf 1107963581577740302) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 116560313385092) (lf 981891933230809140) (lf 116560313385092) (lf 116560313385092)) (node (lf 1414197357364871227) (lf 7896107278036934131756) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8120901657) (lf 747687700647411745) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 1098969576328445974) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 9371846788543219826704) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 9371846811632964010042) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 5682227753418909384712) (lf 14967038159) (lf 14967038159)) (node (lf 3326231) (lf 9224471005331995918372) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9597689991) (lf 3277139) (lf 9597689991) (lf 9597689991)) (node (lf 1523886) (lf 8043618171436002656284) (lf 1523886) (lf 1523886)) (node (lf 5302231051) (lf 9298276025712291807322) (lf 5302231051) (lf 5302231051)) (node (lf 16980517037) (lf 6125012663782550487052) (lf 16980517037) (lf 16980517037))) (node (node (lf 43432789811215) (lf 3383707) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 9371927861033094037534) (lf 16443187381) (lf 16443187381)) (node (lf 1089990970954113218) (lf 738668406630522894) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204444672215) (lf 9002749776382260445198) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 972878685320454280) (lf 963883583041880142) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124061) (lf 9150485876150976970798) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195803) (lf 1125990075454144548) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153061709118619838) (lf 9076536759274302636058) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10773132750418740527108) (lf 8043483061248158040088) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630403) (lf 9298239979323086733370) (lf 1630403) (lf 1630403)) (node (lf 1827033) (lf 9002650693891923230728) (lf 1827033) (lf 1827033)) (node (lf 3195173) (lf 9076897053841562697766) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92918464454791) (lf 3260771) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 9371927859933582409756) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 1157503178686709768) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 201218144714798) (lf 7305658327697637818380) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 927837191354318991) (lf 981868287690563608) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639143) (lf 9371765736944066543656) (lf 12416639143) (lf 12416639143)) (node (lf 16443449557) (lf 1157562552718147598) (lf 16443449557) (lf 16443449557)) (node (lf 66528440393833) (lf 7748524301755060109326) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120407194837147) (lf 1144046259834699888) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091037) (lf 9372080992216517935150) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 945863684692525124) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 9002902905366661087258) (lf 3219847) (lf 3219847))) (node (node (lf 1324087979945549858) (lf 8043618169236979400728) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 8412670172896167502018) (lf 9298122893429356281928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 8559982879317617229832) (lf 1990885) (lf 1990885)) (lf 3506477))) (node (node (node (lf 7379454317793297612932) (lf 3457393) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288703017) (lf 8043564129339985739806) (lf 3288703017) (lf 3288703017)) (node (lf 122059683840142) (lf 1098966828892192776) (lf 122059683840142) (lf 122059683840142)) (node (lf 2007157) (lf 9002956940865608237068) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850316) (lf 981891931754414110) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 9371873823335123632168) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 738678859909857306) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 747682203089190934) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1302559) (lf 7526983229984559317008) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 7896134305132256542774) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1044950573076250706) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 8560036937906308562980) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241189) (lf 6641539521041959993372) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023109831) (lf 9372062994310682837068) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 7748515291257270468616) (lf 16577798375) (lf 16577798375)) (lf 3375425)))) (node (node (node (node (lf 4630618117) (lf 3490121) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 8043564128240474112028) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 9372081013107238862932) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 9002650696090946486284) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 12483739828) (lf 9371846796239801221150) (lf 12483739828) (lf 12483739828)) (node (lf 50033618231379) (lf 945832896219463692) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 7231817309306648477710) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 1144021519950659638) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845873339) (lf 9372062976718496792620) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 882795697723179044) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227422780) (lf 1107993268392067094) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270353) (lf 9150512881256066826256) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 8043708259921224646714) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 7305541231908302716936) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 8560172046994641551398) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (node (lf 11879686309) (lf 9371783744745506291740) (lf 11879686309) (lf 11879686309)) (node (lf 1486237360290627594) (lf 9372081028500401651824) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 15369609389) (lf 8559982881516640485388) (lf 15369609389) (lf 15369609389))) (node (node (lf 9961593105863934074890) (lf 112163272884259) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1482917) (lf 7379472340983537303592) (lf 1482917) (lf 1482917)) (node (lf 64327672045637) (lf 747675612126429198) (lf 64327672045637) (lf 64327672045637)) (node (lf 135805995245751) (lf 7305658328797149446158) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50029859676187) (lf 1144027563506122787) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107765) (lf 8855364992568851546158) (lf 8389107765) (lf 8389107765)) (node (lf 8255135771) (lf 1157533967026012198) (lf 8255135771) (lf 8255135771)) (node (lf 2105473) (lf 7748380193164053757978) (lf 2105473) (lf 2105473))) (node (node (lf 125906229469349) (lf 7895918115857467949080) (lf 125906229469349) (lf 125906229469349)) (node (lf 42336097181701) (lf 9150503904843137646664) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810649) (lf 738665108095549448) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 9224263857341322543172) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261111943) (lf 3211625) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702695) (lf 6715371534432717832222) (lf 11879702695) (lf 11879702695)) (node (lf 647239) (lf 738678858701897736) (lf 647239) (lf 647239)) (node (lf 16175145137) (lf 9076545758776975998988) (lf 16175145137) (lf 16175145137))) (node (node (lf 26939175854093) (lf 774704900767768604) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388711) (lf 9150422822457658785832) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 90168610816022) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 9224263827654508593166) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 119857371906203) (lf 1144052856904466556) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341883) (lf 9371864822732938641460) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 1157560357318737988) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 9002956948562189631514) (lf 3285391) (lf 3285391))) (node (node (lf 127005875314855) (lf 9371846792941266337816) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 9298140907827865796680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851)) (lf 3440943))) (node (node (node (lf 1812045835) (lf 3178869) (lf 1812045835) (lf 1812045835)) (node (lf 7583703081) (lf 7379517371482252951582) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 1125988426656464904) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 9076842996352382992396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147990681) (lf 981877083783626787) (lf 12147990681) (lf 12147990681)) (node (lf 12416639129) (lf 9298122875837170237480) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176198) (lf 882794047985975322) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1702429936701104186) (lf 1044919782924828694) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 34636696870927) (lf 7895963147455695224848) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325151) (lf 9371909859828724056118) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 1157560358258262098) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 7305793448880598712356) (lf 3211535) (lf 3211535))) (node (node (lf 89464347826477860678582308) (lf 7526983236581629083676) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486466157489772093634) (lf 9150548944137946316878) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 7748524298456525225992) (lf 16577781927) (lf 16577781927)) (lf 3506497))))) (node (node (node (node (node (lf 286731) (lf 3227973) (lf 286731) (lf 286731)) (node (lf 101716168335525) (lf 8855148809891132719132) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9298140911126400680014) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 9224317867551502254088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 7600896314765679738910) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 1157509776025010188) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576181) (lf 738668406630432782) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147990661) (lf 981891932693938220) (lf 12147990661) (lf 12147990661)) (node (lf 12416524441) (lf 9150666016837537234984) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 1044923634571608090) (lf 5973401685) (lf 5973401685)) (node (lf 140204578660539) (lf 882795691481792534) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550798350) (lf 7896026197850478526480) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499761) (lf 9372026953419035902006) (lf 499761) (lf 499761)) (node (lf 8523604055) (lf 1157562558757945448) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 7748524313849688014884) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 7896026204447548293148) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 9150666042126304673878) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 882782497342144524) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918828892453732493) (lf 3391869) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 9150512888952648220702) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 1107974028415385612) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923153974) (lf 9076491716680959082510) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1252047979033116695) (lf 981894675969933347) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1532059) (lf 7896026214343152943150) (lf 1532059) (lf 1532059)) (node (lf 14564270233) (lf 1044925284308811812) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 1108013059601661974) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 9372080975723843518480) (lf 303139) (lf 303139)) (node (lf 1515681) (lf 9298122885732774887482) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 639585915353808904) (lf 761937) (lf 761937)) (node (lf 3391773) (lf 9002902911963730853926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417381) (lf 8043708243428550230044) (lf 1417381) (lf 1417381)) (node (lf 5167947789) (lf 141302814277665) (lf 5167947789) (lf 5167947789)) (node (lf 138554572898476) (lf 7305649320498383061004) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113811198713999) (lf 783705503086960656) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058213) (lf 9150368779262130241576) (lf 12685058213) (lf 12685058213)) (node (lf 14564368595) (lf 945844441963970574) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957968363734) (lf 9224119712466432475150) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 50031738740763) (lf 1080983764853276707) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 8855401021365870575662) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 1157559255793827878) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105599) (lf 7305793443383040573466) (lf 2105599) (lf 2105599))) (node (node (lf 1026915284316102788) (lf 7600815246673852039192) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1459212463588810756) (lf 9150512912042392404040) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105561) (lf 1107960283042856968) (lf 2105561) (lf 2105561)) (node (lf 3375401) (lf 9224317901636362715206) (lf 3375401) (lf 3375401)))) (node (node (node (lf 92919001391241) (lf 3244399) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015105872015) (lf 8043537107742221467678) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 1157532865501102088) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007283) (lf 9002893890470824935436) (lf 2007283) (lf 2007283))) (node (node (lf 82209907429036952849072136) (lf 774706000279396382) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655849) (lf 9150485872852442087464) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003799) (lf 141301337702422) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812360920) (lf 9003056021156922195982) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 33537051025421) (lf 6198808649475800924176) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 9372062981116543303732) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 1044943976006484038) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 9224416956638909235226) (lf 3416479) (lf 3416479))) (node (node (lf 819750800968704134) (lf 8043744270026546003992) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 179226167279687) (lf 9372062992111659581512) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638241445) (lf 9224110701968642834440) (lf 15638241445) (lf 15638241445)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 6862945485923151052828) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 9372026966613175435342) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361843598065704) (lf 5682236762817187397644) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 42334217707533) (lf 3424633) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653521) (lf 8855274911780210950174) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 1157516373094875148) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 945833992576483342) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 98966516727940) (lf 1080959575597105187) (lf 98966516727940) (lf 98966516727940)) (node (lf 67624059232283) (lf 9372062974519473537064) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 1157560354500165658) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663316666) (lf 1125990074983677974) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 999903581619609754) (lf 7600959357463881646096) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1056817) (lf 8855337977568157040698) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 1157562559697469558) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 9076743930354720194596) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1351813) (lf 3162451) (lf 1351813) (lf 1351813)) (node (lf 12483674284) (lf 7527109337371195686940) (lf 12483674284) (lf 12483674284)) (node (lf 8560262142083443769480) (lf 9150666044325327929434) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980517093) (lf 1098955282677153804) (lf 16980517093) (lf 16980517093))) (node (node (lf 25839664226315) (lf 3506557) (lf 25839664226315) (lf 25839664226315)) (node (lf 1387172460663054372) (lf 8855419026968287068190) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 981902380739748034) (lf 141296773808142) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905775538391) (lf 7305649321597894688782) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84628054252200188107210760) (lf 981896874993221667) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 9371783754641110941742) (lf 1548349) (lf 1548349)) (node (lf 51133398278171) (lf 1157560355171254308) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578889951) (lf 7748371185964799000602) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10773132750418941878306) (lf 7379400274593406222360) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105505) (lf 9298140900131284402234) (lf 2105505) (lf 2105505)) (node (lf 663585) (lf 7305550239107557474312) (lf 663585) (lf 663585)) (node (lf 3359007) (lf 9224317884044176670758) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152083120300036) (lf 3162467) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 97318390243469) (lf 8855419025868775440412) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 725156514947497992) (lf 121509793800333) (lf 121509793800333)) (node (lf 7583948847) (lf 9076536751577721241612) (lf 7583948847) (lf 7583948847))) (node (node (lf 783713206245908614) (lf 963849490866135056) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424633159703) (lf 8043600163634562908200) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916741) (lf 1157559254183215118) (lf 14295916741) (lf 14295916741)) (node (lf 9372063017957162926262) (lf 9002893891570336563214) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10404369013426366930954) (lf 1144034165206794330) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685058205) (lf 9371927869829187059758) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967399051418) (lf 891820489163980868) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3162371) (lf 9224254827052323602458) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 7379517368183718068248) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 8043744296414825070664) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445732885817342951584) (lf 7231817306008113594376) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375405))) (node (node (node (lf 6198790635083801870468) (lf 3375473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719401) (lf 6862972508620426952734) (lf 3288719401) (lf 3288719401)) (node (lf 114363102445710) (lf 1157540562082611208) (lf 114363102445710) (lf 114363102445710)) (node (lf 16846315731) (lf 9002902897670079692812) (lf 16846315731) (lf 16846315731))) (node (node (lf 97316510998665) (lf 878304192522305566) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639449) (lf 8855364989270316662824) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 141303753916438) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854496202495295672) (lf 9224470993237368012814) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537361549) (lf 6346391609265000529936) (lf 10537361549) (lf 10537361549)) (node (lf 12819325087) (lf 9150485880549023481910) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 1157560357452955718) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 7231871364596804927524) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652230) (lf 6198817663272125448220) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113812943986823) (lf 9150539935839179931724) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547845) (lf 9002758780282980319240) (lf 16443547845) (lf 16443547845)) (lf 3391803)))) (node (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289445) (lf 8043555121041219354652) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614661) (lf 9371927890719907987540) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899561) (lf 7305550241306580729868) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95117487743109) (lf 3539321) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308953269) (lf 7600959365160463040542) (lf 16308953269) (lf 16308953269)) (node (lf 14027399313) (lf 1157533965281181708) (lf 14027399313) (lf 14027399313)) (node (lf 9150688575524852891828) (lf 1125977980355657742) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 116560313417860) (lf 1144013269854748707) (lf 116560313417860) (lf 116560313417860)) (node (lf 11585104751533025091610) (lf 9150485875051465343020) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384981) (lf 747687708901818404) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025499227619420) (lf 1125991174495322134) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270367) (lf 7822338300747308433424) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 7822338323837052616762) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 6051162634893771505672) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 9224480012531250675748) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3293523) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 8855274910680699322396) (lf 1417261) (lf 1417261)) (node (lf 6107537419) (lf 9372063002007264231514) (lf 6107537419) (lf 6107537419)) (node (lf 16174915757) (lf 7231817308207136849932) (lf 16174915757) (lf 16174915757))) (node (node (lf 43433863553039) (lf 3539327) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 9372026940224896368670) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 738678859104550926) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 9076536752677232869390) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1269787) (lf 981897974504865827) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 9371846805035894243374) (lf 8389107771) (lf 8389107771)) (node (lf 8255135827) (lf 1157562554194542628) (lf 8255135827) (lf 8255135827)) (node (lf 9445881521099733975230) (lf 9224110711864247484442) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413531813) (lf 6198817661073102192664) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 9372026955618059157562) (lf 1728707) (lf 1728707)) (node (lf 1827025) (lf 9076437670186895654920) (lf 1827025) (lf 1827025)) (node (lf 3309861) (lf 9224471006431507546150) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110510650499207) (lf 3309923) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719399) (lf 9372026939125384740892) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 88519813021704) (lf 1695823) (lf 1695823)) (node (lf 201219084238894) (lf 7748380185467472363532) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 927837191354310790) (lf 1143997876691820568) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16577405111) (lf 7379535391378320605224) (lf 16577405111) (lf 16577405111)) (node (lf 14832804037) (lf 88521021014038) (lf 14832804037) (lf 14832804037)) (node (lf 66528440393817) (lf 8560181040999756775438) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120409073885339) (lf 1144050653250650147) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 9371765743541136310324) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 1044942876494856260) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 9076689881661633511450) (lf 3227907) (lf 3227907))) (node (node (lf 1324087980348203042) (lf 7896107267041817853976) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7822338331541218279556) (lf 9371909869724328706120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 9002704737087451774984) (lf 1876163) (lf 1876163)) (lf 3522861))) (node (node (node (lf 7379454317793767399558) (lf 3482023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288702993) (lf 6862999530218191224862) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 1157559253780561928) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 9076743917160580661260) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850312) (lf 1080950779503992862) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 8043744278822639026216) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 738675009941438490) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727731871803) (lf 882790193923571734) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 17044242358287) (lf 7895918111459421437968) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325175) (lf 9150512902146787754038) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1157552661676752978) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 9002758795676143108132) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241161) (lf 6715326497336932417564) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211393151111) (lf 9372081008709192351820) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 8560172030501967134728) (lf 15638257863) (lf 15638257863)) (lf 3408193)))) (node (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 6862999529118679597084) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 8855419057754612645974) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 9076437672385918910476) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552966797) (lf 3244411) (lf 112711552966797) (lf 112711552966797)) (node (lf 133053390700724) (lf 7822338308443889827870) (lf 133053390700724) (lf 133053390700724)) (node (lf 1522266157846528083) (lf 1157540562351046668) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511255) (lf 7305604285601620901902) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447000599) (lf 981886979388424227) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107355) (lf 9372080991117006307372) (lf 12685107355) (lf 12685107355)) (node (lf 14564368585) (lf 1157532867380150308) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025498824769596) (lf 1126007667169984534) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319071) (lf 9371873810140984098832) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 9298086856935755857978) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 7748263089678137262088) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 9002893904764476096550) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 11879686285) (lf 8043681221830785957916) (lf 11879686285) (lf 11879686285)) (node (lf 181424653697034) (lf 9372081032898448162936) (lf 181424653697034) (lf 181424653697034)) (node (lf 16980222125) (lf 9002704739286475030540) (lf 16980222125) (lf 16980222125))) (node (node (lf 9961593105864873598986) (lf 119859854393379) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16443154597) (lf 7379481348182792060968) (lf 16443154597) (lf 16443154597)) (node (lf 12544200349672429731908) (lf 1157516373229092878) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310323415) (lf 7748380186566983991310) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 50029725442059) (lf 981902372551442467) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094009373) (lf 9150512897748741242926) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 945847192018108454) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056895) (lf 8560036932408750424090) (lf 1056895) (lf 1056895))) (node (node (lf 99517413499013) (lf 8043492068447412797464) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128261) (lf 9371864833728054919240) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810641) (lf 747672307484508168) (lf 1810641) (lf 1810641)) (node (lf 3227943) (lf 9076743947946906239044) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92918464454789) (lf 3260777) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702671) (lf 6862945487022662680606) (lf 11879702671) (lf 11879702671)) (node (lf 5302181903) (lf 1157515273314795528) (lf 5302181903) (lf 5302181903)) (node (lf 1153054011328954544) (lf 9224119711366920847372) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 44531361898509) (lf 878304192388087836) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 9297996775047603634216) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587159) (lf 91270269943830) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955257345633878072) (lf 8560235084195285319694) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 981886983952629915) (lf 7379382255796850196496) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309039) (lf 9371873829932193398836) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1126007669787672644) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 9076743924857162055706) (lf 3293443) (lf 3293443))) (node (node (lf 127004935774343) (lf 7822338305145354944536) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 9371927884122838220872) (lf 1630279) (lf 1630279)) (node (lf 133056343867586) (lf 7231862342004387381256) (lf 133056343867586) (lf 133056343867586)) (lf 3457327))) (node (node (node (lf 106507) (lf 3309941) (lf 106507) (lf 106507)) (node (lf 7583703057) (lf 7896026205547059920926) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 725157614727577612) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768820) (lf 9224416948942327840780) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14295474329) (lf 981891932425502760) (lf 14295474329) (lf 14295474329)) (node (lf 16711622839) (lf 8855419032465845207080) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 891801247240732698) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1702428837122097210) (lf 1098962979258581014) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 52228882915343) (lf 7379472327789397770256) (lf 52228882915343) (lf 52228882915343)) (node (lf 516157) (lf 8855419040162426601526) (lf 516157) (lf 516157)) (node (lf 6376087631) (lf 1126015366369067090) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 7748515306650433257508) (lf 3244303) (lf 3244303))) (node (node (lf 89464347790445215167578120) (lf 7600770212876601507868) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 7896134315035445444742) (lf 9298122896727891165262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 9076689871766028861448) (lf 15503777959) (lf 15503777959)) (lf 3522881))))) (node (node (node (node (node (lf 141839281766404) (lf 3293509) (lf 141839281766404) (lf 141839281766404)) (node (lf 92919941079177) (lf 9150296715071022415900) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 9371927887421373104206) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 9003056017858387312648) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 15944059559941) (lf 3309943) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879686313) (lf 7822257243650597011486) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 738678858970333196) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 747675606019391502) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295474309) (lf 927837185984806947) (lf 14295474309) (lf 14295474309)) (node (lf 16711622825) (lf 9298239969427482083368) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 1157552657918656538) (lf 8120901719) (lf 8120901719)) (node (lf 138005018534075) (lf 891802890870751254) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 86441664369572614550765582) (lf 9371765723749927010320) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499745) (lf 9372062982216054931510) (lf 499745) (lf 499745)) (node (lf 6375989279) (lf 1157560360539963508) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 9002902910864219226148) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1155205) (lf 3342667) (lf 1155205) (lf 1155205)) (node (lf 8560118009301034107016) (lf 8043600157037493141532) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595131529) (lf 9372026971011221946454) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150634525732254580904) (lf 891789696731103244) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828892453707908) (lf 3416479) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1387141674337476644) (lf 9371873817837565493278) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 133605092925651) (lf 1157560353560641548) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684412239320891446) (lf 9224065669270903930894) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1253401) (lf 981894683016511560) (lf 1253401) (lf 1253401)) (node (lf 2056379) (lf 9150404811357684154414) (lf 2056379) (lf 2056379)) (node (lf 16711884953) (lf 1157552658589745188) (lf 16711884953) (lf 16711884953)) (node (lf 8523833463) (lf 6125057707475405668378) (lf 8523833463) (lf 8523833463))) (node (node (lf 319523) (lf 5829873772398985314328) (lf 319523) (lf 319523)) (node (lf 2105529) (lf 9371909862027747311674) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 6051171642093026263048) (lf 729169) (lf 729169)) (node (lf 3440925) (lf 9224263840848648126502) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992653) (lf 8043735265026314502172) (lf 12684992653) (lf 12684992653)) (node (lf 12249052440094493409292) (lf 141303619682337) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 138553767592108) (lf 7748371178268217606156) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 96217938911367) (lf 900799095143424016) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443154597) (lf 9371729708147047514152) (lf 16443154597) (lf 16443154597)) (node (lf 121510330785989) (lf 1157540562485264398) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372063017957968363702) (lf 7305793436785970806798) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50031738707979) (lf 1117012562409111587) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107357) (lf 9150548926545760272430) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051474) (lf 1157560355305472038) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105597) (lf 7748515301152875118618) (lf 2105597) (lf 2105597))) (node (node (lf 1026919682362613892) (lf 7895963151853741735960) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1459212463857246212) (lf 9298086864632337252424) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777825) (lf 1125974681820774408) (lf 1777825) (lf 1777825)) (node (lf 3424553) (lf 9003056051943247773766) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (node (lf 855780697969049742) (lf 6862963501421172195358) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439662223) (lf 891801246032773128) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846348531) (lf 9076680866765797359628) (lf 16846348531) (lf 16846348531))) (node (node (lf 82209907429036952849055752) (lf 783713199668355102) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 9371846801737359360040) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907527) (lf 127554154201110) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812360888) (lf 9076842997451894620174) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237069837) (lf 6862891436130552741904) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 9372080995515052818484) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 1157552660871446598) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 9076897047244492931098) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981531660455) (lf 9372026936926361485336) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 179226167328839) (lf 9372081006510169096264) (lf 179226167328839) (lf 179226167328839)) (node (lf 2007269) (lf 7231871349203642138632) (lf 2007269) (lf 2007269)) (lf 3408183)))) (node (node (node (node (lf 13020217476) (lf 3227975) (lf 13020217476) (lf 13020217476)) (node (lf 128105521160359) (lf 7379454319987958022172) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877828) (lf 9372062995410194464846) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803303) (lf 6051171644292049518604) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 9150422816960100646942) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 882794047046451212) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618513108) (lf 1044913185855029262) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 116558702772356) (lf 1144009971319816227) (lf 116558702772356) (lf 116558702772356)) (node (lf 67624193450011) (lf 9372080988917983051816) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901705) (lf 1125988427864424474) (lf 8120901705) (lf 8120901705)) (node (lf 1135045111048782010) (lf 882796790993436694) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 8191210140627843104910) (lf 7896107262643771342864) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788214909369626001440) (lf 9150485882748046737466) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 5239505895649074839560) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 9224317882944665042980) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1613957) (lf 3195219) (lf 1613957) (lf 1613957)) (node (lf 1425580) (lf 7600896313666168111132) (lf 1425580) (lf 1425580)) (node (lf 8560262142083443753096) (lf 9298239996915272777818) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175112365) (lf 1107962482066112524) (lf 16175112365) (lf 16175112365))) (node (node (lf 43431850270731) (lf 3539325) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416622757) (lf 9150566932148176764958) (lf 12416622757) (lf 12416622757)) (node (lf 1089988771796639938) (lf 725164211931660302) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136905775538359) (lf 7748371179367729233934) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10330573028833030774792) (lf 1144026463994478627) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124085) (lf 7600959373956556062766) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 1125990074983677985) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578693311) (lf 8560027925209495666714) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10773096719422698307588) (lf 7526974227183351070744) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9445588753034933305504) (lf 9371927876426256826426) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 7748272096877392019464) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490079) (lf 9003056034351061729318) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083657170948) (lf 3195235) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915460010125) (lf 9150566931048665137180) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931085) (lf 1157502079175065608) (lf 13758931085) (lf 13758931085)) (node (lf 8523472943) (lf 9224110704167666089996) (lf 8523472943) (lf 8523472943))) (node (node (lf 927828394321764486) (lf 981863889644052496) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11437260579666835849238) (lf 8855256902879259574312) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16443416787) (lf 1157560353694859278) (lf 16443416787) (lf 16443416787)) (node (lf 9372058511608756486326) (lf 9076680867865308987406) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10404369013426501148682) (lf 1135039055815114787) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091061) (lf 9150666020136072118318) (lf 16980091061) (lf 16980091061)) (node (lf 1126020867820241050) (lf 891820487016497220) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3187075) (lf 7748524308352129875994) (lf 3187075) (lf 3187075))) (node (node (lf 10846928735012546469922) (lf 9371765728147973521432) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 125907571875973) (lf 8855401035659521736776) (lf 125907571875973) (lf 125907571875973)) (node (lf 2900002) (lf 7305604282303086018568) (lf 2900002) (lf 2900002)) (lf 3391789))) (node (node (node (lf 7379382255801213173892) (lf 3408241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719377) (lf 7379481342685233922078) (lf 3288719377) (lf 3288719377)) (node (lf 122059751022734) (lf 1044923633363648520) (lf 122059751022734) (lf 122059751022734)) (node (lf 2056435) (lf 9076689873965052117004) (lf 2056435) (lf 2056435))) (node (node (lf 6493974569610265067656) (lf 927828389891694622) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639541) (lf 9150512894450206359592) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 137449758998550) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 9224480000436622770190) (lf 2056315) (lf 2056315))) (node (node (lf 14832345229) (lf 6862900443329807499280) (lf 14832345229) (lf 14832345229)) (node (lf 17114325179) (lf 9371846809433940754486) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 1126008769299300422) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 7305658340891777351716) (lf 3178761) (lf 3178761))) (node (node (lf 1384489) (lf 6346391615862070296604) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 9371900864724097204300) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 9224119709167897591816) (lf 16443547813) (lf 16443547813)) (lf 3506491)))) (node (node (node (node (lf 4630585349) (lf 3408201) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 9297933718055750565916) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125765) (lf 9372026969911710318676) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474212521) (lf 7748272099076415275020) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308986037) (lf 8043681222930297585694) (lf 16308986037) (lf 16308986037)) (node (lf 16174948497) (lf 945832893064945676) (lf 16174948497) (lf 16174948497)) (node (lf 9298262528114529304756) (lf 6051225688587089690638) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087519273092) (lf 981884780365135907) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1548475) (lf 8043708252224643252268) (lf 1548475) (lf 1548475)) (node (lf 14564384969) (lf 747687706754334756) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227619388) (lf 891820483057057814) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270365) (lf 8043708236831480463376) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 8043699252721969889338) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 6124949611188743929864) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 7305793449980110340134) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3342675) (lf 13355786375) (lf 13355786375)) (node (lf 11068316686594672459788) (lf 9150422815860589019164) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107553803) (lf 9298276037806919712880) (lf 6107553803) (lf 6107553803)) (node (lf 16980418765) (lf 7305604284502109274124) (lf 16980418765) (lf 16980418765))) (node (node (lf 43433863667727) (lf 107212047671312) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548469) (lf 9372062969021915398174) (lf 1548469) (lf 1548469)) (node (lf 64327135158341) (lf 738668412871671822) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775440055) (lf 9224110705267177717774) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 17044376608779) (lf 981897981551394894) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094074925) (lf 7896134300734210031662) (lf 4094074925) (lf 4094074925)) (node (lf 6107586587) (lf 1157532867514368038) (lf 6107586587) (lf 6107586587)) (node (lf 1153061709118423230) (lf 7231871359099246788634) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 95119098552453) (lf 6862900447727854010392) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 9298276008120105762874) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 9224011622776840503304) (lf 2105567) (lf 2105567)) (node (lf 3326245) (lf 9224480013630762303526) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92919001325703) (lf 3342691) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154436111) (lf 9372062967922403770396) (lf 3154436111) (lf 3154436111)) (node (lf 5436465223) (lf 141296371154952) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 8560036924712169029644) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 711654505380560924) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 8043618178033072422952) (lf 12819292327) (lf 12819292327)) (node (lf 16443416773) (lf 141297579147286) (lf 16443416773) (lf 16443416773)) (node (lf 66528440393785) (lf 9002902898769591320590) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 120409073901723) (lf 1144050657881211000) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 8043618184630142189620) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 1157552660737228868) (lf 8389369947) (lf 8389369947)) (node (lf 3252619) (lf 9224263834251578359834) (lf 3252619) (lf 3252619))) (node (node (lf 100617059377319) (lf 8043681219631762702360) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 8855419050058031251528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 9076491713382424199176) (lf 1990887) (lf 1990887)) (lf 3359023))) (node (node (node (lf 7379454317793767399556) (lf 3506545) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703085) (lf 8043591150937750011934) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 1107974028146950152) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 9224317869750525509644) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252833928) (lf 1134993975837745182) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 8855401018067335692328) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 747686059164614682) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 891797393312530454) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 34636696870935) (lf 8043492064049366286352) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819226783) (lf 9371900852629469298742) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 1157559258746617938) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 9076545771971115532324) (lf 3178765) (lf 3178765))) (node (node (lf 57727112224777) (lf 6862900449926877265948) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007486173319) (lf 8043744299713359953998) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257831) (lf 9076680864566774104072) (lf 15638257831) (lf 15638257831)) (lf 3440961)))) (node (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 8043591149838238384156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 9150566962934502342742) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835670185) (lf 693631310174011404) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 774704907479523460) (lf 3277179) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16241836212) (lf 8043699237328807100446) (lf 16241836212) (lf 16241836212)) (node (lf 185823237144659) (lf 1044923633632083980) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511223) (lf 7748326143371455447054) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447049751) (lf 981891933633462330) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564859) (lf 7600869301964008489006) (lf 1564859) (lf 1564859)) (node (lf 16711885013) (lf 891802896977936420) (lf 16711885013) (lf 16711885013)) (node (lf 16980599029) (lf 945864778902454294) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319069) (lf 9371900831738748370960) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 9371873833230728282170) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 9002641686692668473352) (lf 778333) (lf 778333)) (node (lf 3195163) (lf 9076680881059448520742) (lf 3195163) (lf 3195163)))) (node (node (node (lf 891803995215036551) (lf 3375457) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1450157) (lf 9371846795140289593372) (lf 1450157) (lf 1450157)) (node (lf 181425459003402) (lf 88520082333708) (lf 181425459003402) (lf 181425459003402)) (node (lf 138554573095116) (lf 9076491715581447454732) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 87420906365063) (lf 702640709056036880) (lf 87420906365063) (lf 87420906365063)) (node (lf 2007221) (lf 7600842277067709333544) (lf 2007221) (lf 2007221)) (node (lf 12544308438262711230546) (lf 882794047180668942) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204310323383) (lf 8560036925811680657422) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 50031738724379) (lf 981902379597906006) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107757) (lf 9298086850338686091310) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439131) (lf 1157540564095877158) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 9002758790178584969242) (lf 1056893) (lf 1056893))) (node (node (lf 125906229502117) (lf 6715371531134182948888) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459212463857270853) (lf 7896134315027861192776) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105565) (lf 882780298318888968) (lf 2105565) (lf 2105565)) (node (lf 3260711) (lf 9224317900536851087428) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110510650499205) (lf 3309929) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226791) (lf 7379454321087469649950) (lf 12819226791) (lf 12819226791)) (node (lf 647183) (lf 747686057956655112) (lf 647183) (lf 647183)) (node (lf 16577896691) (lf 7305793435686459179020) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 918820090991108124) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974287311014) (lf 9371783751342576058408) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232641470487) (lf 141298384551958) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775554793) (lf 9002956941965119864846) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 119859250954395) (lf 7526956208386795044880) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228309023) (lf 9150566944242804670516) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 1157562556342026308) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 9224317877447106904090) (lf 3318163) (lf 3318163))) (node (node (lf 100617059360903) (lf 8043699234030272217112) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 9298239987019668127816) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908965) (lf 7305649318299359805448) (lf 1908965) (lf 1908965)) (lf 3506479))) (node (node (node (lf 1812062219) (lf 3162487) (lf 1812062219) (lf 1812062219)) (node (lf 11879702701) (lf 8043600158137004769310) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 1157503178955145228) (lf 7583965257) (lf 7583965257)) (node (lf 1675405039931916340) (lf 9076897039547911536652) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12147957893) (lf 1144006672784883747) (lf 12147957893) (lf 12147957893)) (node (lf 12416622761) (lf 9150566937645734903848) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068102) (lf 1157533966220705818) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1702429936633724986) (lf 1107970178647539734) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 52231030431771) (lf 8043555114444149587984) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 9150566945342316298294) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 1157562557281550418) (lf 8523604059) (lf 8523604059)) (node (lf 3293455) (lf 8560172045895129923620) (lf 3293455) (lf 3293455))) (node (node (lf 89464347826477860678582280) (lf 7822131141761518780444) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8486430125394151096454) (lf 9371909873022863589454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108013067185733798) (lf 9224263824355973709832) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p34179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89a031c7450e922e1c3a58b850c0a2b4c3018b6f00b6018c883511f8e961d1c1d583a70c8206d488f8226a247223c45451218e8a1d2c5c28749170e180c5b7860515a6180448d85c90b8a17a4217911f80b644623cec76d0f3944763a4874707560e9c2ee86910bfa06d410f511b8eca1f84155511980c6003a88bcd850a6a35d288ac42f044e2dbc0258ad2a2273564695801d078644462e78801221f225c4264b7196e235a43a2891b0b9217140078021005e31d46ac842b08122dba5b8c74512362dc400750e384522ca25b8d0e319461d142df83a1075a05c451485c90756008401780f7130e022c2298b70a1c704d43a287471712311c39d90e3145244362b28341221705a4884c7ab0ed622b438e50e38e8a05b46519109220e03e487189cea20f1d1448d800ea1c7328c3a285c9075a0eac1d38021005a31d407b9107130e0114569821d04c2438a884c0370076441e66687450b920eb41d58c7501ea03644c351058cde0ca41515103810210f2880c45b1ae13ffe3328ffe9067001c41988670eb11dbe44b876ea1ff409c0ea50fd8c361bb287dc287036a087250bd0fb066a0cc450b50fb94260cfc51c50d38e82141c2bd85ae85d3141c3a082e906ba1a841c786db21a61fda201c3b3080543b624690ec962b2c540b550f98b6e11c287bc3990b6e063a87ac5e307b543ce1a88230a1a316bc86884c0a1e3067c1a38369075d436e1b881d721b543be2f281c6a1db0f2421550eb879215bc22950e98ace15a41ed47f58fea0e3a873c5e907b1439687280b5016629ba872ca9501622cba871c21d044e17dc0f650e187620f6286fc1d904cd43760da8226a1231b2484886c70bb619a400783f109f51b361d983ed001d1b2636485d70d99436e16f90d98cd60a8286bc76d1095434e3b3888c962b16bc3d288a710812c4e2a990d28f9f229c3e744dd96262c543a084dca1a715ec86950cb86aa432a86ac19f0aee02740b850d38a0a126c2d784bd21a32104867c8a71071211e3b588470b5d22c645988b0a19b14dc7c750cb865e0b8c861c38f21860a9a864c8a70fc1431e112803d085943161c790c38fc2229c3fa50c18a461baa85fc36906d6428601e90a08f43220c3d04d1d9a3a346c1d750bd8bc60f6285dc25f046542e630e8642a16f187c3764c899912321c1d750b586d208ca698cd311a6a0eba859c1a1212e17141d747e3911e1f8a858c6670bb942be2fb85dca15b177c2ee50ab86960a1c1d7418b833a062a854c51d091a429e1e4842ea14b06740d089b4a14700f4007508187624202850c5fd03d9427e15d82a0a13b148484b509b8576043284cc66f0bb914960d085250265425e0d08132a12b11747dc5093833a0db40c5477b8ef6226c40f50918bb217ec2fc803f001d413682687ba9063208441848a1907a2282847c245046142361f18257017a137c407508b9faa207a843c341210d1ef605e87bd09bf220c3be44dd89be13742d75089864e08ca1fdc3b307f5421e39f8565071e05ac3fa9085914e1e92841c38f10e621d43fc5081899a12c283fc001029e1e8c3ad8823088141f6418907b9106227283cc24b013d41de1d8841907f541d6121809ea0e719ac2ee50718cd61b2a605d02703a12b6e42785ce8f1f219c3c74ad98e961d1c3a28c110c96302a56ac74b0e922b6c56a860315b1416682c83e2a0df20f44095009a01211023aac755000d41b601980cea0d7404c3dc4bbb888a2eea834d0070f4130963a5874918491d8e3b18808a0cf001c3aec75f0eb9419622090639fda0f8a830c7630f85417e3e183e70ec6205282ec753101a0f9a3cfc175029e02f43cf905b91361dea82cc813107a1f0282bc4e519c54156012800e97071d2c3a486070c122e0a612c6070c123092829c4e120a30f9c251904f901a413644d882e9043220c410503b8e8e1d1481d866f0e11412e1e3904990021d3c3a6c74d000d411e12181c8a08b00740d95043803206ca820c7630f6d214e3a487470b9e2134429874f0eb61ec441981b109420a9425a8692a07f19bc810503d9fd220b2816c74b0e8e40b27f1c0071fc606ca81dc5bf0b6e408c2a45025834e409241ac83d106940d681a85cea07319ec81bc5cf094240d6429903390ce20ca818c2290c8140be01681c8a05b0914320502b88321882814c5cf109e1d4c11987bb04a60752813c5cf0f76226c427502584ae0752811c7470e8a19b4810c3270e15407e0f981d2a03b00ac007501b8c7e110c7fa50198ba21d2c3a485c90b8a17d4215862aa02f00b4007501590a6173a809c8970f611dde44b8776a0233f5c410500f8e961d1c31f500d8e921d1c267868ea01710fc804c0071042401e4418754a00b1a8c5a850038d4640063508c0e9fff1d243a38ffd857a1a427fdcff108813fe62208ff7907a20927facff1087d3fce01d800e960b1d2c3a48745161a2c143258ac49fe31d5c4104fef87ce3fb67ee881e9fd720747f4c89710013f9e3a4874509ea1b125a5c74b0e8a2d2c5a6864908813f9615f86909fc71ec444b874c9fc300cc0074fdf909e3f7644d880c8eaf1d5c7edc8510b9d2c7e3a48747163e2cf433b8b3e9803301c3258c009fb313ec3624fd7910621427eac89b0f753f4e0d381d49fa31d243a387450d921b1414985d10d213f3e2fd86c69f9b0eac1d381d7043d) (ReplayFast.packedGroup 6 0x1a44084868ea24b0b7c14f511f87560e9c1d08399006a42ca88ac6030d32355c889c4091acd433e3a587490b8a172421586290e8a2f944f48b0d00961a62863c74b0e9218a43a28c3913ce2c245f08609009631c25c2c5e10e961d243a389870c4204245c250118e961d242e485c507560e9c10e842b0bee188248dc4d712351f8633b833b05561b743f088a711153f9629a8d889fbf109c1eb4bf38e961d242fb82110c452fc63328fe48f1709840f4476d8eda1e2a5f7c04518e12ef617a840e87c30f845c3cfdf0b9d2e162eb8690970317242e283ab074e016c8634b5b8bde0b1c8174b298e160cac81d492f909a173a3dbc5cf202210f2315cb7716b60a9431587470e96191411a8745125e1d245f98bf517e217242e285bf170219d45f78b85201e17442e985df0bd213643db86d30c062ef42148fe71ab62ca469647b79942349c6ab80190f6d2e163a3874b048a19125c0cb5b0c561d1c3a586450e8a24bc3a48bf317e22e040df863e96b718ac3a3874b0c8a1d14497874917e62fd45f88b5b16ee19dc1228b8199461d1c3a58645046a34ac80780190bbe17a46c08d590c0618141e18b7b8eb606ba5bbc74b0e8e179c31f4b718f4a229c3ca4b6f8ed221ca315c7470e96092c32246298c561744314469998d231942038c708d271a642e9869296ab00941134ad387560e9c10f82251453008c7f049cf8e961d240df81b50c55261e3a587490e8e178434785d70c41246e2f68817805e0f6a273c0e7081f1e143b38797025d08067f4880a80c71d143a48b870e8e2e2448d85c90b8a018c10085e90bbe179c6c086750cee2ddc5aa810b081e31c42738b6f08521b5601b800e89cf1d1c3a28b89040217a42e285e70b7e1d245c385df00c6360433a8b770cee2d540848a290aca0d0439d85d30ba21b1c6c186d50dae311408189cf081e04bc3ca8765114a1c6c3d281690f321da440c87970ece210c26c874b170a11fc20885af09ce14cc5bd84a51701103e3a2874717121d245c382010bbe018c2f38d810cea2ddc33b8b550bd2171408189cf0bd617241d583a700824452100c7450e922e1c3a587470b8a16fc2db863f0402103c283850b0a1e144c5bd8b7716de273c1e484d902061a4432f84fc881f08043a587470c7e018c3a28749170e2e2439d85c50b7e16dc4c386730cea19dc5bb8b5509b2040c08483b70792273c5148b6f033215941a0840f0eca1e9445281690e3604d42a4853b1701103e3a2874b170a11fc3a48b8705ea066439d85c50b6e1e5440b888b0256103c36d84eb0d3613f45bd498780c61d143a48b870e962e143a38b890e7617241d683ab16e228a40cb85650682224438e838905e60bd445288ad15a6273c3b2876b10de1eac32c816b08fe120c0428b6f130e01ac07b4b718e961d1c31f864100c61d143a48b87170a1cec5b886dd1116223444987650ece1dac45288710f36433c4e78199025e010480c898721c709f42418658a19f1d1c3a28b890e7603f407d8b7716aa1574821c33b0e392dc617a82ef139e03ec5aa48918682159436e871d0b5b222c12ac8a7114908063a28749170e095456982f309321d2c3a3863f0c82018c5c4873b18862ddc5b88891219e1b7433b8b55040216b480c8987008a040c4e750198b920eb41d590428b5b1d2c3a48c71099a406431142018e8a1d2c5c2827b0e922e1c17980630e76010410087c70f921d9c3b488710f3219642d6847f090604bc5b7898700ce273a867c73b0e8e1d145c48749170e018c24c825515a60bcc6218b7116ee1d2c5c2827b0c7e246c2e485c50b4e141c287865916f62dbc43884a707921d9c2ee87c707de0804020842a91231d143a58b8504f61d245c382f30e8e18fc32080630e7617241d683ab111a22443b3876910e21f2432c8201090601044c39043813603da621c6750a16157436e84bf219e222a5b8c2550e961d1c31f84430c8208d4031874512321d245c38b8916ee2dc426784cd1b02355c33b801d0f6f1edc1e34b718e8a2ddc0d48749170e2b4c179844312321d1c5c4874b0b8a188c2f985f50c56175c20283c921da01045b882a50cee1a448894b718e8a2ddc48c8749170e1d1c5c48b551652356c621900d020604246ac89cf14521b54097856506821e542e78765109a1e943a7816b0f62410a594c3bf003a1ede40490410365095612a87638cc640323adc7b50ea720f440342558e8a1d245c3911f16de143c3a58b8508fe07bc3a3863f0886190411a806312322e2448d825516aa06d433885dd05460c2c3a9867516ee133408189cf0eb6349c6ab81ad003a1edc3b183c68eb71d1c3a28749170e0bd40cc874b0c82018c5c2873b074e17dc87d8041025e1e5c3b388710cb209c487147539b0217dc2f98d451b0e408c6c481d30f761efc3a9875b1132221437f86a90a52136c25942558e8a1d245c38b6f0a1e1d2c5c2847f0e8e18fc320806317121cec1d583990cee0cec1778d810dba18842fb888b111a35143b28767114a21c438e86590aca095413e8a291652261c04e826701822dc288fc7451236447c30991218ce2177288fc74512361d2c3a386410c7e44840318749170e2e246c08677223e2d52890c7490e8e17242e286630d1e17741e48613223a10a2031c7450e962e143a48b870c0a2b4c30083ab074e44840319107a05a)) (q (ReplayFast.packedGroup 6 0x110c339873b0cf62b9c6b38d5718e235d41798017078220043a7882d093e141c27088911b0628fc32f912681931d243a387450b9217142db84b50192054c33a80e104d610ac1dc85e70d261a3c7fe863b0cbe198c26e84f90cf6359c6ab8c711b0635d420484e117a90ee62e285c908561d2c3a283ab074e31d46ac8d6908122f841dc858715ce089c3afc5df2021161e3a5874903de18143148d8087731d14494901684d703840a9867501920ee43a285c90b8a00841358429098236046ac8d69080e24a400742e9836a1902135c5df17e2177c5f984431ab235a413585f312ad09ae5f98d45034e311c300874b0e921884311840503de086c695801d07862004403874f0ebe1ee440587b503a607441f281b1035e09ac19d82e881c3054c33a80c9096a1d2c3a480e1006a161c2ef883912ae17cc3c3862092af351467583a707320b7c6c382cd00c520e63a587490e8e1a3c4c385d70f0f016c31145878b92171421485870cf613046c04587806a00241d583a700ae087c0ecc2bb0225038607081530cea03243a285c90b8a16dc1d683ab074e0e6421580f50b0e0e1c31d8c751b0233346ac840d0cf6264c11281d921f20644872463b8e961d1c2f386408b0f17241d583ad01c203d406485c502a60ee425a83a70c76425c2c3467b8e961d1433d8603226519ee3a58745225e2f822c3c5c50b9210ac004874b0e92044c2c38629139e40422c3c5c50b9210ac3a289db09ba431c88a899308ae2b9a26ec3ab074e437222bc60517dd038600481530cea03241dc84b50e961d243a285c90b8a0eb41d583a707420e640548033007210ac859810f0226038407b845721f6431c314911513262b9c3028c71008a276a22bc5c50b9210ac3a587470e8a0eac1d383870c8208942f385eb218e31d46a28d2b222a07c457340e187560e641d083a7216617142e4842b0e8a021404e8099070e276c11290c7222a264c24180e0870f1d2c3a38c2881c3066c28586750e961d1417a838701c2038c023827d17c10e1e0cd855d0e921cec2e285b70f061e143c387650ece1da441c88a50f2e211425f871d025e04ac24c833f008e13ec26e415381920ee42ae84b50e961d243a28c3902a60e1c4f4850d0cf60024087811308ae2d94042809d013205b458d89a304ee255c3a487450e7617242db83ad21ee11ac55b8c0f0b0e02cc831c5af01c615f442249578e921d144ab874b0e8e0e9c0198039219e2b4c87d8c298bbe190233dc3b90cf62d962e485bf08a5295e2d787ad8f2e223c421467b8e921d144ab8477804e003a1c3c7490e8a255c1c3867b16ca03fc23b800e8afb1da43c3447787560e9c1d0839921661d143a484bd156e17242db803308ee11ac60744bd8b8a16dc1d683a70732425c019819088ef1d143a4874b18720144019805900ae268c5f28b0d0c5202cc3038cca870f1d243a280c908ee255c25a84bd01fe003c1c384c18bce2fc225ec7490e8e1d142e485c50d2635646b48115004210ac63a840917c911de3a4874512ae03e407e80fb16ca19ec00783879ad235642e485c5070e016421543878e961d243a28be50812101c63a8d8100ae18a20a9c7490e8a065c0cc8a5713d203f407d8c470cf62d92064c3b9096a1d243a285c9075a0eac1d8802f0bd2113c1ec8387019206640cd89e91346019c07b40c98e921d141c3802f076212d42f483d90b8a0e9c064850d13d2425c02c800e82a322cc3d640c98e921d141c3874b18720ee401783b70762157439d85c90b6e054426080c908ee16ba064c3b907620edc017838702a212d42f483d9097a1d243a285c90b6e032461a8153156e161c58941538b8a0e9c0a9800f021e016484b40c98e921d142e485b70afa16046078ab708d6032400744bd8aba1d243a2873b0b7e16dc6148c350a92153424c86ef097a1c6c891883a98531d243a285b7075a0e642c0818d156d11de23b8b1388d2303a260c55d0e921d1439d85c50b7e16dc42087651072229425e871b09321bbc2a38c35093613ec61441518e921d142ae873b0b8a16dc1d08341066a0cfc52b8bb9163643540aa8151001e30d455b858108ae16bc589884118521d9441c84bd093213ea22bc7450e921d2c61c85c90b6e11dc2418c0f1346030c2354387805e0ec425a85e907b210141dc844f076e110c2ae873b0cea142c260883910761d943b3884111521c741c38bf10e7635a4651807d08ae1166831843c88af115c22c85ae877312d41dc913b876244f21dcc3b916ee18ac80785d50bd6177c89d86751ab21d1c3a5864504961114651513b8b92171421487490e8a0eac1d3913b17ca35446ab860708162c34632821f2283008489fc035001d0ee65bb862b096a1d2c3a487450b9217144a98c390cea44f46ac83b917c210a42ef900ea27b17a440b50f5805e43d289dc7490e8a17242e283b7077210a45f25139825e2dc40b55137913622023acc759000d44d6010800e92370ec448d51138d3210348894ffd8b8a1724215874b0e921d1c2f086290c4240442eb8ffc97e31d243a38bf0a267182458451318bde071a897c60515cd03f63a4874701fa03ec34949db8b921714217874b0e921d144f389e9222a276a896c04918e144ae3a387450e9230f43a58c3b0b9217142178be70c06011c63851298e921d1c3a28c3d0d4230aa893c7490e8e) (ReplayFast.packedGroup 6 0x1cec40387650f4a229438d8169026a1bbc3a587450b7e16dc2a684bc925317ac81643d98be20f62446c19702d5201e3a2874b032e1d2461c8795100e279c28982f50255201e3a2874b100e2d8c08182bf19d520e661386a100c5201e3a387450e9630ec3a48c390cee130467547e18e921d142fd82db0cd61b1a3e4c8750f911dae013824303891d3e0cc91388db71d243a384cb0cc61a3a1fac88f0f2d0cfe3fb838e80a3009c02887450e9609420c0c5e30c41032600f800e813b00243a587450e9216dc1d683ab074e0e6401d803d0322089410e8ab50bea17941fa8621184e1b3408d8c0d016632b204bc0090e961d142db83ad07321b3401d8c0d18a606440598ab480a31d143a4874b187201444f382f50a2602143a38c3b12a60e9c1d0809d070a0d0419d833f14aa2d8c58c816d0212435404b862b134211f42738041008e01145f08b09170243ec0da90f50c2e00f4808409d8e8a1d243a58c3900a2279c17a8513010a1d1c61d873b075a03242d285650aba158452a8c170c5605b4084809d01322d8c58c89a10cee09d413590f7156a060436e860109ce011c0228be117022c22273c19909cd0e1e3cb888f0f0906060cc888d11261d9c3b587850fee1e6c071838f030204aa135c7470e8a1d2c61d8749187204245b1867713ce171401d8033007243b43a78be1170a011c63a40c98e8a1d243a58c3900a2279c17a85130e76032401d803300721d3c30087e10db61b7434d867304d60e1a3f0c7450e921d2c61c805113ce0bd42898199010a1d1c61d873b0b8a16dc1d683991116224c3b2876b0f4a1e6c1dc812b14aa05b40c68ab50236309c27d849918861f84400cc1702122d8a3a7c5c90b8a0eac1d38225085a431a135c74b0e8a17142db83a70732140416f8c27023a018a064c7450e9601444f385c50b6e0eb41cc8191156a1d3c08d8c2707ea140434d87450e921d2c61c805113ce0bd42898199010a1d1c61d873b01820324020826b182d1f962f3900c8e9f1d143a4874b187201444f382f50a260664042874718761cec2df85b702560e1c3ca86730eca1e9445283b90e322954377816d0a9a335c25ec53b186109ae097810b0f2a19dc13543f58e961d142e483ad07560fd401b83f1181a03d45f089a1008e02cc62943878e8a1d243a58c3900a2279c17a8513033202143a38c3b19d604ac33a86770f2a305c135cb630eca04243d283b914a909464a9800e82071d1c3a2874b18761d2461c86750cee305c0818b6280af22cc3f2405187560e9c1d083992166007c042874b0e8a1d1c61d89530e9230e4007805700b212f40288033161218a433d8ab513420bcc6228ce9199609e40c08175210e341c0b68a5482170bd436c812f11260386424879a81831d2c3a485c90b8a09ac21580c10bbe18a41c38245202103062e285c904d610ac07080c90e961d243a283ad0756054c4948be117ca2f2c1288c451b0219dc5ac81090206042c51f89db05ea1d3c573827b08ae264c07b80f5010a421c00780bf01822a6c1b18b348e9f09ac0a985c50b9210ac3a2874917ca03841288d810cee2d643a5874707560e9c11384dd05d317ac320425184d603842e287450b9210ac0a9874917ca24a43a5874707560e9c33d8227044a00b42f582e90c7e190480c84dd04a2264c5ac86771946036434c8ccc85d317ac3a4874517ca19ec3a5874705d231d2135c74b0e921d142e485c5075a0eac1d383b1005e17a4135842d07ae113c07b874f18722f944d18769161a08944008c690e921d142e485b708b62c4a400c7490e8a011c4f4911f001d1da6303912c8e9f17242db846901c209ac2e485c5085a17a401783b107b20eac1d683d7089e03dc3b4874b0e8e1d141d3874f044e1e1c400845b1ad20ba633b82e916b120063a587450c06268422d874b0e8a35a46348677008e2d8c08189e68f0f116c6b347698e961d145e48c0d133a180c6388d81008e19dc4f0810316b91d3e2e485c5085a1d1433d8d6718e2116c5e48af300922672135c5e90e961d241d583a704d6188431485f7205a0872283cb3516820f7c5a4426b8bd203243a487450b8a09ac2838c188d3300e4007426b8c0203243a587450e7617242e283ad07560e9c13586990c56113c87680f7182e304c4cf848304fa19644388767111a1da43c382f50e9d1e1e39d85c50b6e1b6c34d85008ed31d142e283a70a261d3e84b89e28d3317a42c3c443201d0ee61a0816a84d703241dc86010bd217141358507a1da403a135c4db07621d2c3a387450e7617242df85b7075a0eac60b913d089e03dc4cf819b090609f432c886f10e61d943b487a5108a09ac60a84af0a8e1524385813502aa29242b2834102d10ee630085e90e961d1c3a2873b0b8a18fc32090ed2032305c4cf819b090609f432c88730ed221142838c130cde0ee2283c5c50b6e19c433584f8878319dc82143b98e8a16fc2db826b182a19c42a3426b8aae434a070c0c90e961d243a387450e7617242e285bf0b6e0eb41d58b770bce03841d8802f09ae113c1ec8c1718321a3c07b842d0cbe1984331899f0c0213e42a3819b090609f432c8c13182a21cc2ab8769108a434a070c7490e8a17242e2842b1ffa054c0708be482a7444c34c8d510816355a070cffd0bce03241d583a7220e1d142e285c908562f2c2678ffd16ee))) (q (q (ReplayFast.packedGroup 6 0x1d143a48c3d0a260262033c47f07721d1c3a283ad0b6e0e640108067134a064455c80b30d9a304204cc45700820264287445792521d1c3a28749187a01441d685c907560e9c07a822708ad143e3a387450e9230f417a8c4500a21cec638812f0ece1e6c42488770cb111fe3d580510e8e1d143a48c3d17ce180c1f6883918e10fb63a4874b077217d431085e307da1d1c3a2895b080201445f3847f187a143c1ee86030822206443a879909820eb42e285b7074e0e640c88ab9032a1f9427a876518ea04cc63c89eb0dae04ba41cc3ed1003256c89a47e587da1d1c3a2895b226a1da23d5c7470e8a2f9c1d685c90b8a0eac1d3804101ea2694023813313d51e966668ccb0da6333a3c4c6690c551da663284c118ea1d1c3a285c50b7e31b43afc4d9096e306a2d3c6691fcd0ee623587450e8e17241d583ad0eca03d44d2802f005a17142e4842b0e961d241dc875f0c51026e02f800e813301043a387450e9230f402883ad0b920eac2d385a5090611ec4d28bf501e601a4033809b0132021458789eb163a2964179833d0e9d1d9e02887470e8a09ec13e8b0f00d226923b2c02108d71d1c3a283ed12b6003a1f6c5b707320fb401a80370b920eac23882670c250fb63a3874507da2f9c1d685c90b8a16dc1d583a7073203d44d2846b007a04cc0c889eb1572011c62980b104ce2d4a235c0510e8e1d143a48c3d07da2f9c30185c90b6e1d946658d6708d6117460847658b920eac1f6874b0e9216dc1cc862908e2437c309c7470e8a3044028864d16a50fb62e485b70c260fb423546138e8e1d143098c108e0f21243c4461380121d1c3a280510e9217142db83ab073219345a98267223e077c01a803d13d62e2484886128db709f424180e28c571d243a285f30d89184e280810a88af269422b8b0e8b5b138c61544dd971212fe364810a897b184c2ee43b980a21d1c3a285c90b8a0eac1d38227085a2c3c3b48be684d7159488483b884a30ecc012841b07ad07662f686da82171d1c3a29129021630aa0b4c8490f55045e2fa842e8217047467641038e961d1c2e8864081fb179c2ee40f98cca03e204bc09714a628ec0a28a0a812f025c549813b175d03e63a487470bce1a3c2df85c916ee135c22940df8e8e1d1438640c1a106196204ec0510e921d145dc860515bd025e09f8139156501463a5874512a6025c01086d50e8a1d2c04b802112a6003c3a287490e9630e406f8a55022e014407e89e70332025c020873b0a26042c34d85c50b6e0e9c1cc803505be140441c4051812e045c02883ad0e8a1d2c2e485b707560e6404e8033006e03cc666819113422ad4059846b181902763a2874b012e00841284097822e014404b80f91945025e3a2874b01be295408180fd12a6030400787450e96279c2e483ab075a014407b89a1013a2c248638045012d03063a587450e8e030461d41038e921d1c08281070d2503e607c87450e9617241d583ad00a203dc4d081170b7e31d406c8ccd020600bc22941038e8a1d2c2e483ab075a014407b89a1022e31d406f8a550206279c0228b0901f2254c1d3800f007209ac0ec821c820717141d3909681f31d143a585c907560eb402880f71342045c2e283a716ee31d407c8b09008a425c4f340f980a21d143a58b77022e328c3a38c3b02062f8407c80c0822f1d143a580df14aa1d1c61d8749187219d433b880081f31d143a585c907560eb402880f71342037c52a895318ea011c06c89e7199a03e47f941038e8a1d2c2e483ab075a014407b89a102d22ddc3a38c3b12a61d2461c85c5022e2d8c33b8c751946036466680c10076003c0178103085d05a63a587470c89037e02887470e8a1d2c61d8749187217241d683ab074e0e841cc84bf01ee42cc4d089e701be18ac0458c4f008e01145f08b0916ee328c33b8b630c8a045e26e81038c2e403a06fc7450e921d2c61c83ab07320e841d384bf2166279c17a85130b920eb402880f713421d1c61d83410aca037c33a8c17020643ac5f0804702d1037e06f85c900a216fc229802f0e8a1d243a58c3907560e641d083a7097e42cc4f382f50a260eb407b89a102c61d1c61d873b18ea22446518047008a18040448be116122c6487584dd022d037e2e480510b7e114c2f487450e921d2c61c83ab07320e841d384bd097e42cc4f382f50a260eb407b89a10e8e30ec1a08565032e1cec2e285b70ce61b6c38e88a50eca210444586d90d3613f461384e509d2327463680df0b5d12fe3a387450e9630ec1a085650e9230e402084bf182e040c2d689e70a2620ea0b4c19702d116b608187470e8a1d2c3d2410380a21d2c3a285c90b7e16dc1d68399026a063455a813902762ed4618854d0a921c1c2d689e702061f942668ca31ab2114c222862a897f1d1c3a2874b18760d042b2874918721cec2df85b7075a0e6433a850b12ae04d40c68ab5027630c42a685490dde126438c88a90ece12fa4abc7450e921d2c61c8747187619d41a08565032e1cec885483b832e0bd40b4c12f16e205a2403c02f001d1e9661d83410aca065c39d8103221512fe41d84be8b5b1d143a583990b6e12f41d6818d156a1d1c61d874918721cec2e285bf0a260bd408d8119184e018c25284fd0a961a6c37785ad0cee0a4c5b145ad8682159438c85ad0db112f63a387450e9630ec1a08565032e) (ReplayFast.packedGroup 6 0xeac1cc84b30a52099c119872706161d5e37f875711392bde494821e95db1d2c3a48bd7185a182457e4a558e961d2452a4ae7834e43fa570c7b103e600640d74ad58bb21d24569895715aa2ad43038605171d2b7e22d83e695a334fc67c872709c214e46114ac18b6e1714280475d8b9e001c3ae8854957329c45608d6c94e32ae45384acf981e2cf43258c0893431d2c3a289a1166d2b265b9869f17f52b0682b8d62957313842758ce493c31d2c4f04a3f807228fa55bc03b147f0eb42db8399147d2ad633d874b0e92256c3798ad5176218245c6495b8e961d243a3895a94e335ec2718cec93c32bdc6128bce8cf71d243a280510cf627843038be494a71bfc83e84a28a0f294c3a58745153629c422a83df0a0e19245984a9b99be138c69f4a7183aa1f043e1883d0fe2204c43583e30ca6180c3038b0494a71d2c3a48a5294b318143038b3294ab2d3c56186091661294e5a38ac10c0a2d12524c5d7054528fe0c680d494770f9c505c007101a226c3a849eba06a128a4f4c74b0e9227a45c18b6b0c0a2db24f4c74b0e922b3c56886031591279e81381d293c72bb4577860315c127863a487450cf62c324edc7270ca91d963a487450ec9273e3a58749167a2cec3018b2e934b1d1c57d8c2517a5268e2db85c50a021d2c3a28d8d1ae2440467884eb13432ffc3258bf88ecb1d944d0869f0d3a2c924d0c7450e921d9403186a11691218e44d8862933f180c57c499d98421bcc611485790ae173a4c9c023001d261e082815892b730dc583860917bd255e2ec85c90b8a10a4216895380664152452c6f70dea019a445c5d7074e0e64438c2df054520ee3798c0490731d1c3a28b9b173e1bc45ce48198e8a019c5a686f516592006327864d00a11f960d38c0a8f5b1d141d583991962334c22d853b198617f42fc8267199e1c9c3d5c0510c9a2d323cdc74b0e8a2a9c551864b14e11e663018c028efb2cbc5e4864b178501de0ba80bd000e401c3be407580ee002403a4797832e0bc40974789808e09d404484e68ed30a2407947678b1e1ce23b2cb27200a2d1a3afc13102251b5e24b829101e9123624685690b991a3634685710e4518ae3a383030d121ba2311c66b0965184e1a0871a8b5b00942f18fde8b4f17a41eb450f8bd20f6a285c3a3072613762fe8266898318f489e44bf805a43ba0b5c19b0116158c0b5447f832e0cf4044816a88f7001c83481488267198c1da84cf096101a617a85130b5e1eb4095406780ce01a401987470e8a2002034c7450e8e17241d583ad08f603dc4d2819b0e9230f42e283a7026627ac17a851308fe223c3cb806917ce011c09740698e8a1d1c1d683a70b8a04cc4f5847f111e1e5c2e483ab08f603dc4d28749187a144c17a819b00d22c3c022812e80d31d143a385c907560eb423d80f7134a01a41d385c5026627ac89586170b9216fc229900e88ff1d143a385c907560eb423d80f7134a01a4895860100a21cec43890e288f71d1c3a2895b004e003c013806900ce1d1c3a2874b0e9217242e283ab074e00ec01c842b17ce054c314821d0bca11ae12184578576072207fc6670e1501a601787470e8a256c00783ad074e019c2e28033026600e403481810bc61d2c3a485b707560e6407f82df0be619ac311862b043a13ec15d84cd022503fe3a28747075a0e9c03385c5006604cc4f5806903021d245c484bf0e921d142e285b709f6140433885f30d8d01a603380a90e8e1d143a48c3d00a217242e280ff08ae306c285846b0c0618145f38b0f085a01a403580410ece26944f5819b09062ef4072446b81fe1d1c3a2895b005e003c03387470e8a0eb42e485c507560e9c019803918e210b4112813317ce2c3c02589ea88af03fc22b8d670e8e1d142e285b7099a35d467484fb0b59115e07f806701521d1c3a28749187a01442e485c50c0618145f38b0f085a0f2403480410ece01ac5fa89a513d611ec207c19b05ea144c20780e481ff019c01d80fe8773098411940ff8e8e1d144ad880680cf1d1c3a28749187a01441d583a7077224a403380ff0302332c301860517ce2c3c1f6c41b044d06063a587490bea041e20c818081ff019c1dc84c10e8e1d143a48c3d075a17241d5845702021e9407f89a501ea010421183ec820317e42d340ff81fe11ac25a892900ce32e4660801d0e8e1d144ac8021004e04040838c5318fe27ac52c8047008a02245bd83c481ff13040338ccd1252115c1dc87470e8a1d2461e895b075a16dc1d583a70732306c33c8b670ce212bc0c88cad157211ac01080ff18a627ac023804502322f9c5878b8907d208740eb861288af019c66084c1199a1d1c3a285c50b7e1d7c663410b89b2044a033c3b9075a17141d3847f00ce108c09987450e8e17241d583ad077211fc033842301ea269420c89290b8a16dc1d3839913d6115c3b48045161e08743f0819109fa2ae408580b11712075c5a944578e8e1d144f587450e8e17241d583ad077211fc033842301ea26942db83a70732064455c80b101662d4c60883e918561e2408d810b18ae2e2402282df03ae2c3a04cc0270225019e23f892907721d1c3a28749187a01441d685b707560e9c1cc80670c0a2c3c113806900d626944f58191157202c40598b5318223f341f484dc80cf11fc3a38745075a17141d3809913d6019c09940998e8e)) (q (ReplayFast.packedGroup 6 0x117c6c68a5995922ffa445c7a50bf62ae42e8874b0e8e40c42e285b70f4a17ec27c85c91116040a52ac0b5016e25d2524c5b70b7e152c2e284f90e961d1412989a1109e214460048818e9222024f1c74b0e92278a427cd71109e363251fc24b046127862308d3a92af2d143248b488f4b16dc2e284fb02061e942db85c9015211c42df886b07320eac1338233064a152c22f85d70e921d143648fd112ae0a4c4f08b39163e21446c449e193c2095c69d49e184ae2a6a4cfc5b70b7e152c3a5874916762cf459c8abf10a218146c249578b6e1724445c0a908e2117c4d0488194aa2964562860315791e963d28d6d020602a42e485bf0b6e0eac1cc886b1b1a11c41338233064a152c582484d864a0a8a3e1c749109a1f0a435c5d70e8e1d1481048539a760b3467147a58756040c054839904ce1e92427c4e11afd1e961d3839905be1e92426c74913c230944cf47a58b6e16fc8448233064a152c2e284f902061d9412b8d3b15a23522081c5d70e8e1d14810810287f300841134103820617ec2fb85d70ba21d2c3a4874707f2334c66787270c8224a41258235197231fc0d280190f0e173c152884f0d220a7c44d87a50592220435247c393c22f443028ae28f63140425947878366161e2e7910f0f610fe608185fd037b16dc2e4826104660c942348a3e8207175c3a387452042040c2df85b7037a0fe42a64507804210ba1fcc5f9111506f608185f90bea17642eb83a70732222c0de84b307de0fe400782df05460a7c3c385071a9236146c6858719e1141e08185d90bae12cc1f785f9074e0e6416f83f30bea17443d68ccf0a0e2ada3d6c72700c619ec6a182cd19d11e1e1d583a70372087a2c3c2cd13d106f608185f9111617d42ec85d70e920eac1d383a10732161c6698d491b0a36346888d7f00762b4c0d38537001e20e400887c3109a1eb41498231037a34c40f98aff10a61e1a3d6c5d70ba21d243a386911b121b4c5af90391865161e08185f9111621442c38d471a1a069c04185d10e961d1c80d45878e4e040c2fa85d910a21eb45698587107235d23d6c7450b9216dc23787ad180d161e39385f50bb21d1401d8ad3001e20e45818d430b0e21ac1498231037a349c0f8802118e121ae3a2894b00ce175c2e887490e8e1a445b090391b01161e39385d70546018c185858714a5214629a853b1a0521363a5874916fe2df43028acc90731d243a28051186a181458147c38e961d24351869f183e30b457f83ef0c0e2f623c3c6d31b11161e3a487450e4e1a8461a41538e961d1c0288c2f0de62ea2081c5d70e8e1d1481085d90e8e17242db8851020617cc0a9832515a6255c2c38d71109a359a2c3c8510206054c1928a490d860b2411982530be6255c2ec8ad30ba21e1c6a48d8519e2069c0ea8aef0f82138c41e8d7f104a188c29491010b0d1e1e428810302a60c9452482c90466094c2f98ab51a86069c0ea87c10f8620f43f8882510d608cc12985d10b9216dc2348787107214a42c3c58708712ad619285f312ae176456987470b9216dc426c67b15aa2ad4379864908d22bc43038bc682a7214408185f30bb22b4c4ab81531ace1e6633d8cff1ae21d242e485bf0b6e1534234853b15da19243cc8bc08efb2b04407415390a216fc2db854d02a5141e3a587472061054e28381030bb2188c3618a490ba21d2c3a390310b92040c2db846907320eb40c685f312ae054c22d877c8a0f040c2f985d10e961d1c2838d3b1ace069c2e786411252092c42682351a42325444b8ae08a0f16dc2df854b020617cc2ec8ad30a0e35246bf8b0f09c633c2587c5f31b0a255c2e285b709f62bbe33d87490e8a1b244f082c90c9619244d245078b8a16dc27d85f312ae176456987490e8a1b241648506934b417c7e94507873216dc1d6818d0b9211a44d28a9b034e141c129845b1fa61f0c3f8886b0f8220f44128749133a2bec32986030c0e2bba283c5c90b6e11a40a9877d0f0e2004283477d8e961d143be49a58b9216dc2348b0f16261e1c4d2867b184a1bc457a4b138e8e1d145fe8bff0de22fda0a9c5d90ba208bc06a80d3001200cc80c83d702a52c3e3a3874517aa2f343788bd2933b41647e9483b8e8e1d144ce88a5174e1bc45d248398e8e195441c88a510752b06441886494e314dc5fb488b864a222a081c103158208cc185832514e235c46b68d3b1ac633fc39381a70a721d5a538cac104660c942db85bf0a9629c45864ad18e8a2b42538c5c50b6e13e42e483a7073211a458282df14e21d9440089a0960b1d2c3a28d7b08b614d45824b0da20236346bf8d110a6e414a560cac10207222c1148102960f3f544014ac18bb2175c56084b304660c945834b09864a1532583c5bf0b6e153257dcd0715f3020c44ec53b088121462e485b707560e646698cbd19862be42f9826708e2332c119832519622c1c2948afb061617cc66581a70e961d243a286c90592173c42788511136220c40687bb113a07540e986ff1002192c1f1860918112c1e3a5874508b614ec582cc0116712bee26d82330616069c3a587490a52173c42788511136220c40687bb113a0f9c1f286ff100219245a7860903a12be66618cd30e8a17242db83ab0732333c5608af9198e138413384710e4e26844008b48933b1d1c3a2899d17452be66698ac1199e32f40d385d90bae) (ReplayFast.packedGroup 6 0x1ac40986c70592069c4068325205120362e283df0ba61d243a2806b10261b142db86c709f6136c16485c908d21bbc2ea81a70b7e153425881dd101a200487f481387be174c0e5876510a120362e981cb034e0f9c4068813113620f440f87c115f61f0c0f781bb03a6249e164829e90a30f7c2e985d510a121c6008800e90a316fc37785b70a9a171428084b30b6e171428085bf0dde15342e484690e961d144288ab91626308c3248c1c90d740ec07fc32b0e8e1d1407f43df87be01ac3a487450b8a16dc33586c509f60ed42ee43df87be01ac41dc3b522411d961d3839910e10f7e0e585c90b8a1d941d884290bb60e9c1cc810310e216fc2db85470e8a0f7c6b68d710e4e21444a643df8b7e16dc2a385c908d2171427c8b0d10a2249c49b83df127d1d9603585dd0e921d142df85b7020619943b2854b107621aa3b2c5bf0b6e040c0e5876504660e641d582670a8e26361d3839902c2057c063800f05be041414d483b8eca040c2db85bf0a96171427c8b0d157220ea3b2c06b0bba1d243a285bf0b6e040c19286650a961d94435cd6d1ace35c467f8d631ad21c9c369853918691d963a587470c82040c192806b0bba0a6411485b70b7e152c2e284f90b9211a45868b050eca200452441b980d61d243a285c50b6e06e2434c19102c11ec6084815e83ab34840f981d520d606b23bfc06b0e921d1436386c50592136c4d24629907a1dfa1fcc4eb07cd06ee1d583a70376087a0eec5c90b8a0f3421441b98cd63f62081c7470e8a40fa035c6290bb2175c1d583a700d617dc0ee81db001e0a7c0dc83f880d718a42ec83ab074e01ac2fa821f044a00dc4c9406b8206117c035810301520e641d58267045e16dc2e484710c5207bc48387b110d217cc6058d4690d3040c05483990756099c31485d90ba20e9c10f82251ffe06d40db8b1f001e360402d89ce8f6301ac08180a907320eac133886880d7040c22f83ad020602a41cc83ab04ce08cc19290f7045e16dc2e484710c5217643a58749074e01ac43585f3043e089412181b701e6003c3d8805b131a095c6a1498d933602c44c686031331266e5518603152921ae12b8d468f632a94058899a80d7040c05483990756099c2db886b0b7e08cc192869b0a9a01ac2ec85d70b8a16dc3d8499f804208724abc7490e8a222c800806291171a743518b7490d316dc2e48103015211c41d383990d360b7c4f446558e921d1c5f186f117b118a631485fd0b6e172408180a908e217ec2fb89e30caa360c6b684610f85195643586290bfa16dc2e48103015211c42fb8ab71ace222c6c2872712ae094c0f0865500c621a4837899e92af040c2fe85f7111616dc2e480a908e21d141d68233064a43dc6838957154d2ade31489e3020602a431485fd0b6e1724238845f0f85278e2fe85f70bb217242e28429085a278601a90548c53040c05483ab0732099c314499f8e921d1480183e690e30c94438489f8da61a9a3e1c74b13c61f0c304860517851f0e3a587491812181c5e243f38cf617142db83a70732140416f83f30f851eb6280899e8c53040c3d686290bea17e46a38d8304ae22041f587bb88be042a314c7ad020602a42e485b7113e18a46a385f308e227840858d428c53227c3d6806b020602a43a587490e8e1d142e485b7204611c422f8b4102162cfc3dd85f30c5235b46c684050de2020483247bb8206117c03590230e921d142ff8d671b0a1bc40408441103e226c40687bb07ce409426d82c90d91255e0ba8ce8913f040c05485c90b6e2adc23889e10466040c05483ad064a2af23d6c06b113e255c56290230f592b1634d83a707320b7a3d6c5f50eca0fbc44087ad1b0927a64f48b22953719d45a149e98e921d145a0869f1679255e44f869b074e0e6416f869b0b8a16dc2808764913f08cc192889f0bea16dc34d85c50a0227a244fc69b0466040c05483ad113e2adc400895715360cac55ed0f719f21e6c0ba8cde92af0fac4ab4ab784ae040a4f4c06b10d617642eb85bf0b6e267e2a684b2913f1a6c2ff488590ce22123d2c1a520890fde433889e87e71a8c4f4410b8e961d2455f8b3d0c0a2cea035c3f309b6040c05487a50bfa0e641d582670bea17642eb85d10b8a16fc1d3822f07ee267c10f8225223a06d40db803707fa01ac20d810a95371d243a2880104ae350c6a38d490e4e0144607860515e5267e1fb810301521e942fe83990756099c11985f90bea16fc2db886b064a152c54d825708be267a54dcd431a8e34fc6a485350e4e20e21fbc10301521e942fe83990756099c11785f50bb20e9c1f583f71536087c0db800e9537040c05487a50bfa0e641d5826707e6136c2fc85f512ae069c12b88811b061d9416490fe92af350c6a3867b0e4e42246a443f38f4a17e42e285b709fa0fcc08180a90f4a17f41cc83ab04ce1d2c3a2880112ad0fce3d285fd075617d41d38af7020602a43d285fd07320eac13385f90b8a16dc1f984fd13410fce08180a90bfa0e641d582670bf217d43a283eb07e61f0c6a18d8304ae2d24393886b1b091e962db85d70e8e1d142df87a50e161c241958548911711846b347a58f4a17ec55c87a5111608cc0f085c50b6e17ec27c85bf0a8e2a6a55ac74b0e921d1c3a28b9917f22ffc5fd8bfd15d218143798d84953716dc2e48103015211c43a487451076)))) (q (q (q (ReplayFast.packedGroup 6 0x13842728f069107220c1ff494d83ee24fe00a81ae926f136c22a8402926714dc1ff840108aa136c459c441106221aa453c0d900261d543bc8090914300640d7489ba26e1a9a44bc4b7093d224616486a6911f05b4053488388aa10f2194c66f06520a8243dc835093d21d621e840508860f5a439c41b006e01ba435c537094521a622e83e68f0f06943c34197832e2c523c4c4810f11219e1d890e680d30664034426b832e09aa42dc73f1121216617c90da90ab065c8864849832e421a3cbc50d0f2d1d7e010875e89830ec426046138e7e184a1e0c741078120f63a490fc90370bfc85547ff8e9242da36ec7410db91cae39e872a8db31d0436c47178e7e1c5a0d7c1a5035d06ce0d281b2836306940d841ad834a06b2073c19b01cd038e0cd80e28cb31d0c32c412f833204ba095c199025504a60cc8128825b066409647198e7e1c6238ec73f0e391c5639f87148e371cfc38d47d58ffe1f523f8c84910351ebe42487ae800f1fc400347938fe21e4a3bac7f10ee91e4641e87908ee720f43b9482b90ea20aa3eec8750fb91f4643a87d08fd3223c3f44829914e20a23f6c8a70fd91e8e43387a28ef3220c3bc484b9136216a3b8c89b0ee1211644b887a9087225c42c45cf90aa173a2d7c84b0b5d210642285ae907f210c2d747fb908216ba3fcc83f0b5d0e3e3fd838e8ec31fe41c740078ec2001a3a8c751000d21961d8901c830706540c14185832a0612072c19b01c9074e0d381d2839f069c0e741d1834e07420c3c195030d1d9e3a287668d1b1d1c34648538e9243023b4c1a30ed1188e1da862287b300c41ec45a78762169a287c3b10a1d1b6e0cd86da909f1d0c87148178762205a409c3b121d1203617f90fa8ffb00a483a47f7876242f23f9c80115b103de0d180f681e3068c07840ef834603ba07ac1a301e90f5e1d883d681e7068c0794171833e05c20c8c19d032106360ce818c8cbb1d2c32e43d587620f521edc3b107b512be1da84ae895b0ed425643d387620f4a200c3b308010ff61d983fc87ff0ecc1ff44b1876a12c2259c3b509651bb63a486ec8e731d1439c46eb8e921baa374c7490dd11b9e3a486e68dcb1d24372418f833a063a39bc7450e6d1cd63a287348e671d1439947318e8a1cc2391c7470e451b5e0d186d68b5b0ec42d647e1871e1fdc3e3c88f0f8d1f5e1c785af21ae1ff23e1c16d02bd1eae3f9838e8f370e3c3ff87fc8eaf069c80f447389c22032236c5cf1fae21920ddc4730b6a11b203bc07f00ed018e03183b5037601ac27cc67121590f3e1298232875b22cc3eb41bd806644d20dccfdd0f65018e08181b900c606f46b88d6d0e4e358c3a285c90b7e16dc23485470f8614d46618c0704c21eaa031c1bd1ae235b43938d6d074e0e6416f885300c506f60dc81bc837f120c2d7884510ea21cc87141bd837a16dc1d685bf0732151c0df8757064a21a20ecc5df0c4106f62e485b708d206f41dc83f3075a16dc1cc879a837b16fc2db85470b9211a42e284f9037e213c3ab9101064a2684499898c8377040c1e781bb1a761f841e781bd198616dc2e484711ae2204c6b6872708be0762428c30b046a08c20eccd670e921d142e485c5181e1dfc36981d90851209600c8587035d07660ec8d6890270f3c0dd8d3b0b9216dc08187e11ae235b439381bd08e2330c3e1cd711ac61d142df85b70a8e117c29a8c06837b0f3c0dd81bd1a751e6e192818c87e7098401c80d4879f0fcc0dd83ad0b9216dc1d583990fc2337c1e7847104ce32f40c884610f3605d467c8799864a08ca1e7c79907e601ac33481bb1a860ed42ee8ad3079e17242db846908b61f0a1e7c5c90b8a10a421683cf1fc1203629a90508f3306e41f947578b9216dc234910110250fce0dd8757101a17242db84690b8a040c6c68799220219c41f982a30a0233c44d184eb166e075c55a47998eae040c6c681bb101a17242db84690b8a13e422d884f1342204c3cc81d7064a2ad2409c5b70b7e15242e284f91afe213c5388d10901b040c6a447ad81063fe23ccc9570e921d1452c477f8e921d140288c0f0c062f223b2c8a110491d5e0dd81bf0b9216dc2348765076a1bbc1d685c50b7e0e6433883f30542140425984af0a9a1d5c0c8810902b11d963a487450b9217146a18d470e4e116c0288c0f0da6180c6a28bc903b210a23abc06b075a17241d582610072034411581e9001e025402e80f687e719c41da85c50b7e16dc19287ac87bf3fb422043cd84c200e40f641bf8b8a16dc27c85c908d22ae42df85b70dde151c22d8b1283771d1c3a283df0ba606fc0dd8b291ae106ee0dd81cb07be06fc43585d307e636142ea85c90b8a16fc2db846922021dfc129825719a62b4c11987c3064a10a41e6854d09610fce2e987490e8a01ac36285c50b6e13ea0eec32b046506ee2e285b70a02072c1ef8757037e040c6c681bb1b0a17542e984af03ba0fca0ddc5d3074e0e640dd91248eaf06fc1ef81030ba6072c3b28b0c83ab1c9c3ab41bf8e920f7c2e9806b0e8a203440986c70592359c0d3879921b20a941188233046a06fc12981d48f3317141ef85d30e921d14035880d10261b142db84fb1ace1bbc2ea81cb0b7e0eac1d383250a9a12c40ee8af70f31204e6b383df039617242e283ab074e35b439389290bd2087c214867a901b0f7c2e987490e8a) (ReplayFast.packedGroup 6 0x26c07b467587560e9c10f87bb1aae350c33a8ca08f772204202877f034a24bc80987bb1a6e32440f988a08f7700748098fe917ea0f0c0f9844519191dfe1d583a707420e6468e8d19191219d60d3807d088a1eda085c3ab074e087c03585c90b6e11bc3bf803707fe10140858cb90f76349a085c81907b21d1c0d2885502162cfc6ab8d81003a19d454dd1110789215642a81f308be32f242ac45f199520663a58745158e2b0c3248abe8eff0eac1d3821f0b92171421788811a8631c46658d2703e2117c55f473b8bd6177235dc2550ff5129e5af860c87b32d3c3a587490e8a2b3a033c535094501460318bef0302174c3a3874b00d6014401e81e9177219041d583a7048a089c20d86ba80a31d2c3a385d30c8218fc2e485bf17be019c03187490e8a16fc2db81810cd619bc338854700a2351c6a18d491a7e1b4c39385351869014602881a70ba61d1c3a5863f089e200422183ab074e0e841cc83d90b9e3fdc21e843900fa14d45c043d98ba61d1c3a5863f089e01444008443034e173c7fb843d00fa020c65581dd1909019e332805110022fc42e987470e9618fc221864100c60ecc0358d590302113c651807d087a207c40e88231042212c3bb903300ce192c07c8d450e7600f40f483d9080212d426d84a7093e35da39dc06b194606046c082350886101420d8c750026024406c8ccd007607a40f7860a81f3069c7ed40678ba61d1c3a5863f17e2356402888010886113c651807d087a20743bb8ff700c6190411a806b00ce106c63a801301220364666803b01f207a46a281a70b9d03e66ac841b03020eac1d38bd680cf019c651807d087a20743bb81811b02174c1d9806b0e7617242db877f0cf60f64237803b0802136c2538d7712662bbc42a809280a3018c0358051007a2ee407c86bb8d7610021ecc3ab074e0f645aa886681f303e4031818100d6014401e81e907560e9c20d8bd681f32fc407c866b1ab61c9c3378d5e81f301ac031805117722fc43a587470ba619043a4874500ce2d4440c8d59049603e240cc677052a2c82028cbf100c61d243a285c50b7e2d2c0338b510cde2064080865f1536018c3a285bf0b6e06042a38b4d222e06043a4874516a201441d583a7166920663a4874516962d440288bf100c60eac1d388191ab6060459a8d82903319bc5a58bf100c62f9c0c08818966b18143018ac716fa2cd240cc7450b7e16dc33286710a8e2d3440c8fe51aed20663a4874516a2019c33b86d31642361414b881897cf1d243a28b5100ce17142df86650ce22a6e6ac84d915352d2e3378bf10ba61d1c3a5863f0886018c33586651696357c6a48d8d1b12060422781a71b0a32ac369807d169e1eda5a5c66b0ce22fcc5f885d30e8e1d2c31f85bf0b6e1c9c6ad8d47089e069c2a38ca70a6a01f42e78ff716951aee35d8be697eb00740d748a780f2229a5f9cd7b0e4e35fa5f8c3b717df1d2c3a385d30c8218fc2e485bf17bd2f9e2e285b70ce213f25f0c7b31faa074a5efc24b08a52f66425860c97af24a41134bd5840e2f3a5e9c78517a30fd40974b4f90021d2c3a48745169e19245a84bcf806a07a25e6c20107c52f2e00f8070978f1d2c3a384430c8a2f1c1258ca2978f110c2228d590bd2403a5e2c2fd0dd52f0e2b3854c978319bc84f4bbd80620f5a5dcc03d03d92ed665f8cc10b992ec650583e2975f10143124ba781aa033c14180f6974b116c21e4ba399d2339c1d74b9f84aa1fd25cec4e5093d2e6625a852909612e3616681d29713136c5c3c4b5095d2e161da800e97070d2c13f83ae8cfb1c4c33e4b81993a32641d74b7f9a0634041d74681896e1a0233ec6d30cf92df620d822496f73c3c25b8f1296eb22143df4b678bee2d9a5b9c6570c152db62048dd2961b13945864b6b89c20f925b3c20903d12d9615e829e96c724dc4354b61893e2d7e20284db08012d7601e803b1d512d6600b8dda96a700f401d8ebc9693136c56f4aed884e2bb25a3c3c7096a12c25a2c755164e2084441453d8cda12c425784ed0a791d9e387870b06ea1d9a5a1c553078d2d0617e86e890eb117443a83e2967b094c7e94b3b8cda12c259cc6d3059a1a9a59bc1f503a52cce2f1841907ad2cc633684cd095e12c41ea84ed082a14f2441c4051105150618386e88a7b14f42a085cc965f00ac1eb4b2d859a1d5a594c4cb095d2c9e82483c2964b005c3aa4b23880a0f4a40bc4b5102d2c7e2208b1d9062128258dd06f07c92c662e184fc95df00441eb90e108862bba58ac6610bc21772459c53711652c4e1ed84b509412c3e01e8ad0961b0b340924b059fd60f0a57dc0250836438257bc41507fd2bce2fa841907fd24fe0f8893e95e32e1c56f4aef887a12d44119033093d2bb601287f695a317d45684ae9802a419a570c2cd1fa52b6620284b50fed2b563378abc95a700bc1eb4ad188321002566cb8707c92b2622184b507b52b1628c86e8957b0ec42f185dc957300840394ab7803a00546f34ab5880a12d48704aa783e21f92552c40707c92a8e20583e4952b0b240f781ea94e310346e74a59840e0702524c6d30cfd21ee43d85ce93d311747f7843c93c70f5c1ed8405096a273e1f289a3a09e127a091c1230f1e1d624d0c01720cd266e2938112858b0b140e449998e021772226c44d07b5264e1b98190931b36ec00b8f0492af)) (q (ReplayFast.packedGroup 6 0x8ca3a4c749156127ae09d8a3893cf01e4833487d906a21f23adc01d078a1d6c0d849bf846a08ba06fc0df078d26c650081191361256e5218a9f02722e5a494c54502b522964f78a6b027e299a440c4350eb9215619582309073212c89b860d152a1a9a40cc1a713cd1e9601681c68f3f007c5c2477f94b62b2c08d89be8ec710141f1474b8ea60f123a4cbad027229423a3c6650bb91d1603f8ac28d9b009c05140bba0b602ea33dc587036118ee29b84a08c0f020c22045c99fe210e22dfc01d078511b623689da8b6f12dc1e244a984a608ba1f6c02702da04521f0c1a7204e40921e5c32502c10eae3938a52874f13944f543a1a0261e921ccc07f0f3d07665448a79023a26da081c6f11525040626784ae81ff1a741f040c5807a1002038c02100e1027634d872a8137008c080406b804e428a031c01d078d01463b180631252172403585b708de01441308855013a03fc04d83ab074e0e841cc8d1d081a031207fc0630b9201ac2db846f00a2098442a809d04a6069408188571a6e41840c040c581fe0eac1d3821f01361014028885500d617242db846f018a115462e8071003e1dfa081c05100c621542e4806b0b6e11bc13080ff013a026c206892907560e9c10f8103080a19ec22a874b0e8e06947ed8857104241840ec843d0882110c22286f10c8a20641258caa83b3014403188550b9201ac2db846f04c203fc04e892907560e9c10f80c501361014129807d030232345e58c60830307cc0e8409d80c601ac22a83b301fe350c6ab81a7013a1edc03e84771941040e20287490e8e256c3038603161501ae04d840500a201ac42a83fe8203081c0e240ff81361014035874b0e92076204dc0ff01360604031409b80c603fc1d8805100d6026c42a83ff0796003a04dc09b01fe17a41d8806b0bba00bc366866f0952361207fc74b0e8e17242df80ff0bbe19045ef863e81ff026c4948d271aae007404e83c301bf3fa40d2892e813b1d2c3a38443088a19141258ca081370144035874b0e921d1c3a285c90b7e180404d80631252040407f80df020628fc1f6863b08a618fc2e986c50d8e136c7e6809d1a6a35fc6af8cab003a12dc22283c3207a127a31dc09b00c60ecc03585c58bd241ca1f6c103147e026c07f80df00c60ecc494860100d617242df83ab074e171422985e90bba197c6c484a907da02722e2c60100a201ac3a587490e8e1d1431f8b770ba636243638fcd0139040e04d806302020144035874b0e921d1c3a285c90b8a16fc11486450c7619042e985e90d8e114c26c829300c60ecc1d583a707420e640138113001e00dc85940ff80c604042df85b70a8e03fc2a4409b8206026c24c88a50ec701440318855005e12ae1d9800e82a741844304103895636340818d890da6026c24c805100d617242e285b700c624a442a8d35034a2b6c425860d03e63524130846f1101040e255805100d617242df85e700c624a431d900f10aa34d411a824b08860694655845300fa00643db878708aa0a940a983fe813712ac0818d7f01361d8c6c4409b8956040c6c686d31afe0ed4300805100d6018c33885dd0bd2026c56e802710712b766af87490b9216fc65584531775026e03185c90b8a026c21747638bce1d8a563c2c9054a0a7a452c5c90b7e16dc40c80df08a61524283c32b147d054e3a4874716ee0f24349409d82a60272255c4ab0c0201442e485c500c6229428383cb8bd20f2c80748a5876620e642a800e813b027445288388cab00dc06441538e961d243a38153114a1bc45d98bb70c0a2b720a9c74702a619543028b010de62b5a32ac7490e8e30cc3798baa895712ac56387490e8a19546ad86d30e4e2f9232acac70dde1d243a387450b7e16dc57786d317c62f94379865516122e3a577c9290e961d1c69681a5003a173c3a983c308861114322824b194d12ae03184a98bd201443a58747095219041148aee895317a41d986ef00a201ac3a587470b7e16dc2ee864104522cd42a384a9095643840048400958f2cfc59081a51fb624bc4108fe9158e2d346ac85e9201e110c227843f00fa328a5a6c01d178e0f0a5a5c235035d2b1e028874b0e8e14a45778535045235dc32286410886174c2f484b1158e356259fc06307662cfa577c8a50e8e1d145774b3f8bce1bbc028806b0e8e1d142df85b70c76177411486630a8e2cd44528aee966b1d1c3a28b8b17ba1bcc5ed4b21925234aa577cb930de22e42567c1a5003a2a6a563c4b5077d2b0e0ba80bc80bf017c0674abfa0de0f8a440c4fd080521561d58399007600f4133481980a21d2c3a387450c8a18fc11485d30e15037e028874b0e8e1d1438480df0ba640c2400c3f70dfd1fce1d9809a8f7712dc24e4675806e100204dc0372269014603183b300a201ac2ee83d90bbe24a404d83a7075601ac01e81e9044e0ecc2e485b70f7611bc33a47bb874e0eac08582268ceb44641ff43d9849608ba04dc09b100224a403183b300a201ac2ee85e70bd21d2c3a385c90b8a16fc2db84530c8a08d433a846f07b21fcc3cc87bb04ae40ec6698bb5196231fc2a6853b088a2fa23ddcd371a32351400e86770f0d19d601d83ab0b9216dc1cc810b01ee03343cc818c821700ec1d991348137018c1d9805100d617742f385e90bbe24a42e483ab021600ec1178235049619d422a80d107fe) (ReplayFast.packedGroup 6 0xe5c85081ed019a324c2fb85fb18fa11c465285010e721bac2308bbf11162f22057c02d015e008462640ab815631fc63e40af805e323c1cb83a9074a0e7c644899f0022000c63a8771009a02bc0d887b515d231fc0408c7c815f00440d0819d1902000c0cf82a5022212d41e28809000e31fc63e80af00ee231e4638c8298ff002445d4c75833e06843d988031445267e0178c8f00220e940d1819d073e0ea41cb81a11916267c03a8c4d005a32240f8897914be270450c8c7f18ea073a63fc19f03421f043dc875318f3404c511c3c5036212d41528110943300240d1819d1431275e0d0819d1372067c0ad89d70276320a50cc2530162033463e499f874a0ea4016899e92d301041d281a3033e0ea40d08969135a01145078a191446075c016821c944706840cf89ad033a27e45118c758232320250cc19f033a27e40d189690012033450c80b118f931c6206840718cd31b617f82f703d5311620686d3078a31143064c698052411a25fc2bb097d0b1612082c498cb108c01b83fe92c325d408c89608a07117451d407380e601b428b84950b990e1e17a8513025a0e1c07244ff8a0616cc27f4c6185f20a040eb82248db30bd436c4c5d8b3a064229cc5390941147628e85150801315e2fe803d0a9e15342c684f10805093e36786c709de1bb2126c24d049e0eba629c49f189f40f41e24c47869e1a32622c75310bd0ab686282ac988709fc1d744c189821a4a61ec5fb216130ee28c86e49873138c24f40f5892a03d261bc16d02b130d61038023006a17942fb8b67038e026c619c1eb06e230c617b8050985f090c1184c2d885e1002483c37b0b3a063a465c4b5022523161ba8736816b231447780b51181231648388c5016e232a483c0b1016a241a615c171022130a612f83ae984f09142f58642984b09140e24c218cce1cea4a8c5f32161253e20383c2924324844a886f3129d22de25b88b692731bcc37b8948921b3084612890d0c9e24e2612c64b0c92241a611c37906de08ca610c93b12a219344874c1f927623e405988d0983b0dc485a448d8b16123260dc2450bd6191a05ac0b50166239a58fc535163d306629a84a0982b0024118822f038a072460983431829305e118822f182b0dac14083ae9827072417f81c490fb21f45244c118046085c0e34c0f881a0f0a5a7c03d169d303606c804c9817124c32e4c038046081c60147758eea0132604c02d0381300e0e2834b038d300601e840297fb09041184a59804629623bac77510112fee242846e8b33166439c4bf98a36425a5fbc0b111a12f2e01a820d03c9236e29a8bca83b7076c1178bf111b60a241d74bf384b608ba5f8c233068a08ba5f7c5990e6d2f9e124823097cb06940d3804505e21f863f081f897c708445e74bdd892e0a445edc3d901e52176442885c8d531c9c354448d8a2e12325ebc45f08812f2e22088319062128a5e3c72712952f1617e8bc50dda1abc07e48f791ee1bcc47c46cd84961b325dbc5fd007a2eda5ddc22f06d22ee617c8900976f07a417c823306d22e3e5c7823297670dcc2cb8190972716440c8477b88821dec05e4b9186da06425c7c22f12030a1c1a283ae91bf0be41d748dba16a0792466c23b045d230e01c88da917f068c0d08035004622fa001c3a5034606741cf83a9072e06940d38003117234545be80090016009c45d8c89196a237c46088c9118633ca464c19d033e231e1928158917f081c03648bb8346067446d40039172000c266802f07620e941cf83a9072e069469188bb1912003c0d28d23034e34542e385b9034600e401e8035196a336468f84fb18b6138c06c88cc917706940d38d15005e0ec40d1819f000a028423b8443007200f465a8cd91a3e138c4f44003874a068c0cf839f07520e5c0d2800311723224402c02720f1000e45f8805048a000a45cc02d033e068484d48b7971e0f1a402c0850346067c2e585c1116e22e4229808b1175000e40288bf034a346c11a84b50006237c0d18445119120160d28d1b034e34542e381a30b9600e401e8035196a347c2158c5b081203644634003834a346c0d38d15000a000c22183c7100a1de404888df007200d465a80d918b5237e0d281a71a2a068c0ce800f0042316c06c8cb511b7098406648bf810a172c2e08453117d230e0ba8cd8917f068c0cf88bf1202230c04588da917f068c45f808f0112232245fc1a3033e237c04688be971f40f425049b5833a06847ee8fd507ce074c08e811f13692e0e017810e96fb067c0d0810e96ef0a4c0ac4b718ce212ba2bac6410c860d3c2ba872296ab1224142865c96a341bc42f4b4f8bfa0ffa5a6c5d10c8e190459fc48f0cb92cd609283e70f262052598c66f0541055e1b6859102ae0632350cfd51fba0f9435081d2965f0bf45a086ed0d5e1adc8564b218d722d02585c5190dd52c0628a84a509f91ffe18387fe95df1f3c11c47af8b2a0dd436087348c2f0a4407b415383ea18340a981d2897b185c25e418596e204aa06ec7af108e03740c24add8a4e1bb2565c5e503852b0e2278b2e952b08bc1b58230952715a42b784b09513029c050828901e901460288b8294d70144598453d80a214f2246c0510919206e028881a94cf014487845cd80a217321d7c051075d296e32e828514a708fc1174a5180a208bc0f481ed047e0be41d74a398616))) (q (q (ReplayFast.packedGroup 6 0x199c3748397073e0ea43368b7f1a121bbc62081a3032617040d08cfb09b211144cb8b9517d626545208a9d13ba2fb419985810a56144c06e492b9a12171c2e083b1076a33ec26c8445132e24aa4e2c3cf0e2216e41cb8739079e06740cf815d0b0e321468485fb0bba1cec2f48cf319f60064222899701bd266638787110b720e5c65886378c6e26622ccc70f0e1a199c2cc4997874a0e7c1d48397096a12dc59d8b7e92ff094c06948258346067c4bf808b1429161e4cb8231033a067c0ae8cf70b0e34140018235048a33cc0f988248b0f111467d8cf7046208d401784430b5a31642f4800307ae27146798587127d271612290b90389265e0ce819f02ba01f400187b70346067422a8a18879f16e41cb89c50e6a06740cf815d1a1e171c1d281a3073e0ea41e78caf156611544cb80cf0a6a00ec5bf86710a0212ca559c19d033e057468789c51a1608cc129800308d90f3e0ce819f02ba343c4e28d0b00060f3c22f846c94c311547fd49c5833a067c0ae85b9072e1cdc4e2899708aa28fc641800300fa3fea4cbc19d033e057451f8c831a1e068c4cb8a1988be116c6578a1919f9265e0d1819f132e301c5cd8a450de602240458c05162e18f45f449c5872e06740cf815d0466094c68783a503460e7c1d481a1156632bc1dc823119ee0914679853516fe19a467880cf133e00ec62c821d0966335467e81f109b6116c4e28a6102322692678c5b90b962f442344ab3872e08cc1d480a91566099a5e8c66909ea12ca559c66b05b60a8a0f0c3b50bba078425948318cca0afc150468d85421a3425847ef8436071237ac48301c90c56418843e81bb0d6406e87ef0629040e08186f50de62aca081c103151520fe5e8883e99db067c0ce81a1134e14242898a0119ce281a3bac79d025d05fe0bf848304fa1f5c1c781670e0e038436d8175025505fe13e817e80d309f428982f5068201a40bfc17f02f21dd2034c3410aca120c13e851305ea1f5c0bb806899d70674545819f06ce0d7c04b8ce516d1334e070851119a533a62e3819d05e20bb45328a770d161ffa66bc5c7074a067445a88af0e561a6c37486730d0e335a673c5b9072e1acc39c4b41833a067c1aa835b14fe1ca667280968e3306740cf813919ca025c0d1897709060ccc2e381930c562d046608ab10e1a19cc6c58719115a1ca44234ce58b720e5c35ac6b50e71338e2dc839719bf1ce4665873699af1c645584cd3808e04ba667c4e30945333634486870221332e333870e998f1a2c5234cc3834606744b7827d15192abe0ce819f151e04ec51b49eb833a067c4f549ab833a067c0d089ab027626da527ca4f02722aba660c1390aca2ac24dec19d033e06844de8139136532f60ce819f0dee1bcc3a44a91833a067c37889eb93d62a4265cc2f705bd32c62fd873886330c641504cad862e08c2616cc95185932ae2c584fa994f1e840a54acd880e2b32652c019003a111a651c56d02e132862cb818c993b0c0c34586ec81ef0a2407b4c9980fe001a459c08311651dee22f82570ef5325620084870805324632f80fc991b199c3884c858cc21c7c3874c7f804a0f5263cc84b0f6531d6244865c98d7106c33a4c5188be4022627c8270881237e192802d05760a6c15085d30f3208c40e3827f06e2090446f4bc9864a08c25dfc59d0e692ee625b8a48976b098c12e83ae889b00ac2264b0185420bdc15141178b6616d4201811707f92af62f58c1494f70da40e48bb922612276041845b15be3fb444e4a6f882e438252fc01f1fc128e6250907d0df9288e2f98abc943300ec06746258bea10642f1862493af067c0ce832b02b1274682e882e939b094c51c49cb80ea01bc011821e815717042e585b90b8e2ed4042801f085e314420680aa8f7712dc62787ba9373099c84449ad800222da4cfc1a3033a41b24c4c6692159260e4e0811b14bd2606635840b1ae525f62e381a30b9606840368075004a10a24b8d06b035d25764ae808100fa31f4402c1a3033e20124b4c027014125764ae807d01061dc63b886cd83461b324aec969034606740678455088614a44ae4969801223240d1819f00fa020c83c8c8292bb00142e448c7874a0ea41138035043d222e1f28cfc8157009c055477582560fd419f418586fa0dfc0c2888c83c3171c2dc85fb0bfa1402057c235036502b6332829e8157068c0ce80ab12e2267c0578a7b03c2231c52f81d714de00240668c7d015a00bc6478011074a0e7c1d48397005a3224001819f0342001c3a6880918f102ae0f0802f191e00846268969133e222c3ba88c7072e0ea41d2839f005a32240108c4d0022000c0cf81a101562ba400387b51012288a3bac0af0346260c4c48775052626023bac021189a267c0178c8f005a0024008819f03420a9408884b512ba1dd41e2495d872e0ea41d2839f1912068c0f781f7193e17dc0f481ab045225f2463c1a3034207bc0228075189907860d0819f135a267c05781a1139a068c4ae819d137228644e581e113ae00242dc8c8105b632944e88b01118d27460d089d5080213ac64948c7834202bc4e6819d1372067c088829313a2222e09c8771833a067c46340af933e00242e385b9034606740d082c919021dc412980af03de01d40f58c4d0bf617f46528501192613ac4b0804513a91dc6004819d0b8e16e41d281a30b96) (ReplayFast.packedGroup 6 0x161455586b900961c6439a41658346067406e8069027225dc0c9884709061cac39a869b009504ae2e3839f0b8218ac3448c8d0e45038e0d1819d01ba01a409c8977066626f42e38193033e172c3fa838f01c2334c54b812b01c605943eb8cc10ac6157c4ad812f155218c402083c90e6a10bc30080c082cf187432e41658152067406e8069027216e42e5846308de2a82071c19300d20ccc3fa812b0f3622bc3b0857d0346067406e813912ee16e40cf839702ce038c2cf8089011622944ad863d0b0e1c6c3778737020504ae0d1819d01ba01a409c89770666067c23e848312b61cd431a88a501122bba034c0dd034606740c9819f0b960ea40d08a8b13a6262c0b2812b030a065c1e787410a2601a46428995012e0d9c0bf826b1751059e3b087d70afa059c07140698342274c0cb83cf0a261d040c281650346262c0ce8a8b123e03740c9819f073e17041c18ba900d209f4241817f175a0d9c0bd817706c60d7c3918097070e2cac0ae8701008201140238ad7171612f46304383833a2a2c48f80dd0b72067c2e583a9072e0e0c1b380970cba1cdc39c847f8be60e2e33390ac870706844e98197079e144c0c2812b02ca068c4c581930b960ea4135c26b0c021972135c74110b61b745d688950c661e6c13a8b10832f061409581650346262c0d089d301ba171c1d2819319d6065c62486ed0c0203045d4883d0c322b5c03a804518e5065e06e8ceb030a04ac0b281a3131606844e9819d1516064c0cf8c85132a025c39e8197175209f40bf879b0b4614344578ba10e3a1a1c5d64197833a067c06e8c85132a265c04b4185825605940d1898b0342274c0ce8a8b01ba064c0cf838b05ce0bd4176815d079e2d5c67280970b120614344868b0b0e2e842b2850d0e3a09ac45680890116211c588895b090618d45d441858342274c17a83cf05ce057448f85c7165d04ae0d089d3123e171c339812b05ce0bd40ae8b2f079d04ae0d1898b032e2c4413a81650342274c06e8193025616a42d1851308fe0f3c0b48ceb071d04ae1cf85c10ce606145d687230346262c0cb8b11011209d40d089d3123e03742e3819d033e172c3c48b8b025616942b1855f09ce256c5d08041008a0f2456b842f09b219b425e412b8346262c0d089d3032e2c443c48b8b011209d43398165033a2a2c06e85c7032611fc3a787a702d201141fa8ad702561ffc0bb83cf0e820e3a0c2c1a31316065c588808904ea06844e9819d151603742b28383079e144c17a884902ee06121c1c6730346262c0cb8b1104ea26645d4873f02ca06844e980dd0b8e0e940c986ed19d620f430c8ad717160bc4669838e832f19cc0b281a3131606844e9819d151603742e383a50d0a161c39f856507060e2413c827d15ae2ea441e8635079e2e5c289847d011622340cb87a702f20fd409543838d0a161c0d1898b033a2a2c2dc85cb13322ea431a8b9708fa022c3d4857d01c602a405983828f53068c4c586850b0e26645d48635172e05943d4816a9333159439f81650346262c0d089d3033a2a2c06e85c7074a064c0cf806909060f3c3768ceb0c02213c43b887916de1c1c3cd899905ce2b5c0ae87ff19ca2e2c04b85110b122102342c1650346262c319863d17522e5c04585630d0a1ea444646858346262c2dc85cb0afa1b6c054845f070711bc5cd416581ba067454581370346262c0d089d3123e0e941cf85c107520e0c1c2833d02ca0ce41a08b1116ae2eb43198ba913c6010402280470d0a2b5c5c58673036a1c8c113866f0979278e0d1898b090606844e985c701ce139c383850d0a2621dc5d083cf0cb2180464e468596222d5c0d1898b0342274c48f8003074a0ea40208045008e010c56b8b8b20ce06d43da8227035a12f43428d288d771c7423e86ba818309f424180c093bb067c0d1896b1466037413a827d142a18cc39a49958b720e5c39b47498c622a4238ac0dd138a3214339819d033e068446e8749012e33340ce819f13ee0d9c2c081a312ce26ac2e383a5034227ac54885570e2a228c45588b116de1cac34d86eb0c02213c51a861b0c32265450649c5990a19cc06e85c7074a068c0ce819f034204fc0a2896311b2269c3a480970dee15fc1ad899114120cd438b88a3115622c45b7872b0d361bac300884f140a186c30c899513d926460d0819f199924ae0ce819f01ba32144718749012e280c1ac89bd0ce6064c1868cbd0d12287c176911b0fe91cd60ce819f149a04e4556404b833a067c06e85b9072e1cd404b85c7074a1bac4de81a30342186c30c8075138a24ac022804b132127160ce819f142204e453249979116265a4ccc04505e2039c0b2879a932f171c1d286eb0346262c0d089d30c36186456b899580ea0114495cc7b0e4e31da445c5cb07521b7c32e47498b720e5c39a86b119210f3e06e83cf1755161e06e819d033e1d22295c35b0e5508b6122822c879f06740cf8a4e82bb03740ce819f16d229e409d8a2081bb06740cf815d01ba28fc64140dd879e02142c380dd0b96170422983b10cde266206ec19d033e05742c383cf190a34241d2839f07520e5c49589c50bae174c336866716fe342c06e8ad3102e14ac44584e519a9222e202849f105e3f7441c8d050832222a41cc6d3107114ae004803d19fa13844f140dd874a171c1e78c85033a067c0ae892b138a)) (q (ReplayFast.packedGroup 6 0x18640a38a8081c3120c2408a8d0c322a0204ec04b01ba171c1d281a3033e050438a86ed013a038c4d5896701c204a42418481146a186451541298346067c4b38a0d008a09e40b380e481c3068c0cf8967141a0114178819d13ee0e942e386ed0c0205d40bc8a35109e21dc070812882f3068c0d0861900ea31520b3c1a3033e259c506804504f20bc41d285c70dda18043c2870707ea21dc32c8a350c3228ac0a3c511025d038e1d285c700961c54376860101c61a6c06e81a3033a067c0d0814512c6269c0b389ed05e209e40228147140a18644fc8511090205e43e581ff02fa2f4c072417d839606740cf83a9072e02a412b826713e105e60cf81a3033a258c24081a1134e14442dc85cb0e0e1fc4072841101520f74230847113f9051e0ce81a1033e03740258145134e068c4b18045109e21b443b88b1028e33b404b86f70a55051e07082f1025d027606e804b02820e942e387150dda180404e87ff028e000c0d1819d0326067c4d5896713ee28d451581430b021d0c13e8483109e144402388770e0e1fc442380e7082615542a9801b2095051e1d285c700961c54376860101ba000c0d1819d0326067c0d08147028a258c4d38a0513f21d0c13e8483109e1444023887716de1c1c3f880e70826006c003880902ce21042aa8b4282cf012c06e819d033e15fc2bd809719ce28020a0c19d033e2abc0a28a0681c7012c2e383a50e2a1ba204ec04b0b8e0e940cf809d146e1c5441e409d809603742e383a5033a067c0a28a07138a20f2025c0dd0b8e0e940d1819f009628cc4b5809d04f209f4508873501c60f3c41e861b11161baa071c04b013a03740cf8a33034625ac13e8735028227742c38275142a18d4521856108fa18bc13c8a1104de286c1c4838d033a280c0d089b311c60e940c983970a26038c0968119023605e45138a4b108e075c45682df0782287c14a86c30bb9038e025809d13ba161c0cf81a312d609d450a80dd146609f439a8635148615841c2879504aa038c38d416582ea05f452b812c8283067c0d1896b04f228440d089b30b960ea40238167147902760ce819f009602740548a03034625ac0598a45025716e42e5846e813b02740b2819f009628cc06e819d140605041ac81a11366068c4b5800303260e7c2e0812b0dde0c343918995012e1cf449583cf05ea1d842be80e502d7010c3ae412b8342067c02589b3034625ac0958a3301ba067450180030282010c0b4d0670006173a095c09d02ca067c0258a33033a280c1ac81a312d6171c1d2819301ca1c1c095816b079e1ba40b4862b190a287c625832f071d05ae0cf81a3009625ac0b280e50e0e0274519819d14060d640d089b30b8e16e41d28193072e1d0417a8387071e046408d8331065e289c5258a15143e0b7c27e8639052a0782095c19f0346012c4b5816501ca1e044588707146606745018359034226cc06e869b02560f3c1c38119023605e45138a4b0e561b0404b412b813a067c0258a33033a280c1ac88e3032605a40bf838f06620cbc50a8a1f0c7204ac355816a82ff067c0258a3311c603740ce87430e7a312c39a80970e0218b40b5c6b10bb905a60d0819f009626cc17382ed144e287c672812a813b05940cf804b146603740ce8a0302820d640d1896b0b0e05a42cf85610aba256c52380e319c6025c386816b030a03943c0817f116202720c2c1a1033e26cc0d1896b0006011c0218a3d164e0f246ae417f81c6067c0258a330b0e0cd439f819d14060d640d089b30b8e0e940c987830e0e09541c7871705ea19cc37483ce82d7338c386819d033e0374071804b140605d467741698b0e05a4071c6ef0b720e5c0ce819f01ba161c02580e3146505a60cf804b14660cd439f8165033a280c1ac81a1136603742e383a503261c6c45188ad115e22c43cd82e705ea0bb451383cf143e339404b85890e56211c34d850d198e1ba20b2c19f009628cc0ce8a0306b206844d981a312d603740c983a90b56169423e848308f2256c39a8a450c6a18c42c38a1702ca1c6c457879b05e20bd450883cf0c3631d20b2c0dd0b7206740cf83970dde038e37980698e6e025a025c0dd033a01a44de813901c60594025837f061e2d041e7851302d2161c660861311520fd409780dd00d204e40ce81a312ee26f4071816500960dfc18781691982161c30988ad19a62a5c4558b6f06ae29cc1aa8a7f008201145328c610c021874427873482d3037403489bd0272038c0b2804b033a067c1ad809706ae29cc1aa8a7f034625dc19981690e6a05ac4528639033a23cc2dc839702f71cdc39c86bf216105ae241808904721f4c3e7870710de039c32c8041008a18046308a6482d3067447985b90b960ea41cb862d0cba1cdc4a8873882cb068c0ce80dd00d204e44bb819f0e861cfc39a8ab10c6218cc54f80a5011630fa071c1a3033a0374034813912ee16e40cf839704ea09f445287350c66337c0d1819d01ba01a409c897704fa1cd40cf8275114a18d454f86331982161c19981030c2622b40b4816a8097067406e806902720ccc4de8193033e0e7c2e0804b0b42168c284850d0a2614445558aa9079e2a5c6738ce9012e1e6c66b86ef197a1a1c391404b833a03740348139137a067c07182e705ea0bb453f83cf14ee339404b812b0b0e33043868cbd0c2622b445188b102ca) (q (ReplayFast.packedGroup 6 0x155c19a871b115a22bc423879b08fa120c13a89fb140a18d445240b380d20d6c025857f0dee027406e813f033a06840cf8145134e0bd40d189630e82171c0c985cb016615542a989fb13fe18c431e8a05114a09f419880c10f36180430188b513f21cac1e486490d3a10a44fe83e9140102ce06e804b00d204fc0a280e106b615fc37b8725013a06740d0819f134e144c3a08193073e1fe4458872b0d361a7450080b30b8e16e427e40e1833e068c0ce896308fa120c4fd8631140902ce33887110d1901a604e8741009603740d1819d0326067c4d5851305ea01a464280e1027615644b78995012e15fc081804b033a067c06e80690bce3214070813b11da265404b857f034625bc2ac8673013a26ac28987410006064c54080b308fa211c29d85370862224c6be8a850db2198c07f85dd07d635ba059c04b01ba038409d819d033e01a46428995012e15fc0d1896f027a156404e89ab05ea144c3a08a830166051c0ce81a312de064c5468483107d02ce0ce81a3016625ba070c04b01ba06740cf89f70006068c4b389ab01c2010c0a1816881c306740cf80dd00d232144ca8097009627dc2c081a312ce19cc04e89ab05ea144c3a0819301c2038c51a80e7070a09d450986350c6628b435d89ea81cf067c0c989ab0346259c0ce89f70b02038c51a836702ba11f40a087491459038e13e848302b9038606e8069190a012c297852d026635f2059c00302d501a60d1819f00960374071813b12ce050c4d5839f0b8203842ab85550aa614b44f58a310e4601a402280e7141901a606e804b01c604ec0cf81a312ce01a451a809d135604b405480b3025628ba073c19f145a23740d189670006011c02180e714562c9c25e83c90cda354a096c1a3033e259c241827d081d039e0d1819f12ce171c2e58041008e429c51540e18346067c02580dd01c604ec4b38069146a120c13e8581028602744d582f50a261d0400181930b5e1db40b5816501c901a60cf804b01ba038c09d8581013a26ac28987410b7206740c9839702f204b450680e10b5e2104423876d0f3a20ac456812f1426039c516863102ce01a44f5412f82f2068c0cf896713560bd428983a5075218cc4f583c1143a06d40978041008e089c30e8a2a81cf068c0cf89670b8e172c13a808d01ce111c0208047076e28ac30e842e82cf05e40cf86350c62285c38d89ea81c3012c06e80e30276067c0968a0d0346259c2408a2b0c3a0382096c0dd009604ec0bc81a3033e259c2c0809d13560bd428987410b7206740c9839702ce11f4516863113d604b4034c6ef0de201a2096c13b033e068c4b38193135616040bc816708fa28b431889eb0c6a285c022827902821c6c0bb88a907ea04b20bcc19f0aae15544f586311459059e022827902bb05942d7876d01c905060d1819f12ce064c2d2847d145a18d43188a1713d61e6c457871a81c7027406e804b13560bd428981a3033a067c4b789f70ab2038c52e80450282057423e848315062a340a3c635114a0cf4044874e828306740718a5d034625bc04e804b01ba16e41cb814108fa120c5418a8d0e721cdc3188cca828326ac0ce81a312de01140cf89f70ab223b417a85130e8216e40c9839f0b820e5c3ba88af10f216bc299861313d61c8c3808129151a038485685f30e7104a6302884e81c7067447681a312de03740cf85cb0752038c6618275114a18d4541847d02ba04a432e40e3809606740cf89f70ab2068c4b7809d01ba26ac17a85130e82064c07180970afe040c5408141028e057423e848308f22a0c5468a850c6a18c45aa88a513d629b419e871b06ca2e7a0aec0dd009606740cf8097028e15fc4fb8559013a26ac289874103260e7c2e08847115a184c4f587230cde1c420a3c39f0b821bbc3918a90828306740d1896f0326180430e81408207011c240883e81c7012c0ce819f13ee156447681a312de027406e89ab05ea144c3a0819301c6040c3008129028306fc54641298b720e5c308873907161cda081c19d11da068c4b785cb0752040c32e8a8c820716e41d2819307520e5c24185af0eea1ce439b80410cce089411385fb0e75038e06e8531009503862e583a90cb9027602580dd0b8e0e940d1819d0326067c0d0809d0276156409f896f136e2a3c07181030ffe1bb441e8a810c02038454685110e86213c43b8cd3108e0b9c2bf872902b9040e071804b01ba027409d819d027e2a3c2e583a90206330c30d865c820719cc04e80dd009604fc09d819d151e26444f583410ab21c744558b6f114622c40cf8c85132a025c548857f01c6068c4b785c7074a040c1bf872b0d361bac300861b01c2196454641038ce6027406e804b027e04ec0ce8a8f132227ac1a085590e3a22bc456819f190a265404b873d01c6064c3cd810306c20572081c19d11da06844db81a312de171c1d28cd31502187c37586b71789038e02580dd013a04ec0ce813f151e06844db81a312de156452e82f1008a038c339899113d60d0438e88a907ea1f8c3cb8a870d160aac53a40e381ba012c04e813f0342067409d89b7034625bc0228279151e23b42e383a5033e1ba437685f301c2038c073808901162294541863d215a27ac35586af0d5a199c08181d919dd038e0ce81a312de0e942e386ed01c218040d089b7008a09e417887850e0e0fd443b8659151a) (ReplayFast.packedGroup 6 0x740d284291d1d185e1858a3e8c13404c7f4884503620f14304867e8c2714dc21f45ab839617542d58b5d08ed16be16d829e8b573abc75685a39d0a138c24f882f1fba168c1f244bd897a153c2d785aa8c230a0c13345af8b5e12d42e984af09e2009c1f684b1022a05bc2ac854c8c07069442b801d0ac516be00e81a5096a215c1f685af0ac63a722d7c1a50b9e41bc2e98b49095d16ae2a784b50ba63aa47598b87034e136c80a85cf110a3fdc1f684b11d2e14a42ef86071d62116c75684f51d6a2ce4742454f896a14c40d2801d0a9e0fb42bfcea30acb020c3ae454f834a12d425b885707da3a7c00e81a50ac514c675984b71d5d14360d288572082159225ec50d0af6153c29881a510ae418425e847988f20f6225ec50d0af6153c29881a50b9e1d4c2ef801d078a101442b904101be110c2e8857f080200dc6d8893f0ac612f22bfc4f51dce15fc747456583e224fc25487e48a6300740d28ec10bbe3afc2e787530a6213d42b28ec28a9f14342bd81a50b9e037c3a984430a9e177c76a814104960f646d68a9504ce007c14180a28a9f177c00e81a50b9e1d4c1e2840710ae174c2a7457b9d52069c2e787530b4a3ab42ef8eb1028215ec6d34599918a1b2a286c5d50b32069c286801d0aa2173c3a985df078a3b7420684071b5e195476945a989c221ea2b0c4e30ac114360d38eaf202a40cc28645a5834e173c837845b07c6168e2ef84071d6116861ec8fd508f1167e00b8da68b333aa475e85991d7600740d285df1d7e173c43d875309b614c22ccc01d034a173c3a985df078a101c75f4587850a099a2c2c1f30abd16062b1883710d515f6166857c8aff069416685df0afb215c83081d303e207cc6d8857b803e00dc5c245658da600740d285d3202a173c44287530a62136c448829e8ac7020c0034561834a21ea2afc2cd03a62dd444f45098bbe1424772455d979a0f122acc32702cd155e1e2820107c915560f8893f03a212a611a84a88aa7159c2e64551803a069406f8881206d153e295800701063a82298c5d102820f142988da88a6741340e84531880a19d2297c03708461002296c5370106402a21ac435094114ae19282a08a232c7421f450d894214d429b8eb706523a5a284c1f30fca140e12983d889b306c433c860c897b3a8411a826a88f3094c0c044639d7e10a62038a9a8827069c208c535206d103e0f984070eb50fd616486ca80c7110c03143cf881207c43ad43c9a12e149428d83fa8783043484e8114871f058c11a80a6871b0c9c51f438b906612821c4c08110e90e1e00b8c4483b7068c0ed4385810624ca127c5f9049d0e0e040850286ab066c5f241458bd60512059c3550165037e00e80de815700ac05543818bde29ea1bfc02f14d50df60d28ae886f702044f4435b8cc62ca21a0cbb721410c3e12d88cc85eb00e43c542ed8bda00bc26b90e0844719c4259422184460e8c11042ab848a2af2135c027111d0956338909e847317ac3b5409786de025a101c373194107fe28f8c9c83c317f460041d98bea31920dfc37b177d065e1bd8c5c818b17f40624193917e30d20c2c5230ffd05fe1848adc82fb1464590417b892e185a0bcc5e9158505ae33882a282d317c45de41678ce20a820b2c6a10c1905765b584e11345051e29484db0965051612281c30392008c1178c61053d050600b840d078904be0f581ed040a080c614412d876617f42ee4129880e16fa081c46104ae269207fc3171769039e2a885b10a9d038e27583e481c3199434a40dd8ad61c8a060c19905da1fd2059c32f05c61d8204ec45b1da9025e38280698b1e1cda025c5b9033a067c1cb80dd0166025c66f819d033e03740598097009601a40a2813f018202742bd8a0101c223644ca87010bba18e411840e18b720e5c35e873881831bbc4ca409d833a067c06e80b3012e02740258069027e06840a289a70a26068c4b187410b72064c1cb80c106fa0d544fa80e301c2282438d88ad108e11e44fe85990e6d038604e874101ba012c034813f028a06740d0819f134e144c060837d0166025c1aa89f501c603843ea83810346258c46c85b9072e039c4fd80ff114a18e40bd40ff811a08e2073c63d0461038e0ce819f11b2155c2aa8a0913f616e41cb87370e721afc31b40c1833a067c06e80b3012e02740258069027e06840a289a705ea144c0d1896311b21d042e385b90326172c1cb80e301ce229419880e10aae15542a98a0913f627fc3188a050182180430189f90e6e1ce41e486370bf210a2070c8af033a064c0cf85af0e36038450440e7833e068c0ce89630326039c2d7847d090627ec31a8a0481cf06740cf80fe81c7027406e804b00d204fc0ce81a1033e05144d382f50346258c3a0819301ce229407180ff8aae1554504863d13f5038e06e819f033a012c0348145032602743a0813f0346258c0d089a705ea039c45280b3012e144c46c85b9074a0ea41cb80e3141203844208b6f0c6618e4502827d037e04a43eb860113da0cbc39b873913e61c040da85dd0bf6087a073c33104ea1e6a071c09d01ba012c034813f033a06840cf8145134e0bd428981a312c61d040c983350e361e6c456827d04ea211c50288a508fa18d44fd40b3813a03740258069027e06740d0819f028a269c17a85130346258c3a081930dee15fc1ad80b31412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x220a449c537106e209c5b18606912307bc5d7476389ca1e4441a87628a9f153c068488f802e378a329c6570ca51f5638f87d51909222e38f8696910714d43548779094522061228b5a90db173c41a886c877b0ef43ae486d90d614dc041886c90f305d40a748778a6e2c74309487580fe386a437c0811d451a8615286a10d291db625b876c90db136c530840290b712dc81b484f810231420d7cbe1035d1bce3169089046a094c37944a983e612a2424c5950e6d21065a5822a8ec71d8c586475980fe05d44208758884310843718620908f1c4c37e478180fe05d43c0875890831e3c092483fa02a20f644286a8813722fc04d4833810201f4708482b8cbe1b7c34a47ff84862d6a3fcc53b087d081e0ba872711f1026e6018bd5040e026c0f581c704fe0dc463683ae84132d9c10481c7186607123f8cc6d00a11f5e0ba907e8fab1c2439cc36f0e711f4e45d826106811ea634b868f06062c2a355c1a70d551e9e3a98ff711060f0a3cfc1a720951e7612b80bc88a3006c723444b889611423cdc5e71ce51e5e2ef8e6a8f2b179c2ef8ee48f17179c2ef8fc688cf119c23285cc8f131d4c7fb88830b7d154625b85508f0b00743c2443580021d4c41a8435078d1e1e22f8ffa8f0b06943ae4783834e06947b747818f46053a3bcc835110d1dd63a988350edb2d841e2476b89ca21ea3b1c1430945184e04186128eb7020c22e8c99189d1d3e17e86ec886f138c3ae85cf20de20d42be843709451d2622d90508d1b17a4346473d89c621aa39ac45d11651cae2f585e70bbe3e42394c4b710f51c762f385df1f5d1c6e203838c8e3330e44178fdd09c62b7a38bc5e70bbe3f2235cc5df0d711c56505838c8d7b17ac35e470d8bce177c73c47038b360632380c5e91cc11bde2ef85e71ec1024e3bc80928de707cc4b881808de312dc61c46dd80f6001a36cc17502491afe27184b713460e3235ec5e91c851aee2f48e248d73179c79146b78bbe395a358c7c11fa51abe888894e8d5b2f840d846ab80fe1d72350c6d10c191a362f385df1f8112a60d784a903011a267ee87628d0f03a404f467f854a06c233dc8bb0ba209841e682f517760ee2113c1e903da0be411344d983ee13622c0c4e30b0118ce20483e28c5b0c9c118438b8a6e020c1c5462b89c614dc828461b83e607dc6f5460985b60f322bec4e307cd15ee27189d11871157e82481408a9f0ddc0c64531878a08041c6c4e307c905fe1238cac825308f411840ab82fe04a4055838c88a311442e6440f8b1a2f0a055c03d0bbe174463685d5081e02ac007440f8c5a28fa1f8c40508aa2d3a1c6c12902fe0a942e985df071a15ec25a84af09b613d427686e50a6200741f8840f034a174c25784f50bbe3b9c2be8e8e87e3177c7608ebf1d861b4c0138ebf0baa169400782211b520fc40fb840d15c914c62ea8ea91d663ac475a8e850abe07d432a8da6871b05fc2ef82a50af614c41c681a5003a153c30d457b82fe04a42ef82a50c5615ec00e81a50bbe0a942d286090cf515ee0d28ec10af63afa315c1290bbe3aa4758862b0b4a369a315c1a72222050230dcedd096e3b92304c1f303e236c22d5c16d021d16962ea86548b47174c18f82a306e208ca1c6cec1096e3af2094c17f02520e322aec3030dd9118e32286d7014504a609485d30aba12d451f832708c516861808bf88abb177c152855d0b41167e206859e8abb04a42ef824b147e0f6454a834304b618cc2ae459f83ee1d6a2bfc19f0346027a2aec5d1196a3ac41d7840708b631b401a859f0ab915960b1814c8ac30d0c0b54129854a158425a85310cfe177c0948edd080e009c00e81a50baa159474f847702da00d40878daf024e07dc0d8804f04d71dcc3da41298bbe00740d284b71dca1e1c49782351fd204a4221826b0afd158615285df0ac216867568ed71daa06942bdc92f003a18222b0c5df0af6069400e85610c5515ee2d18eae897b0b6c0f343cf86960d0c118438d82fe12f41e784b5071a174c231c4af0962162c1258a3f068603745848a930ada191405380a5003e1b5a207c1f3036216843d943cf82fe0a941e78ead1d76069400e85df0a9e3b521e7c4bd02fe0a942bd85df08c6103c1e78db1003a069406f892f0886404c0d98235034a215c00f801d014e158c0b68ea08a130ac41d744bd82fe0a9425e8531034a00742ef8509096e3af42a78edc8a13142476044bd82fe0a942ef84bd1d5a3aec76a81a5003a153e0f9867a897b177c15284bd0aa23af42078edc88c700740d28462897b169475441df86e201420bfc4bd0b56186c0bf416f804e11440b780a682ff177c25a85d3013205fc2a784af03be12c2342c81507c919fe76b84b71da518de2e985d10c6d0d2638183488c6f13b428e84ae815702ac664434986921c8a2d5c5ab0c6e12f2319c01d034a173c3a983c5080e10243198db08ceb07dc1c3465989d63ad2316c31f0c5918de013862f0ba618da0efc51b0b1614042ea85d30ba228fc1ec8477012e077c363463782ce0a7c16982d70c5918ce01a879e8c630ddc0c8462f8342067c086462d862e18b412d83ae8c5b0c5c117823d075d16ae25e85ab0c3700f42ea84768b5712f42d5801d034a186c76985df0c5710a476e461b897a16ac0d285d50ac2177c2e78ed50ea605046d68619806a11da2b0c5df0ac2) (ReplayFast.packedGroup 6 0x19ac33783031eee06fc4a3869f129506de18b819704620c5c48e839b122e06940d38d171a26036c02980b3000601448658910832f036c0428003034a069c5d98223127a3dc40cb83af062e03be87980ee832f06940d382d51e0613947bb40ef82be062a032c1a5034e05cc1e5806481b702cc0d281a706ee097c1e589b711e101964d9831c80a702cc0d281a700a6233c13a890300ca03bc12f8ea901b6092c72040ef80a6233c13c88fb016609d4481822900ca03bc0428003034a069c40d83af048e0a6c0eb8ea901b63902077c2ff03f9019602988cf04ea09144814053810a22f4032894504ee09ec48188fb032e06dc12180ef00a6003a0cbc0b30452000c0cb81d704be206c14d4197816608a40428197043a20340fec2f90535065e45e805300ba003a032c085092e03cc51f86d7010a02cc00181a5034e0c9418b831f0452424c1d7890311e209cc47d806505f2083410b88d3122e064608c8f028167242c059827104de25140cb88ce8167242c0fe8085000606940d38191119e0d9c47880b104b21f6c3e387e901660c5c18f83af05c208b448b82f905f623ec469804503f108b617081a7059e0b4408f81190d3624f44698309128e1a7c4a585950e71066e2bc83d902e102ce48581a703fa0644467836711e202c412c87d90fda0eb41e5819b010a000c48e815111c208b424089490e7e0cd43d582e101660eba116c351045502ce48581fd06ce23c40d38191119e02c412c87d90fda24740a888e10fba0eb41e5819b072208b448b891d0902252439f833501661eac48882e701f6234a240c579147e05c2116c90b0322233c1b388f1016206940d382d7045a3aa21b3c2f304650cce1c9818a85e70c9484941fd86ca0d5c1b1894b123a23c41928906832f02144ca4191810a42244858191132a25120c8c64b0c9a252c49a8c2317dd060e192815e82a304e41998310810b02144678291128a054448583950c9619344a5893521122fba042c15112160e7413481a7030623ec143828f120626644a289a711e202c41b182590fbe1c1c36d808501120234470892d0aee05c20c1c395030606440cb89a51295060e1d1818703de05444858269034a069c47880b106c609643ef87db0e0e1f1c0c18ea91b4e03940fe81f9179e120430082f30bf624944298946830f01140c388d28307054448581a704d223c4058836304b20eb40cd823b12060c3c65d8e870306245c08c82e511a61f143d541839206054448581a704d223c4058836304b20eb40f7819b01ae32ec0c1829312220cdc198c2eb0f55060e4818151121623c41b183cb123a0cc40c14151872a09fc4d18151129618b439b42f19eee1c9c7bc4183919e23ec0cd81a5034e060c48882bb136d05461ca89a304fe0a0c467828111f60a144a287431792063c47883671206054417888d302320d5448b8337066226ac48842f184fe0a0c467828111f60a144a287430336240c1d182690f8a060c488818705e20b9448b829304610bc60d281a70fc1061e02080490a4a24920c1c269034a0bac86141518b120d9c467819b120609a40d281a700ae234c3e2818312220bac3d5876102a21f243e8818703f2036411b4183920609a4467836700ae234c3e282f10b120d9c0cd81a5011208dc3e687cf02a21fd40c182e50272245c4d5c29312391f1619b833d12220bc607d88e080af06940d3804505e20d540fc833706621f14488891d00ae0a4c1678916934726ac1e5859b134526ae14188cf050209fc12d89ab134e23c401389bd138b0aec0e049bd834a069c4dbc31d1d5226ce0ba8f02935716c4481839d034a069c0b888e10112390415d8c08934f0e540c549a3934624d24d2c59b126a193c48582850c9225124d1c00311be1e640d281a704b6117c7544999864a08aa4cbcbdd0169265624b8bda8f0706940d3831d1d523c0c0ba80b511de1b5c01b845d0f050e061c082a09323198c25780090bda1232061c0a10916030c5444429803a0694214498b88162ec2246c48d21c125de4cd869492e301f4222843e8d230bdc17e8690891b0f6c24684b092df094c3cc496b8bc21d1a4b3c23517911e1e163913083c702043c341db83c6076a3bdc0810ef50d5613c8354813700d404d44218bea1082005c5e5001509962fd82648473178411c42c5805a0b124adc6690b5d21ce01288728a5f17d429749518bf23242499c17302c118ae22e862a92570ecc7f948af80ba089a096c6610bce04b2384c71f0e111826583814088d717ec3044029805211aa33dc0390cf51cf627188af0e791f4e01e87d2916b00e42fb88b4923f1fcc6f748f3876642b2104d0970b7605c2005c00b001a0822476c0171bc9238e01d847691bb00f480b48918b9e101c55f46538ca6224246cc71f0c8d231627088b2917f0c2c1dc415d880e057245dc407139d22467ee8fd507c622440e848b5917609841dc82f5045e0c8c10789009167007462944358b9e10d43ae48b182ea4232457c82f1fba2b7a456c4b50d2d22ae12d8a5285bb069c3ae426585ba09940f648a98c9a182a36ec01b0db908262fb82088473197c36f868e8437086c11c474989c614d43a443bd8a6e020c81b83bd1fe912a683084a8914b116c23947638ec6419a441c4e511050c760d381a51e4d0926124831d0461228e2218646912b14dc3034883859a)) (q (ReplayFast.packedGroup 6 0x46c4a140ef84c2000c077819102f601a4065866b05460bdc0a8417b84c6000c337862d18620a8a034c26300d205ea0c8c00317fa0abc5da417b91f2098400181a5034e0f3c5da82f7060224640c888d481df098c15081fd0cca174c86c8b31053609840d281a710b20b7c1cd82e105fa0bec06e81b711f22564491891511fe255446a819506b21cfc19a80ef0cee0d5413d8f751f6a23444908c2f182205ea0dbc2a10ba6436459887a5019706940d382f0818f08cc02980030b220ddc0db80c711be0632063c0cb018e09841bb8591000606940d381f9176a2c042eb866b0cde19c40fe8f031eee3de47b884e50e4e250c106c4ff09fa145c1ff41f983f20f3c14d41f9873609841bb82df03af0f3c86c41b784660ddc5c9805283330ac414d418784ce09fc11840858516021206dc727121e2fdc47c40858b1a163c486405786e60a8a029c0db211e036c02b805300060c5c18f8199010a061c0cdc30f075d066618f831700060b545da88cd075d065e066870301a1061e02b831f05be021619381871216065c1b283630109065e02b82f911f6061c485826d05f6234c0cc82fd128e1d04170829312220c5c19280530152069c12c80ef075a25243d5819b067223820c3c05705f20a4c06d80e58452302206dc05700a6000c0d281a701b6065c18f832701ca03fc10b82d51eed039602b81970526244418f831700a602a400181b705aa0ebc1178269000606940d3890105120a2c47d88cf128a0bac0c3848303f2039438387ca836f065c193831f01b606940d382171eed065e06d8057034a069c0db837106ea0b648448196836f036c0db82a103ae015c00182f700a208c20ebc91d00a606940d380db1a2e344c02b80a90006242c844822b06ae085c7bb82d503ae23ec13682590fbe0eb4383820d12220d2c1d782890516233c4a281870de90836197833083af036c11581b70006206c15040db80a60984119805705ae0b4c0018317075e0c94029846b04c24224399894b1216193c3258935128a0a4438188c280af014c00181a5122e015c06d81d721120864106846b21420304119822f063e240427f8733060a24f44a588d30d460474785420d83ae422402b81a5034e083433582331eee0c7c10b420d80ae036c0eb9089053a0c7c10b820c843319c414f42178d36069c0d28f790e662f1a106c0db00ae06940d38f7703f719ac14f41d781b6015c029826104c60a7c0dbc1a5034e19ac33781fd032f3ddc5e38f7881b70ac406d8053000605461e78bb482730c7c11940db80ae014c06d82ff000608cc18f8b8e81b7245c485835d015206940d388fb04da0b9412c87db0f8e1fa40fd82d101820ac415f869b0c0206940d386e71eea1b4c4a340c18072079202bc2bb00ad02160cb88f080af245c02980a90006054414d831f010a015c46981390fb6036c4858bb504520c1406040db8006069c12c80db04d20eba09cc05711a6245c14d8085064e244417181a70fd20b4434d8139061208b44a388f10d3e065e0df894a8273245c14d891105c61f8c18f8151000606941d7823b0271015e48b829b010a0c7c48882e302a2014c0548003034e066402b8bb5075e242c134823b04b2240c06083ad066e0a3c3d587431289015e48b829b010a244417180530152069402b87eb0fce1f7486480db121608a409cc20d1205036e1d181a704b209b4138826f11f625144678219092e1972042c327063e0d841af894b11e2167439b4057863e0c940d3822d059e23c408e818d0b2e24f2029c05700a6021415a8150810b015c15d8084816719ac151408580a60a6c0428003063e0ebc02b80b304520abc2f5902e8183070c032c5d3053d014e02b80b3010a000c1b88177075e0abc17c805302722472029c08501660dc4001805702ee0ebc17e89470e82019447882af05f6234c4888053065e0d6406080db0fda0c420bbc31717f9054618b829a81b723c40ca80b306e2015c029808500060ebc17082af05fa0be4488894701de252406d813984520a64565814481b723c41e5891d185e04e4470857902e101961b8800311be062a02bc1a5034e015c7548065032e2ecc16d8223127a3a1475a84e51d5d01960d280571d0a015c0d283cb1d2e23c465b81a71d5232cc06d805301660214001817700ca0ebc17082d3122e0464469830906020c144a3891111f605441978337123a08a44814151834a069c3b087f5067e1f2486487e903f60aa436982d081df069419d86770559019602b81a507963a5c4788317123a04e447083511959015e06d80850006019402b82d3075e0f3c04280db0006019402b82d3075e0c5c05981d711f60b6c029891105d603bc18b891d065a06941e588f1032a0d640db87f50fda054418988e10dde0d4c3998939129506de67a817519b5015e06d80530166021400181a5122e065c478835f036e0c5c11483af12060b8411687eb0fce1f2486480571222083619b82a680af0b841af81a5034e0c0418182ff11a6251c47d81190e8207e40fd80570082181446786d7128906de0cb88f10796036c04281b683fb19ac3378732836f247400181a505460a6c335866f0e66252c15883af069a0d3c470893902723cd20cbc0db010a000c179829b05620adc1d7406581b60214001806511e2065c0db83af03fa0c9419941fd922e06940d382a30536) (ReplayFast.packedGroup 6 0xed409780cb00060b4c00282610cf600e406a88c3001e164c0a2848b03b611a42e682f507d21324146805d02fa18841134005834a031c04280051d2e3cd40bb8053027219c429484b30f5e032c16d812f0006065422f88f9121e24ec0588593016a122c468400580a614ec0bb81a500a6021406381390ce214a425987af01960b6c16b82d30592136c0978003000a34bc6998f951e1a3adc0ba812511f2239c3c6878f0f220d943d08811110e21a43538f8b0bfa00f40f4813f06160c5c149890102920ebc47488e5067a09a414682ef0fea23043e78089046d04fe0298529034a0214063813900d204bc0b388eb027e042446b417781960b5c169800304b60ebc18b81a500a602140638187027304e479a85351e5904e629d90cc825f031c065812f0272097c0c54139818e04bc09c818a825f032c063846b037e04bc2cd8177079a175c1dc80c1053d05de16b818c828b12243e98468825f00e41308003121a034424b82910cba17dc1dc8bf1063e294207bc31717cd039618f90ba8183098407b80c081bb079c40d822e8197031c0428053034a069c18e853b1ef1031e029852900060f2c06380dd01960dcc3cc80511791037615880c7864a014c294815f0796021400181a5034e059c14d83730f3208c413f8351075e0b4c7bc85351ee1021600188df010a0abc12280c705f23022063c085018e0abc02981a704320252063c12f0321021600180c701ba423c18b831f075e08ec18780e50e46199415e8085042a0512072c0530a52069c2b880690129037600188de8197014c29483cb064a000c14d879904620ddc02840c78006031c11d8241075e0c7c09c837105760a6a063c17700060ba41178285152a0eba04ac0951f5a14ec79d40958a6a14dc7a140698ce212c2029c069018e0c9c18f8317064a014c00180e7012a0ebc157821905f20394063831f062e000c04a83af00a60c9419380e700d20abc10c82fb045e090c651810d005a01a204ac0cb018e01a411d8053064e0c5c04a40cb919a01a205bc5690a9902561408285010a03741744085857a17bc0e14069810a031c18f832500a606940d38095063a01a4754818f0196025c05b8f0302ea23bc0cc864f0b0e239a05bc8f91276307c05b8611121d032e063830b064a02540348455034a069c754831d000a110441187a310f23c0a034c053018e07e418b8003176a0c9419380e700d20b540a84069834a069c04a81f900a6031c04b831700062ed40db83271ef20c2c7bb80cb11f201a437f821911320b2417d91371e06235408d86a883f306dc0d381a5018e0c9c04a8f79064a0c74042830b00a600145e180e716e2136c44e8f6f007613d406a80cb08aa1bfc3b28440836f031c0ab805281ef0c7c00182ff01fe2e3a04ac0c700a6055c07b80c7063e0c5c001809504c2230c0db82d303b60ebc14682f4836f03dc04a88c307e6122c1308085214211a207bc0c7012e014a04ac0c7064e0c7c18b832500a6000c04a825b075e0b4c07b850b007a31b410c80e681ef031c18f83170006025412d83af05a60214193832500a603dc2a581518562086207bc2d30b76159c0738671095e086428083031f9d0256001834101ee025404280c7063e0c5c00184fb0a0219c416d895b0bf61b1c0f383031036305a07bc085018e0c9c192805301b716ec2a64095810a031c19383250616000c0d2822d012a115405a84890916121c06280f701b63ad47858f33073205d447c864b11e903de4a189090c96250206dc1a501ee3a1406d8f0c81ef06942758f2b1f16081c75640b5868211c204ac22d034a078404a4085818e0c9c18f8317064a014c00181a50b6216342c785910b1607e41238259043202141f98c57045a0b4c1d7825b012b085c4868bdd016a3ab432c8e84810b021406380530b1a163c2c881f9048e0c7c192830b00060c74117809501fe06da04ac0c700a616342c785910b1607e4123825904320c9c0d281a705aa0bec78180cb02a102160fc80c700a616342c78591048e0ed42da832504520214486809501aa034c01983d901ed02560d281a71d521e0c05a800f012a1da2042c0c7045207e412c821900a60c7c18b800305a602141d74259818e014c2c6858f063e0c5c12c822900062434145850884b30ac406380530b1a163c2c881f9048e0c7c18b83250616000c1d7822f01fe096c0db831c848f0aec18f8317000608641228c0905f20ebc140828f121904be18f831700060c3c1d782d3063e0c5c001830f075e0abc097819b8bae0a7a097c31f062e000c09780090336174c14b8c15038e08a41028b8e8337000c18b831f053e0abc0cd422d8cd60b6c2fd86ce842f24c44a1864f121107e60638327064a039c02941b7834a069c754825304ce0a140db8f02833323e40cc88ee836f05d41cc88f90333192447a4187879e059a0bdc5bb0a8d03be0b58cb902cd031e0cc80530466031c077817b03f2061c0d281a71e061bbc1c8837106f205ac1518f710cca19ac06e8f77019606dc2728919128604642c584fd0a3623520fcc23302f606940d3819903f23de20fec0510c5907e6119866f03f20dc415141f9846603bc0c381998466097c12d800317ce0ebc1698198836f23dc47541958e4e3cca0c8c2af05a60a6a0bdc2bb05360a842e988590f4903be0298233018e03ba0a8c8f911aa))) (q (q (ReplayFast.packedGroup 6 0x1160d181a1004a109c0374043808602cc02241379faa09da059c5f5076619bc85640458346067405988c3038a011468a801505ca2574041804b065633da022c1a3033a230c0598043007603340e280450076068c0ce88c30b8e16e42e088c9064e0e0c02585f90a9213d44328c2c808b08ec1298045026e327a022c045190e005437940458026094c02241c58b960ea432e83a5044a068c0cf87fd0b96170412285eb0c8607140188452826f004c022c07d0a15010e05981a3033a230c1d2819f073e0ea41cb847b0b0e199c215804519ba04dc1128ba3081607d44bc8a0f008633643fe82451902022455d4043816611ec1d48397074a0e7c02281371746102c0d185870cce10ac0ce88c3044a33740fa89790342270402186f2826f04dc23f8586808b10b40224137801a11a2022c0b308f6011420585870cce068c0ce88c30b8e16e41d2819f0752089423682070b12157c2b08d25002a165427d89291a0a167414c895d026e04f4532459d834606747ea89b503a211544bf45958b2a138c4c084cd095d16560d181a10b2915862b082068b2b25ec02389c68b13081c1d283a9044a08ec2b0c0310be23092022c5870cce10ac05981a3033a230c1d283a9085a08942b0862d008a1624122823a8b1306740d08982808b068c0d0898f13aa011457145618cce171c2dc84fb076a15dc36186c1064e18b484c86390e1510b62c385f30cce0c9c0258561215910ae2e385cb085a288c21545878346067446183a5072e0b7c2c0c66f0af30c9c1514577864e05aa23dc47b016515861da83630ac111ee0d1819d118634e446483272112094c025895d0b7217042a4816b08f60b2413986b08167068c0ce88c3033e317c2b1892918b20c9c844804b016614a42bb8c67034606744618c5f04a63f4c3e0845b0f5911a62dc81a3033a172c23480ce8aef068c0ce803b019e033422a82531fa6422c30345638ac615c6193804a8ac723242dc85c10a9102ce62a82c9059a02cc63b45618b7217041da8548835b07cc0d6455f8346067c0d08965008e26a22aec04d0ede0a5a296cc930032347a290c4b516e1142e0e884c99faa0a6211dc4c904763502284c811110a227a236cd3908da317a264c1f103ea349225ecfdd04ed121e00e81b089030fcc251447b802e3534238c19f034213345c143d187a212c2236c40b1a8111661b081b0886f116c22c443588321fda208c01304e50fce0038836877b001c34243ad89c613ac6bc43a788820e664108290840f0e641038d4c8733081c6aa840b18c50e4644f838b910a0a121c1c5b90b820e5c02580ef0a910e061f1800710290d9e69e853719ed0d9622e83e286c716e40ce819f0b82056c0ac832b0a8d0d8613987b48007000c4f3435f8006262a1aec0030b510d660018af086af000c3944355800610d21a9c0030db90d46001883e8683000c3b1433f800621b219ec00308210cee00183bc8673000c3b543378006216a19ac003074d0cce001875883c7000c0f1433180061d6a197c003086d0cb600186ae863b000c7f1431b80063262189c0030e290c46001855e85e7000c29642f180060e2a177c0030ac50bae001858085d3000c56642e580061d72171c00307050b86001884e85a3000c81b42cf80063fea15ec00310f50abe001846c855b000c7fa41d580060752154c00316890a9e00187b68247000c091429d80062c9214cc0030ea10a5e001874c8523000c3aa428b8006215a142c003202909fe001892e84f7000c7ed42798006173a13bc00315b509ce0019066800f000c0034077800601da138c003147509be001847a84db000c81c42698006268212cc0030f01091e1db82418b9617045ef423b83ee07d468a42378006229a10bc003164d0856001904a840f31c463784091ac9081606680d3007611a20fec4d109aa17320fcc0030b91063e3328b6480cb0814157818f00ca071a0f4c59309f9079e28f899a81c3135c2f680e083bf102c3068b5107c9076e2fd907083af101c2ab40578ce20db402b41c3857608620dbc2db0ac2256a0d3c5fb097906962fd82db033707ac14081ec82a30b4c0a841998a36148425741958cd63f3c11681918a3215720c7c009033607aa0c6c66b0b5d062e2f287ee830f0d3c391417d86362cc20bbc1711f8a14ec7a741718a6e14d47ab4149850201b20a2c5d10c7d04fe1b482de825f2ed413082df01fe075a086c23b0426071207bc665057a0e0206ec2930f6201a206ac1a51121032e17b862d03be4222063c2d505620a7a060c10d022615cc0b840b58bea177202ec07f10f1001600280538a6e14ec7df40059e9a14d47a3400381ee00140298529064e19bc388800300ba02d414e83750462310c11940b5800a422402e800500a614a4193866f0e22000c1bc81fc810b0c9c5e0405d800a0c9c3378b00800b014c00181a5010a031c0658139000a08640b5831f00ba037400281a500a60214063813902d60c7c18b82190196000c12d850880bb00140d28053010a031c09c816b0a5201a410c8c47019617dc02e825b04522d3202ec085018e069402981390ce214a425984db00ba032c2fe80b5037600140b5831f0bf61ccc0978997121902d60d28e971d6e2274756405d800a06940298085018e04e40b582190182032a002c1a500a6021406381390ce214a425980690a2a) (ReplayFast.packedGroup 6 0x27945558119011a2de2023c0890b721704021854d00b6171c28083970096088c18580450b9e11ec1d683a5034606740cf81a10c0a230c16f804713622892023c0890b721704021854d00b6171c28083970096088c18580450b9e18142348033034606744618367074a0b7c23d83ad034204f409d808b14fa26ec4ba8047059a31da021c0430ae1022e022847b075a0ef2043c3b10389010e0438042811322e40d08043034621cc02d85c70b720e941d48397011213f408d82df043a0314045809108f5046e2dc85c700b6022427e81a3033a172c461846f03c103162dc85c709fa068402181a310e60e941d4839705be0874062808b8236178c2fa841915a2022c31380090cca10d4345829e823708ec6378c5b03e6317a062c47b033a06843bf40918122047c08e90a4812311ec0ce81a1138e0464531405b80b6081c02183b10bd230f2046c2930119016e02183b1012241cc044855f08f601142fc811b1a0233f4271805b08b609c202dc0c500b611a4114800900fa15fc641418b897a15f208dc083023504ae22d8af88237011417240d38a6a10fa062c083010232ba052c3b1100d02462f48042811b0e0c021408988e2010a043c5b90b8211c42a4404580860114008844f0111016e2dc81a3033a172c102404580b60044021847b0b8e16e40d1819d033e068445c80a50032004c62d847110e60114691852d09f600cc04684e30c5e32d40488175010e2ddc67940a59172010c23d85c70b720e940d1819d073e0ea41cb81a1190e0054626847110e601145768035084e2e0429684fb006612d4645807509c631f40f7857b1872295429940878346067c51280871309024623d81a3033a067c0d0811f1362021c4b0408d88f6171c2dc83dd09c613ec048405b91720044021847b0b8e16e41d281a3033a0e7c1d483970342029400c8015193e31342388873011a2e0427d852d080a138c1c6880b1022210c3c7805b12ea04944dd82e7016207bc0f9806d006a322a058c60b0c1a120c13e851309cd016e0d080430346029400c8015189a21cc2968397074a0e7c1d484711702327c23d8011011a10141c6881520c2138c2e385b909f6016c02180110762003a02dc1a300b600d40198c8b18fa07cc0c080b112f50296008804308f60e940d1819f073e0ea41cb81a11912004c62d847110e6348c296808d080a0e344089033021e12d461c4091834606740cf8975010e2802046c1a3034201d4463806e811717d42e385b9074a0ea437484fd0c4e14bc062821c8093008c0c540438b82172c021804908a501de33884cf057e1a5a024c043004e09042bf40438092034c03b8043197d01de0698327009611ec02488c919f605d404582350106034c2dc85c10a5215242ac82a500ee323c2c48297202622e40d98d1a80ef11ec02488c919f6034c044801104ce01dc22e8d4c811701240d1819f014a022c64740498092004400d85950113068c0cf80a080ef09644e680768093068c0cf8091009216bc4eb80d28093034c0ce819f009224a41b140498122034c021844500fa012423d80d3008632bc0038809088a022c044811b05c633f445c8cf30b7e1014095408b811a022a044c19f034226bc0d181a1139202244af409181a6010c10f807b088a18b4024c2970eee067c0d082350122085425a8111054a085c18e83eb046e011c0248cb5036a270a1f5c3eb18b600845be43eb8342067c016810e811b068c0ce819f011a27ec0448972811b068c0ce819f011e02344b142478bce236210fc0d30086087c23d824718fa09642948570843f034c185804b12ba001c4138529048e181c021845f18f9034e1f580d3043e16c412385c88c0b14ec66845c988f6068c0ce8ca90a76165412c8c7d05de209c57c8455019e00ec22d8c928b2b00742ca45b1843e1dc22d7c9691905087e03e85b90b8223242a680d300360fac0d1819d0b62230c10f8d0f19ee111428585351a0201a425a879e843f2324069819d0b7217042a6801b08f60684222821f0b5e35f429b8481153e046c4ef45b1888a006c1d2839f07520e5c2d885c91a1e2dfc2f7c5350a1517262e485cf88f6173c2d48d7c8b9f11ec29b82588b930bcc66245b18b7217042a6821f80d212d410f45af8a76142a2d4c53b04b1087e00d821481a70fac46486cd191e162467d807b1aba16e40d1819d0b82153429d804b043e001c14888270f42110421f814d08aa023c06982291049167627284808117068c0ce819f14d227bc045896c8b1300642c445959172321a2c4c8b91a35161e00d82e487d70c2c1f5456389d609c22b0c175194e0a420a5c1750295157e02585b9033a067c2e081590a95142e1cc843e848f009c0d1819f048d137615f855888ff117c881447b88f62014640447b80fa22e466c846d80320b921f5c5b90b82012c1f5854c885b4104145442b888a0852123c0a1048e15fa1f5c19d033e05621c1c02f0c5d099e02183a9072e422426e908900860ea41cb8267044b0ecc84c862d064e19bc15182db0c721d9a10fccfb197e0964670412b840e2d3c021812a840f010c1d48397137107162f485dc816709144e24043874a068c0ce83a90342230c0218033133e10b40e280b307d6272a0e2c42d008600cc0d1819d11860e941d48563076a19b40e2897d0e76087a0e2c7f3008502ce021803308d1)) (q (ReplayFast.packedGroup 6 0x1c7c32086610d1e1aa4181865b04fa163c385836b045d09f63428c850e5e09f2307c5e70e3e1904330868f0dd2183c85646e9848e179c38f8641091e296a366c5b30d991b86790845d1d251b763648df503e6379a1f3c461097a0f9a36dc5f909ea0fea36bcb1b04f119664ad82db0bf619621efc45b07be2b7a345c2190ce2088c5b8868b0d9e17cc0ff40db8b16036c28040cb8aee032c2ac44e7864a1e6427382308d8714dc17044fd89fa12ba15cc2b3057204ea303c01f12550e5e12b839687031d4c41a876c842f102422d8380842704ec10b82130381141e00e8f030036388c215c5eb00510fb630383b51e220fb419e8f150d863bcc1d88f0f0a0e388c03e842a8d870fb430383b505e23c421f6c3b51e220ec478783ed06763bca1f6c60707da388c310c07d05c90fb61da83b10d8612d415f83ec8c0f0ec478785d50036007471180291e050eb620583ac8b5f19ac1d4454f864a0a6a28fc03301d2065a147c2c90c0d02ce059828f184d120e03e8445054d119e0b6809e884317d420c85e30c421084370851f09050fae2d789da820713ac1668102809f005c3b790131fd2013c09383ea819f153c067417b8b6605ea089c46702251b3639686eb07461972364cddd1efe07d47b646c396f63c42358c45f059d08064a7820115491abe03e82ac8d5319842f3888a8d1705ac04b86c88d0b19843844677843219660f6816a818b174c062464f8d961b1c1b7884883db066c0f68c6d06d519362f182668c9712cc25884f1098e04f2289c513149118fe01785f10576068c14f463985de209a317c95b05b60a8c04b81948c5b174c299c4070a662a920f4c40103d20ffa229c5e308a5187e338826687a317b4265866307a60f44870461d806e31ac0fe83fe8c23117418a4607854a02b2302c2bf0159173e25b833c8b970aec86c45c9913e04943c98888840f019415d82a1053e0f041878a66831b0074103818d056e0ac41de80e5027608f45f9418d840e007400b8011077a06346e4832907da379425a85c9067a37822e4c16d04320b4c1e0418d840e007400b80110b92377c0c68de3067637841da8219001e0b2401c8dbb1b4e13ac0ba85ca8b9b117416745cb88ba2cd22e4c3b32145099601c82648b8f162c2a645c1876623722dcc4070759081e12282068503079c37242078022081c0598281001d076e16d81da8b6305d43bd45af8efa0f9a032c2d300c91686040906f1fee09cc00883888b2f02045eb45958cde15f20d2c66b018e00d40c685fb05b60694151836b03d9164600485898bf213d425984af0adf100c64a858d0ace147409e45158b1a121409e437f8bc600942978aed04a2076428a856f0b260dfc09e400b8bca002c85740b5876602d20d1c3690392071c17c81a28aff0ec44f0457d864e0e9615083a50545114e5688af3083207f62c981fc861319942f68695076200bc17681130612114c007457b8da62f6413b457188be111488143a585ee0e94119429585260a543b3455f8a760ab224bc02d0f0d0a062ea828088af091422b4281846208bc0e48c1305020daa0fec02f07ae438424281fc8923125c24886448aa7154c2038b6c8aa729c47a8454982b62e440af4545804e05b43e1892b1722056a29ec40d03ee121c63c860c8a67136c5c383c48a5b14a45a3452788b60eb2292c1f3090d054e59b81530f8219e43a540c38012030a289c84504fd031606284b289fb168408740c382da030a27dd0951d91026604c8c2a89cf0a845808050850719bc88280cb0a5503d614180f486430c8438883750545133e14180f2891b198c25844838bc610d4815862500120c1c5628ad088f70da40d1418f8b1e151a021c043031d11c600d807d042904063318100851f0a3c30e8c0a88d3020416744678612149c84b406180c21492229c0590a49112e29383090dd1061630f81850dd6197c2f38696884b19a427984b286d70d0c1b5813a881f14d415643eb801206c41e282a511950efe25e8b6a8483132c12043bd802e006c6ca43af90020a121d6c4bd07c50b7613b8fdd05ba10cc1f14267805e133413343ab8a8a441406e83288753213429583250f320ac41d2c23106e2014208bc58d022d0e7e2fe81e1192a163409e439795c205d43de43838b22165c111437f890a0dee21283d686cf12bc20784b286c70e6c17f80c0862b14d416742e7880e0efa133c267095d0aae151829f217e09f61a1813a81ef07d41c34043808603da133c043091904be021812e849b010c3f841fd808607f2120c0431321032e02180ca8017010c005423b8086112a10fc04308cd03fe02180fe843b010c46f421780860932103c043055501ce0218072840b010c5da41b580862e3a0d1c043120106860218a5080a3010c028419f80860dfa0cec0430a7904f602185cc8277010c1d7411d935a12dc288411b8102001a062c0430ba2100c2c68c95095e18dc2a940918592136c44f408d8a6a0c52045c189174d0226270837a80b70f1c025cfe904fd011e29b82ac8087232402140458bea41da021c04508f6171c2dc85c100b6022428080430a9a088c0238d6b19fa05dc6b080830b39011e23d85b90b82010c2a6805b0b8e0224280804b04460c2c1d680471a1e342c68085350755011e2dc85c10086153402d85c701121404025822308f60eb40ce81a1008e) (q (ReplayFast.packedGroup 6 0x39b472f8e270da612dc2728b9d105e20b489b90130d4e0b2426741b7832a14c40ef86b90e021b4c27081b70e0600d42a281eb85920e420efc1950a62179c20381df040207ac7144201896e23120f5c6d3080e1afc27580e3036e20446ce8885006a109435341df9ce602cc71641958a62174c2e88195045a179c00e81eb000639b473f84071c5a13ac29082010aae1ed442f8443096a12bc258858b0a02170c0cc85170aee07bc0fb86b503be2f3a2bbc01d0ba606c45fa860b054a08d432b82a1052619120f5c22d032a07ac73785df1cf6101c290827886f3139c71f41eb8bbe08b40f583791c5514862e9906f0ea61bcc1f243799c4e101c13c906f0ea60f941bc82a989b614820f5c5df045a14c40e581eb0f0a1a3415441eb845a007424c85310da615dc2758407154a155c4058811096a210c442860d113e0b240f54577845a14c43c280810cf63852267c5d30a8a0a7c01a82a50a32366a212c2c90a8908b60ca85310d721aec2f48e671cbe177c73184eb0da606dc2c88d9883bf01d433d84ce836f07dc0ef41958a62174c16d895b036e0a8c35b822d084a15dc0ca44a59c56167c6c841958a62179c2e982db054617442d187370c9e065418186150276096c0d3422d894a025c11646b78a62177c317c5d30962179c2e9862e8a631adc18c85e90bce39642988e551ca617a4728801d0e3a12d438b471d880e174c25784db07ca205427382ef1c651c5e2f484291ca114c6728801d1ca6101c25b85311c451c5618b8a5302751c462738e348d6f1adc18c870d826e1d5a18cc5df0bd2398c30183188e0f094c52946b78e0e1adc16485d3053e000c2e885df0e2a1c345b881ff0e211c362ef870d0bbe0b242e9829f0ce6064415185d10aee193a38ac5df0bd2398c16485d30546000c0e784b7064e0cf473e47118d961c3673d82cd1c551c1e38385e91ca2139c385c6031c651c26216848683a33f540e8884b1fba101c45483e28e0f0b240d6c5d3053e0a940f987e50516094c82089bf03591c0e2f48d988dff225c3bc889e8def179c33d811b1c351bd61998e1a8de7136c5c383788ddf020413941eb8ba617440f781f703d600d46ce82e9895e136c17446e98fe63912316c40d0ba641bc3a981410b6e12d4723862d095e13d472246e39fba2a92366c1f3059a1ab235cc5e70bd2399235ac5e71b3d0c2615f83088d6717a4731468d80fe0c662738e3a856f0adc18c467d82d603740b3447388ba11ca264c4f5018910ee2ea85d30ba2177c39d8e488553395c33d8e18839f177c73840038006139c37b40038cfa1e540e7878b08ba1cac346801d01020a6482d80030e1a1ae42818744839f1cac0e7803d0e3a00dc359867d0f2a0204346801d0991073e2ea800308ee1c32001c68d088a10ec154867d0f2a0204395868d003a00dc01e86b30e3a000c3da81ce887710ec3c542a98d1a111421d82a90f1510ee33e879501021cac346801d08ba0b8c10a80070d6a209c38b849b08751ad604085d305c62e2410a42a98ba21a34222867d0f2a0204395801d055119f62ea867d037a1aca264c361039f1cac0f8868d003a174c49f81b1046a0a941178253053e0b2426481ce8cfb19f414546b38bce177c703467da0c24104395867b0aaa1c72273c5d30b46139a14ac2a50cfa0a522a2c5d30ba2151414f40918ba200f40cd80910189091e28d82468d530c04028469785f20bfc10c41538ba60a94493815280c7179c34b8647096a018a342c3950d091a962e982fb06020a7a061c0c308ed08fe11f829e8d1f0c7c063813a8717174416d819a85571b4c1c586a4833700f40cd85d3055631b414f434f8bfa123a0fec03d0bfa0ffc0fe8400837f116c1fc418f8cde0a8c38782a1069e0bdc09d4161837e05640b0856d031d19e633c86a68d0b0a340cb466181063a6232dc37d04f1046e08d828a8c8314dc0f1461d802a36fa307c0191c25178628c837d0f6912a682084a886db0db4066459b888621da27ec4fd022916462ea9140894f1b4c253889e8b1b0b240fd454583da0a8a0b2c40b03ea212c0b2439f8ace14741cf44bf8542068c0fd4349805a179415d85cb097e07ec1a481c882b700bc0b6854502b616d42cd8a8907f6011485442c385861d7a2b0c40705ce157e5c483e48a3307dc00a81b08a2b01fc2b040478106011a269c4d312ed0e5e03f839689b3020c2af408b8b6a022a097c371025d065616d8194891f106c30e448d81061fe2190c66f06410c2626b8308873f00f41cf423f85fe08fa233c02708cd11ee265848c88af17ac22b43bd803a0ef21bcc01d0789038615f80e0816f163405b410d8046043204dc02301350dd62f0882a86930be423d43238cd21642188c5690a290a4e2b5834884fb17dc5f14169802a1362079c017062102ce27182e880e700c4059816880df01cc03740f189de04f2039c13d0a3603cc078828d00e508fe14390dc84731aa411c86610bce1c7c3478303069608fc09d83230e1608cc1bc8050847319842f3871f0d1e1aa411c82930e1e1c2c2c783750d69091e2b4858b027908e633085e70e3e1a3c3078239076a0ecc27f851919561acc3424239848e179c38f8641091e1984347827d0dd208e437187d50ad204f213ec60f0bb2091c2f3871f0c82123c330868f0d520c0c13e85b30d9a1b3c375427d8bce) (ReplayFast.packedGroup 6 0x227c08c82c91532055c15140b180061af421d85df071619644ad8e45006a365431784b503fe05040ed880309b61b8a03ac0030baa17442e9873b1c42000c2ea85d10ba61cec02686bd087601d472680b1096a03dc6ca86e9059a13ac2848aa481630b34001804d0876174c25784db072101d62ea85d10ba61cec05885d3000601d4722843b05d21af2058c5d50ba2174c39d800300ea391435e843b0bbe12d4067804102220a7c0ff86cb09b6075c00080110242383c22e80b0824317547f040b180061af421d8aa510221e3c40784df1016210c203812302ea1d1459a81210172073416580b0822317542e885d30e76000c03a8e45096a033c35e843b080e0b240928111133a094c5298bf10d1e08ca088c5d50ba2174c39d8110824b000c2ea85d10ba61cec03a8e45096a44d4067412389ce38c2088c03308ba383a067c0030d7a10ec6ca81f5028207444014075800610ec02685e70d7a177c2e985d1099213d401b8b711b2a0ef40fa862d0f82031c26281d30dda0fd2026c0030bce17542e985d10e76392a001c0030632013403a86b90bce0e2c72c81f3003a033c08882c905b2074c0d787c1046a09cc2738cad045e38f409d825d10e904462f38601071639640f985d305460a7c1278343054a0dbc09d84870f663f543838180819f174c0634075809a0c64001838b00ea033c3f98702819f17a472880cf059204dc59b40cf8bd206b4728407580060c64026855100ea0186145904120c2018203ac01d0716174c72a8bd109920c8c27a803700762dc46cb8e11096a05042cf8809054a031c18d82a10782055471940618ba607cc3ab8ac7090d01362f38319000601840fb804d0fe6367a026c31900c207cc0fb804d000617443f98da10e06365c369801d007a066c6c882c909ca0e0444386a680c3000c3f9804d0bce018435c8e7f00ea179c72c86b9003a38b45c687c10682139c71e4075803a1bda030c04d0bd20c6400185d100c2399c3818e2509ca1614728819b0592227c4438791106a0df409284a302861c42030c04d096e17a42f383190c02000c2ea85d30ba201d46d08153081a167c72d88b3054a00f40cd84db001e0a841698401185a018428e81111156299a03ac4b70bd20c6400185d1070e3644272849f03d620bc0dc884b226e00f40cd82c9094d013603a83190006174c380879b1936325c73a801d0da61fcc6ce840d03ee0e1c29e80990c1a12ec25c82a510fe217c430829f0ee61d4c82082c91c5216fc5fa889f09d2013413a847d0dde418a04cc843202610340fb8169070d01d618c8003036e073c04c85e90ba201d40f9812309ce049c164819b019d049e26d85e7024d01c62e8803700e1048e00185e906321ae4728809111121c4401e85d5001e0044177407580060c640db81cf0132174c25884db0bce01d429f8123024e0e4435c4127803a0a2c1c882ef1c79048e00185e90ba20b240cd8123019f1c2c72840758632000c0db81cf013217a42e980cf00ea0b2414f82a502461c247284123859a10b435d4075819e000c0db84f109da04f418c81cf0132174c25884db0bd2179c09186b91c5a396400e8b8d0d9a06bc3e087b9054a08d43a9901310860864150836905260b7c24886a505f201d42df84430aed01d635c8405081a01d435a41238ba61b4c44f887f1112404c42190610c1a074c728840d090e365c152821905421d7c09f40cf800606dc27884ed0632073c04c85d30962136c2e8819b0592033c10f8123012221fc42284e70a9a0a542ac41238bce1ae47168e1b003a0ccc09183ab1c79033e2e8800303360b2401e81b709e213b409e8319039e026426d85e7169e101424a81270d72139c00e80ce824f1b4c048885d0c19048e1a88e808133174c25884f109da136c2f485d11cce0074116813d094a00f404c81ef03ee3684038c41f07fe122c03840998bd2399c00e85d103360b242e984b1045a38bc1bc81350106153422c8123054a049c0be8098894b396c0f98e5b0bd2399c216c27f0516404c8308487084b074c15282c9043108b629f8e3f04030bbc14541cf80061fcc0e740cf9c5a38f406786f4839f12d40db84db0bd2179c18c81cf03e6054c0f586b91c5a367c3048b8c83d70c642c286bb01ee36420e7c4b50bd20c640e78e6703be36820e7c1b7096a136c2f38319039e1ae46cf81df809605020e7c3190bd2000c2e881b903d6066a0dcc1b91ca106de00185e90bce0c640628b71007a00dc25a81b71cb2394472d81b98cea365a0dbc003006e17a42f38319036e054e7338e7f1b42007420681530b3d06de18c81f3000600dc01d85e7036e1ae47168d9f171a103402787b8836f0c640f985e9036e38943818e13171a005437787c0836f07cc07b8d91026e2e32001c195036e073c3cb8003037212dc2ef87191c5506e62ef86b2836f065429881b703be080438086bb09c606e416d85e91ccd06e62e98545053e00d415287030a3206e4551420183be06dc0ca85310bce101c1008e731cfe0b6c71685450e3600d44058d9f03ee013a100c1df036e065429885d3040239d416d8545053e00d41528d9d085a1462100c4070c0212dc35f85d31c5e0b6c2a2829f006a0a9425241df836e065429885d31cde39a42f385e905b639b472f8545053e12dc01a82a50b3e366a0dbc1950a6206dc73485e70bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f541da867101be177403a8b3d07b1114603480db81b62dc221bcf2b080e038c77843f58516418416483f51e563f4c12983d904a238c210cc43704323cb4191cf5903e609d61459061171a3be210cc27504320a2c82082771faa0ed433885dd01be06541ec825306463f4a1c8c7571ba508661da82190ce20a942ee828b01be410403a8525024a16946e9427584ea3cba154c07d0b0d09d61da82190ce20a942ee85e71e6209d41c882a90a2510de21b843b03b211367a782771fba06fc77c41d98516418477c82cd15c20eac1298dd107b2076422a84831c71112e7418e1f14be36e221dc5df107510de79683f51e5610ce13b8fdd037e3bc21fac27507ea0f8474b43f5876a00ec007847707e910c63868f5886470b341918efa882f3c045968f6481bf11143578b9901bd105674e8dcf14be38da1fdc4b706a90fd600886211c610fbe25a852900d1087e01d821f08010fa611c8f6687a33cec1e4c4e106b10efe7508e3b14be374a191c32304310eae0f888188627102c18943a588160efa1cfc2c716b6135c260419989c200bc0cc438d89c206621c5c83d10210e1e145827f159e410442184b50d42121a1bcc3b312a101ae1d9806a86eb19ac31f85ca86df0ec42fc85c48683206414582c9208219fc05640ff81fe0c7c38a433389ca0b345c686ad0f821efc41a88850cf22e72089c02f01c20afc26b811286470a94292431989b614ba174c4b5057e0dd2147c1f104ee09fc7ea901303a60a3c09241a38bca05ae01681a2812f088c0b580970d150b9e2b6854c839b17c430f41c5876a19c40e241af89ea13c427685ed099607340d7813c83470aec0d1421f843e0ffa0d1c2190346059a165cab90896189a15ec5e71e620af47968139066d0af62dc82790ea609dc7ee85d30ac210cc13c875304ee3f742ea85d30b721584172845d088a005c74b8e3114be372214ac2790ea60a1481984b709420b9c21885b8852713245e8803b1d2e14a40f14275859a3bc2131c443080a10da12ec9370901027622f809c84b714d4357425188b6120a10fc4ed043d093e22e8ea4845b0b6c335857883db0b6c33582a305b617ec0f681fa84531b143a786ce83ff37ac70081f31bc1029e01580a6824f00bc266822907aa106c01781ff099a13c41ea83db082a0fa41f785d30c96049c09e4229805e13341ed85d3095d02c633880b0828716d40a14207882e094401b8c7f0ba214720ffc4c3082e0f4c1ea80090c6d07ae2f4861e83b700ec1fe41d78ce20e920e8c66b1099073e2f1861e824f15b409341cd8bda198c3d4856b08f506e6012841b10cd06de263844c835f105487083d30012121457b41ad807a0292078c4f701e1066e2b28114830310641e8417d804e24aa023c40502f1000e13f884304f641ec13c883505164104001853500ce17b42708e5315f6365c28c81f7054a1834368869d0d261c4c37c4003800600c601884568007060472e800302fa395413c8835050638cc29b80470942110c40b4199857a2ad41df419190fa2e720c0c0031cb209fc4218279106a0a2c8208e4102fa395429a84a1005e0ec425a90e107b610142218169081e365c0408fe11c2105f6001861e82af19a413340b18bfa12bc05884b2826f1b74364813703ee3e6a093c115024e043a0aac2a306860a7a0a9c01d08a1050e2d9858b085e0fea0a0c1410032004c6ee41419c8600546cc413f803a005c6f0413783e21b22093c301079104960f8848682470c0c341866b0dcd04861c68ab51871046633883b303361772088c4e110d103ce7d085351f31014612e826300a20dac11840eb8106020470640cf8276081401980eb032d031612d8317027501c62e985d117aa0aec52c82290541013601682068007000c2ea85d30ba21cec03a8e47019e013472284e31c41013600185d50ba2174c39d843b0d7a01c40268405081a100401b8d94809b03cc06280030d7a01342ea85d10ba61cec03a8e47096e139c71885390b2a393a079c003087617542e885d30e7601d472386bd009a12dc29484a1105a3fa40a085b71b2a004436a40cf80e2000c35e804d0baa17442e9873b00ea391c25b843b019e391407988970a5220b47f481411b2a00dc200840510e21eea067c0030d7a01342ea85d10ba61cec03a8e47096e22ec21d407180061af402685d50ba2174c39d80751c8e12dc21d84db00e222ec722407189b6000c35e804d0baa17442e9873b00ea391c25b843b01e6225c417882d1faa3fa442281410222365472680cf00060e2c72084ef0b16179c2ef85d302320b2436081d303de01c409e856b204104662e985d105460a7c38281910d8d0446001843b009a1af42ea85d10ba61cec03a8e4717720a9414f82c90dfd03ce00186bd009a17542e885d30e7601d47238897018b20b442280030d7a01342ea85d10ba61cec03a8e47096e0314067c33d1c9d03162e9832705421c3c15287130d0101d600185d50ba2174c39d807501223902058c03d073d024604884b5000602c47268e21009a1af421d867b09ce383c718807f02ea03cc6ca80350a8a0b242e484db09d603147224091800602c47268e21009a1af42f3843b0bbe174c2e884af0962136c61d80cf1c8a066c04882c9110e1e4433d84e71c1e1b6471840cf8b16136c36985d307ba101c55285011022066428b888513b2) (ReplayFast.packedGroup 6 0xb7429a832d066e0a02196c3371ea50b7600e83fb1ed1018e2ef866b016a007436f832d00c609fc1a08fe903de189c20282dd0b7d018e00e827f04f60b947f4907b00fa018a196cf57065e3c0218cc3f31831065624c813903290af60408610832b06547958f350e923bc20cac8f30cbe0862030c061000616547948195057a3d147a481f31e8e06de33483b509720a2c13c88191b9a410483782c9012e07ec26d82a510d206da15ec1431e8d06561918f4680eb38f452f886e80c3000c03a81951e5a3d64030832d1e9d01867ac83b300c241ca0cac59500060ed433485dd02860af400e8669076a12e4216827901be07cc0ca8dd303cf297c0f342bd9e560af47974075863201d4191c3b513110c662ef83b320e5050e27a866917a20d9c257856f178600dc0a142c3850a09fc8199013058607cc2928819054a1632161cf611ea21bc477d40ab810201f405580ea851f199c2be4281865e3bf210fc4b5096e08e479841b783623a6c0088fe081ab116c06a41af9e560596203852680eb3d3c2ef845b04ee120c03a80e18a0638e203ac8630ca5000e03a80e11e8205940d78f3b06b63d0c073809505160a148209033000600bc10f8323036d087e79e8f411e7e1b4c7938dcb044207dc28c8aff054a0a020dbc3191e71000e7938f411e7a17b416884b5005e0bb41ed84050886113c3578002835f01d40d780da82cb03847a0807502ca372c1bf8aed1e7212d421d835d1e7505960708f4100ea059479d8ad51e8606dc4528f38836f1064142833d206612d42008009086905960708f2700ea3d040b28f39030309e483781bf1de505962f18015083209e417286ef00fa198471981b7043d048e25a82d081c30d6c0918f6b1e6601d40708f6702ca3d8c142903301b63d7429a81811bae0c8c7aa8eff0483138c03341818516410407c907b0a320eac15282c9030105960e78f5d02ca14d40f8801505160a141d5904107ee0b240d882a503030a6c185826d0df9038612080e082cb375c57684b50825048e1ad8165024601d40c080e1051e0b0c199828b20c22e344528ef686670a1481981f306323d42161cf691eae3d9427085851e010a3e091818100ea0d6c0b282c308fa0a2c142906120660a3c191c41b006e1002161c123030201d41ad816501c20104110801503e212640738323051614d41d590410592122c0d840e18cca17b401784d70226038415f84d305861baa0c0c16502460d6c03a8181066610841c68535050a40cc2268dcf005e109a226c4a515d9109e27086d715b212721c6cdd91eae00942f1838c884307c400a832305160eac82081b1054a0b2414290330a6a0a6c18583af0d46019a199c37f0a1a0a14819802f086a36e425a8b9c864700540f88f6906663c02120c2ed084e044a0b2c12300ea0d6c0b2832301b7071406d41e78dde3a8206dc671099a036c84041c58ce2049c266908115262dc4278854c830301d42f683b10e8d05960b281cf089905961bf81cf1ba207c413a40b78832178c12084cb03022bcc05b83d282470d6c03a8f35038a126407384211e5e0ec413b802f02463cac23981651d2e3f846e441239e5e116479885350da600bc79783b10bd217742478dc9044207d457f86e50246079a22cc4590bda123c08944219e6a14d44528f2b06fe10646e481791c6201f4009859d1de1041e3128107084215020e2c075038a3cb225dc02507621b5225cc28b208207c400a83ab094f2b1c0d8435b80ea19bc04341af8cda021a092c1af06b501d62ca80751e963ca479b84a7024a3d3429a8f4b04fe0a1480990330972373424383191e8912e60f88015075606c416482a5053612c618581d4894f01d47a58f371e52129c092c1251e91129e21d8f46824b07cc145906101ef2e3477a40758b2a01d407b8f33024a3d54218c01d065e3bfa092c01d1ed614d413c8ff712e238fc01386ef12563a9207bc59500ea1264218801d01ee3d0c04a88a51e7209e47fb89711c66009c4958e990102167477940f78b2a01d407b8124894b12d419e4125824a0a1481988a500ce139477b44918a6a0a1445282791fee25c41fb827f1fd2018e71b8535003a177c031824b147e3d4c0b78317116e1c8c451431989c2019a031c6651c6e20c415f824b0616211c031412587923d5a07bc4310b2a01d424c80e7063203dc29a82791fee25c414290330516418413f8fe920260ecc00e8125051e00dc20084050b6e03f423b8e3c88031214200428f9ba607cc5c68db8824b01040f883ab051e049411082c909170a9414d830b075e1a7c3518aff18762bd207bc0f71ed20ecc07e40f79eca12dc07b847c88f7111403e878886330c6423d44878a5e121626d806686330a14819828b20c20ecc856866504fe404c29a8555066e019c18c8dd488fb1fcc6ec447b876642b43328f69096e0ce478044318b2a01d424c8f35027210c422cc8a51e5510c61d983371e6203f633280fc84330cdc798407580ea3ccc10c8f5c865b101c00e82dd06590fd61da80df14be38fa10ccf4108763d8c0f9842c80eb01d479d82191e7a09dc7ee83f51e72101c0718ef287eb3c9c338827f076a177406f85e71c663cfc2d280991b95086603a843b1e7507661da8a5f01be38ca03ac219059201d47968431051641840ec8f4f1fa6094c1ec82511c7101d61fa82c904ee)) (q (ReplayFast.packedGroup 6 0x44c0c880810bd2049410f8277007a0ec40fe8477080a0b742bd883903ee13946dc41258bd204947ad42119ed608447ae41919d4e3a0c0c88e9e81c7165401a83b11e66372474b8ef11e5a04e4040859d0026038a107c0350b2a036a0e7c03d05ea19ec130848f04f902de00180350b2a02dc1078035000615fc2ca81cf05960d6c1a08ea51dfe02d47ae434184ee3f7422d834115bd0d6e7aa81771b9e3d3c74e80150102167477b434187f2138477c42cb9e6a3ccc7958e9708e63cb20e7c1cf0069083e00182f5079a083c13082d7036902de01e8af3161e164c3e982cb08de02dc58c431989c20b8a0d0ceff1eba06847aa4111897a0442173d06f1fee0e2216ec46d1c790b2e01e8107161e2bcc244859308dd0a5626684af21020a4e26d852907bd099601c8864849f05c419a422589d60f9a10fcf651ba63bec29a80150b3906be2728066824b00f430f845303fa37447ac840503ee15ea05bc0b702490686127818a816b11740c54035806a000c055c66b05b60a8c0aa88ab0d1d024629a83a6806b00d404880ab016a0f247a540b5803a000c05a83c91ed614d40ae8ea5049e02041d3415d807209841e68bf1183a068205ac003016a00740ae8f6305ca020445a8ea482bb10a414a84b507d102d600e84e106ba0d5c19784b504723bf2055c091006a000c7948f330156229479a40ab843e13840ae849f1e5e20bc45a8fdd02223a5a048c035015602447aa8f45035e3d5c0b880b483df111435740b584f207547fb830b12e202d20d7cf551dee139419c8357096a08e47a94091806a126400180911e9608940028f4d03c200040408e9b04c20bd40f781ae83c30c5413c8455106a12140f04091806a165400187d301223dac108cea5025b14d40f1409184221f4c01e83b3012204b2108c7d302d23a9a0d7c1d504fe0c2c8098840832314d419a412d8a6a075420783150616111422f8a3f1c19038629a82e08123020403e8090815700d47948f2b01563cbc001803d07661264070813904f23fdc4b880e388ee38c2070cf33043e04b479883271de22cc415281908157000c79987d31d2e02ac1478f348157177c01e83b3162a02ac0c6821108460b2a055c21f007a0b7201ac003006a02ac7a38f2d08d605a474f40ab806a000c1da80ab1e52038413c80e304e61bbc03e8e9b1c6a00e4132826105ea147c13e40ab800600d407081af0cd20ed464885dd08d602aa0d7cf2f035e19a41da82930bb9082e10581a6851b11741f382cf09b614a431140e38032005471a86191b9903861918034815702ac3c240358006038401a8f5d1e5a3d6413c906f1e8e0a347a7840701c63be2146cf47003a1f4c08d8e9e806b038406580351e663d2c7b1828d1eaa10a425a8450851b3d2c0018f33003a1f4c08d8ea480c3230c13082f5051a22bc00740358196000c01a8f4d04f241bc03080b19e8a06fc77a4061807a02c40308676812311dc70640358006038406582e7076a19c418c8451096a03f42ee80df159e00d404880c90aa50c6600180e101960ed401e80b10cee136c16480fd06a20c647b286d31ed10b9e7948f2f1e6a09e483782e7086d05a60408784806b00d42a98277051609e42908acf109641047a88f5302d2373a13ec685044d0386001859501c210ec7ae8f471ebe09f47a743338dde3a9213ec27920de116c15784830c66094c13e83d91b2503862ca800306663d1c7af8f5d0fa63a7c22f82af09060382199c3b309f10c6644d827685cf1f4c74b828f84f2117c7fb82af0ae2094c1ec8e3080c3136c03041d9897a06fa030c2c906a1000e030828f03b2000c1738001010201f474c8e3306323ce41978ef2863300ac49542e79e86048e29a840f088600bc091850e8007076403080031e76055e2f4815683b301841478f431e4e000c79b82e703b214d41998f3706f23ce40598ef283b3180479b8f3b0cd20c6479f83411e72101c13b8fdd06ca07621a0c1431e750c661da8c9085cf0184147800306320b9a199c3371e7d0c667938f3706323ce47a187491de50cb622d831486333d0c29a8f3d003a0ecc1998f3f116e0c64222808106590cce1d9865f21590cb674c88e31c650c6625b831885cf018479e800306463cea147c28f00050b763ba827883b33a64203827704fe10a40ec884b202605a46e541f989323cac79a813908b60cf40fc8527096a110c59142d59eae01d478042c3889e44ea140c669005e133484084af09fa13cc1734195824a13d43348bd1095e130c0ca8bc28483095c3f24219859220620cac58f0451033e58f8441096a207c344886680eb116c0c5406180060184335808680c719ac32782a280c3018c2ca80610932000c03a8f29000a3d347a48285206609dc7ea866b0eae019c16484db0d9e1c941d7830b054501d6001806300c21654067819505ba0b0c29a866b0766007425c82791fee25c419b8dd500ea0b920cac49902720862067c06300c2000c3358595032a007425c827704f23f5415f81fb21b20b2416a82d906821bbc1c881f31d420c5c06741958cd6126479a81390bce09ec83d82bf10620c2c37e8713115a0b42031c59500c2000c0318f4d1e5206547a28279106a09020cac66b04f212e441a81948483090477a4195890e3732031c59500c2018c00140b5947e38da031c1950cd600742ef80b500c6) (ReplayFast.packedGroup 6 0xc944268c1d01dd0eae222827f1fd20a9c1f883c2874311dc705439784d209e21c8c5f9076630821c7c0810cc10e36222848c864300b422b41a78352069a03bc5e700ed063e190818e86c719ac25f4305860a0d8a02ac01f00a9041e2fa8106818b097c06241198bfa046208bc58b022d0e263348588864717cc19140eb80fa03aa0a0c3bd02810c1e00b8c0e818f19ac0634185860e06121c3c44508e1085e00b821686cb020c1a0435b8a76020c35843418a760e9a071cf1b01c63c72199c671076a0c942958987001d079e0f3847e8213150c192852b109a04244c98158827b04f429f84ad0ae61522178c53b059d0b9e0418537074d0b762f482aa85a337840098e4682a70ecc0a98655027d0b2e29b82ad85a22b2415642ab85e62b24178421580fa001c413844512e22e6410a42938a6e000410c428f8762254a13ec4e109c63c6a0cdcaed033616b213ac4e310d1093e2d087c0843f020c10cc45b059d084622d8894833f1934763419d899a067c224819c841f41bc551420788be1e720ffc45f072d07e62d0827880ab092c227817900aa028a0f8c4431625079e7fb8278839f0b9c13c40f581ea028a0dbc23d027506d61d98654834f072c0f881fe833712d42cd4181939a1d120b2c643080a2dca049c09305210516755801b1c1d04ce01b8f06824b110c1c74113896a126c0cd40f7896a0fcc25040d5897236b205bc3a104fd02c605880b70006174406a811308b604940998535114a069c13c906f1fee20d41f18439183216e42028443096a0f4c07b41339e8617ec1e48f6a824b044c06a80b1013202dc00185d902660514092832d036a0a2a092c3dd024905167b2827704fe0cb47ea9013010201f42aa83be826702dc001811307ba116c06a80b10ba23cbc2dc81f91e51033e00880ce822702c404c80b7000604cc0c0869b028a3d5c0bb85ff03aa078c18583b90225051606a80030266060405880990bfa025419a8ef28267035404c80b1016e000c09981450bf205dc13f901304ee3f5413c8ff703c63a742ec85551b9e10547f0802512e23d120a2c1cb0bfe05147b5853503c63a9401d827f202609dc7ea82791fee17642aa800f1bae007c0128e3f12e23d2a0a2c14504ee3f540b2830b082e14d40ea416583e6175c10c82a2828b3d944418efa8267026405880b70006175c09c81651e6a3cbc39384b1054620c416482ab1e6103560588099016e000c2e88f2d1eb23d7c09983dd08b6035479d85fb1eba09e439383ad055e09ec8378ff71ba2094c560907b0ca2195c1ec8e3900fa120c1538f47088600940a283890e26044c45f86fa81ab3d642e880d51e8e09e414582d50a4e3fdc6e88405004a0f5c2218ba5036b00042544133816e02647ac8f2d00063d3c09985f903e609d47ae41a79e7a17ec7b1418184223d542fe8f4082cb3cac2fc8f3282673cec2fe8f4e81ef3cdc2fd8f4a8163060400140998132000c2fc85fb034e175c2e880b101ee3ce409981b481ef17e42eb85d103e610b413381b71e8902c604c80030bf2069c2ec85d11e560594794827905aa16846e489531d2d026600181a7039e175c2e881e701323d54099827c8133079c07b81a7039e000c2eb85d104ee3f7404c82670161026613f85d70ba204cc79c8207081a07dc04c820e840f175c06f8e370bb20b2a0f3c0f7039e069c00185d70ba217f47a081b504fe17f42eb85d103ce372c20681f70132081a0f3c5fd006e0a4a07bc0030bae174413381a7039e07cc13b8fd5085a03dc7a541cf834e000c2eb85d103ce3cac0b281ce83cf000c2eb85d1039e000c2fe8f2701963cd479981a70bb2175c145827f04f641847f48821051e3a5c10f8dc903ea2e3477841a7816e000c2eb85d1034e02dc79780030bb2093c2fc8f5108b6007413b84831fba38ec1f1855303ce09e2127c5d905ba3cf42fe824f1ea10b762ec85d7039617fc25c80df1ba6195471d42d58816149a165c6191b9d0a4e2ec85d701be0324719427d84ce3d2a127c45b04f2120c8378e3b0c6618646e9421f9fc2181c0088e31088a14b44b842118bf617e479c420f870e3d4a103c3871e7d069e1338f488267101c2eb8279085241bc2af40b7800617dc2f985f5026602dc7a083d11e7102de00185f30266175c2fa80b70302069c1038f6b1eba10c47a5844d0972375a103c5d70be617d405b8341034f17d42f985d71eaa3d5c7a78491034e3d120c0c5d70af902de2be80b68267000c2fa85f30bee04cc0c041b584ce3cda099c1330006032c2eb85d104ce17cc2eb81b51e9612e46eb801d0bae09e41fa8332836b06d42ec85d708b609e425c906f1fee06fc56f84db096614a4220859700fa112a0dac5f50be617642eb8f551eae3d1406f827b09721054560845f04ae276a099c1b5000501de03b813302021c842e341819e7206047a041fd80fa38d20dac5f30bea06d479541cf84ce3ca20dac4331e65069e22684b91b9d02de79a80b71e65068625e8632806b2dc414980688007000c01a859503230b6c33581fb0546018c181831f018a06d40d3412585aa3d7a089ce9d1d4e229474f40e388be0aba01ac0350b2a000c107815d03420d0477b824f1e9d02de79588a51e5900d605b8003006a073c01e820f01c6106c6358b4f03d2164c5fd820681c7000c01a8595041e073c01e80e30422))) (q (q (ReplayFast.packedGroup 6 0x3b72166c0751b49051e22e808107ce051c16742c386b2051c10c40918102117404842b9899a0b0a15bc45d15f10a561978e9081b30f747928dc50dc20d7a03cc07901b21572146c01d0032397a144c01d002a37c2138cead1bbe09c400980f51c8909c636180b103ba0cac12980810522137c170845f0a520a52130c45f1da5091e00e82de8097012c183423f86c225320ddc01d0375080e041848083cb006400a8d9c837700546f9419781060b2a0c4c083055905764528f1a808f011c7c240dd8312151a01cc261007203740ae85d70bee0ee41178bf1063e065c144813b05a62f2c11f81e481af035c2ae406d81d2007c036419185920f820b3c07d023104262eb83a882070d5c7c340dd84c21e6205fc671064a213429580dd186e150c4c940978502036a01ac595048e116c05f81910002011c0848035013206ec095889d103e136c7ee8fd507c6059c04b82c9040640940818eaa84070a347544167808e064405f8247021200d404c81bb113a080c0b380c30571059e0b38e8484073c0c2758f768377116c0008eb71ef23e0c1018f0c806b000401a8671109a09c42954109800200d41da81bb0212093c04c410980220ed4192913f028204243e141bb824e186414340bf832200440008047076a16547f0845b017e02640dd82f1050f23b47c140bf80222e141da86991fc219c4192884d160206ec0a082b7017e0eb411e82d9027509c608480dc8323011c1d78099010619c40c84247808e091c04180b109ce187a123c247008d080e12b8203050e1d12132c20101610976041824f8a76086210fc66905ad06ee0008246832b11241bd419188b60972067c0810329011e0238f09019e3e342ca85af016204e410f40cf88b613ac2ca8f8f113a0ad44b780b0808f165402380cf0b5e058619d80b0819f0bd41a888a5019d040e1dd82a6819f0f247ca4047808e3df42ca83831f05011e2ca80cf1f1e3c240238eaf02c23dc408180c31f1a02c433584e7109a0b24127902482c30f7402381bb03223c2422d8f8f07ba3e3427f84eb0e4e22745ff80b1064a0582023cf0908b63e3c1478de104ca02c41a9812b1c8e207c7ee804707c509967c7845b04ca3dc413885af1f1909c627582cd07160fe2132c3b108d600e41328f8d001e391c275801104e10d4e09c8352840f13ac103438982e60f2a067c07505ea19ac786845b0a6a0ea405882e70106033a1c3c66507510e0e3a48f0483f317a40fc40f58056113c0bc824b01ea0f621b3c08306590d4e03e8013074d02ee03c80ba86a31d247ca433388b60b9a17ac2f51e1109c603e827085eb3c2c4528f0c8453101c11442d7802e1024114c2771fba0f945c48228850f416c1dd82868573076475a42b589d60faa14ac93301790a1e40f8ba4815b0ae405641a188b60682134c5df20e5098e041824684bb0e9c0a38270817f119c05f8c3684ab020c04c4247852a00bc26685d307b6098c87040bb8026036405d82988333178c0cc41918bf60642113c325147d088e164854e80ef137403b420388c222c2050c0d7014107f604181e98a6e0cfc2e882ac834712dc1c3416b835e3a1a08cc25d074d045e29b833481df01f43c2406f804a106c01b804d18d60ffc2c981e90b8601ba046c07d0a6a11140b58b5f011901c603e83aa80df146c2dd806e80d7020403e8e1680cb09e400d84450f4d015e00e801b1c810136035803b071201ac01d80a5009a015a030c08303f9017e032807080af19c41d9805f0346015a02fc06b00762e142ca867104462dc42b383a906ce15341fe838300be045a02bc06b00762e14008824700c2015c100809880af0c94077805706650186035803b076617f4130811905ea01841138203050e2662123c10b00d5081e166835080b7111400d805b07de1aba0b5c01b02d507fe00c862083eb07d43f241c5810609a20cec353104d05ae2228b0512e101c616b8070824f3e0c00d8e4e809f07dc206804e820305d4137406b83d601ac0938101009b19c40b5804d04a9049e03582bb0ab101ae103806b0fe60502071c0151ef101ae103801100d619c40ce84cd024e42040e28b710b56112412340c382ea14ec3bd406b80d6030c15a8254818701ac0da8207078a0c3c0718bd1018614a404c81ff003a16c40b641ff8b622632071c207036a01ac1e280e3075a0262071c30f0722007400a859501c607fc6fb4391931a07fc1c841678786038c00e81671e1508ee7b680191ca105b630e898c827b3e0c00a8df8818719a427a84af098a2f441038011076605b42a1813d0476030c05084950db508ee33484f5095e131411d43bd877a379c0098e50861f2adc1874145828a007430743c5878a369c00e8daa878b005400b8eaa8787141c78743bf9bde004c72e43bd802e006c0c68d968723223c7c0430f96b23db216fc0191ccd0ad61c88100855f008c22b41a38bea42b2080c1a302010956338816b05760954016829f06d20b7c1cd86970d4a070401682bb0752090c060422980960f12103c3210451050e0408206820313d45e885f90286150c08041098ce20422114c28b05de0ebc04c416782ce3c32071c25701c5065603e8e0e82cf117c12b82ae80e30c3c09d82b5062e059a026c071009904065b88671018e040426286ed0b3208a20a1c19502850ebe33883a8842b19c410a43ad8ce2) (ReplayFast.packedGroup 6 0x20847ee87f301b203740df812b0162139c08481cf20e63b8206ec2611da6048488181f3088616b47e140d99e3e3a340e782b709ce3be203ccee30102117c12082a703e6110c2d68fca80d7017403380d9005e0ec4035892b01f209dc28688211fba370c6fd812b037e374470184e7021241ca035c1cb01ba00fc432807900d60b9206ec02f0222069c1208daf01ba3b72088c0f910422ccc221850d08fe36ba06cc50d1c09019e1d8802f01b23f8402e81110a6a03e43f9844d050a09dc3d0882120663f542cb81230e92220c0338ed91daa19ac38682c9023e213415180b10616020c0a741238a6a165c7458e8f033204ac3ab8e9301620b240e84111876200bc06c8fe101f2137c41087f302223b6c2cb81430a520e240bb411181f22084088821109ce02c206cc123005e24ac02e81270a1a17a429a802f12560624058832501b204cc3a482ad00fa366a099cdc11b2201f419641278a1a371c03a8dfe8247017409181270a1a36943a488831b5a0dbc6da412780ba04b4091c1230a1a36da091c08104ae03e422f84df1042225416780bd016214a41c440dd8516410413b884b03e607d425c893f04a6175c11a87990006136422180dc824309047694111839e031474a410380fa0df206ec5e902ca169a06cc02f0f8630dc40980dc80df135c5ad82ed092e246c163839f0c7a01ba02ec0d9008e00bc08180d9061217a402e853502421d240888e4482433884088c07d0559040e06c80e5806a3e2a06cc05300760292067c07d0821031613b828520663f7409040bb802a08fa055c04d02a501e60f282d080db004c03c405780ae08ea019c03300d9029e0268b52813b3dc401cc039007901de635815a80df148c0c2405b809a067a029c05b00de165402d8eb700ee016c029407780b63ab403b805b1d6e016c13c88351d0a06bc1bc8eb480ef016c75b853500ee027402e80ce813b016c0918eb680ef016c75583371d65016e2ca807700b600d4040809d1efa3e140a982e4813b0c2402d8077006a3e1404e84bb1bc1027602d80770236010402e82d080ef165401e8077025a3de2046c05d1c8101de03b81910c09021e29a8007023220dc413800903e210fa03bc595006a01dc0968f8b1f263e0c25b8087024e0d52043cf83036a0a1c1aa407780ee021c12b845f0976379405d805d1c9d021e040812280ef00d404081231f15018e193883080bb17a4015844f147e092c1ed80a70c8e15cc1a3872280b707ac0658671009a00d47c58f7b076a0ea4795853b050a016c26c87a31c8a110c51f824b08ee0c2c18b816f00ee009c02e87230266118a01ec063015600f2038c27909d6083a037ceaf009a00d475640538e923a1201ec053006a01bc75683b3007a021c75584771c1e0514038408780a601bc01a81ad1d5901be029803500de021c7c28f891ef6190404640878fe601bc0298035010e3e147c48f7b031a1b0c046cf2b064a255c4188102810f08c403780530162021c7be818d08be01fc1a085951f1d021e058803d076601bc23b81410d8501be0378053006a06b422f80811f123e144ab88db05063e2a037c053006a021c0378f850c823caa043c053006a021c7c28f2b00fe09c40b886b0810f021c33780530272078a029c05300c7075c07283171156054409d405380c60444746811100c6014c2ca8ee3011a076477082db0cd6007422d8365109a3a7a046c11100c63b4c01e85fd0766014c13c847b08ee385a031c0530222018c046859503323a4c0d281a11b49023603a8063822202340318e8a811b0444031808d00fa00f41d983a0811b04442ca806303c23a52031c11100a6007404685fb0cd60b6c0d281ed03f60a8c0aa803d054a36b42c0884d063e018c058830301060b9c062813b0bc2082c04e408d8b2a044402980d91db23bbc1d985fd007a023423b8e1c81b31654272811100a60cd41ab85370a6a0364776411182d2014a06cc3870161014e1a780d902223b2409e866b05b605744268f4705c21604029415d834a06ea09ecfbd044a3c62088c0d9069e044422d818b1d11044608880d9069e0574116813d034a05b209ec45d0002138c46d81a50279057616d866b109a0ccc058411181b20924088834f02ba0004271845d11b60b7a124c34f01b20a0c058827d0e6904461a780d9022105760ae8f1c822309f417140d9869e03642bf80150022044416c8dae8223005416680ab0b2a00540008111065a382206cc0d9069e02ac1248ee108b60b54771825f0f323a3412982b484bf3b8c77080b1113a13ac74642498bd2099408482490f3222ac12f813b05a6153c6368009039d0b5622d8283016202ac74680830ac63b820ccc8a51d2903662bf80ab069e165406c811b1dde1d2474940d9869e06641a7835105ae03646da82d51dcd036617184e30102036216bc34f06320b5c1d288a51b6d0d461418264869f0d3c1a883531f723b1c2ca812d1f750d4e1d8801500320d4c6fd86191cd10d4e1d88011227e00546d6812d0b2a37fa1a8c34f007a0044255434f82360d4405585951db63b647698535066a3a2a037c5fd00de16941a7435185ca08c404180b0810f17f4043424d84a608d44cc4231807a17f419282490f3208c4455825f049a04ec169854e85eb202440a853285e314ec3eb42df803a01d478e42d98bd2073a16bcee9114a)) (q (ReplayFast.packedGroup 6 0x1040be8fa48083001c79f82831f6a01047d588a50b5e3eca020c007075e3cfa003c0491eea01047ce8f13000e3e9400e82eb1f56085472c85951f6a14ec0418331007a00fc10b8dec800f3c4c0268fab0a6e01047ce800703de3962003c04d1f5614dc0208f9d076601247ba801d010606d46f6859d000e0a5c7d985f90cd642b4449804f1f5d01060248f7500c639640208fab00d637b400a80771f4a16540be812280ef01247ba806b1bda005402083331f5501ae0208fab00c639641d88f1308ee06f401b803d0c563e92020c0631cb2020c02680cb1f4a3ed40208ded007e00f4789845d056e0d0440f82f120b60602020c0cb026a010404b406383d63eac0248f75003200bc16e4049806200b40318e59010a3ed410e8f3f1f3a0e34222881d1fd201246f680f9060e17947d74049810a0122034c535163a034a031c2bb0221017e31a8ad280bb01ec172405b807a00fe0068a5e803f007c007800d8baa00a40064033806a3dba006c03f00660034164805b04a62b9a02dc23317e208bc1b481b6801b00cc2ed82a302aa0a7c006801f063e04ec076823d013e08bc07d814880670ac41d185d9008a000c1da85db053e0a8417c803300a61654073824b00b614dc48988fd0356241202dc0830b2a0ed41d883b305ca00740028ec90b9a3ee201fc5d9008a000c02d805d00a600fc00f803d00fe0c2c1da83b107660fb40ba805f1f323e8c00e845d05de09bc14c882702c6416c88180b90886028202fc3b307620c2c1f685370c56096400e8f9680bb016c022805d072a0e741d182050a3d01762ed805d053e00ce02f82fb05f200ca02fc369003e299c09d83450d0d0176074800d068601741b5836d0275017618082ff0065016e2ec804500060ed401f85db003e0a8c15082f700b6027402f803d01d20174094813b06960d34343405f876a00fc1d88f99003a0ecc7d1845d0106176c15082a5076a00fc00f831b06620c744138529012a08d4881818f088603b4051405b8bb60a8415282a30bb20114001803f07620ecc00f80830a6e0fb402f80631f2e007402d803d0a2a0bcc092831c80b70bdc074805b00bb003402e4063807e0fb42ec80450e7a000a02fc03f0bb2011400183b106763db202ec37106e6033202dc0510a3d01162ed83a8807f17542ec809b007100f60228eb9007e3af401e810d0b2a173c762403d808a3ae40318831061600f4762404580d23a1c02d8ebf00be011402e8ec280b7016c761837500a619ac13c828b097641046d4851906fa0a94295838e80b700bc01f8ebd04f601a402d828505161e846d49033208201dc0298519054a0324762832916623a641c7830b00d5032601f816b1d7901de2f880f880d300fc75e8ebb00ea3a1a02dc03f1d7a06e425a805a80bb00fc19c8ebc808b0dfc6d4805f0832178c2fa803f1d7a01a456980530886005443b8e99008a20cc04385951d89011620c802f0fee13542f18ad300ba17d40ca80f1008a0c4403b405f896a00bc21a405b86723a1a01ec03f1d7a14d401e81d51d8500f601f8ebd007a3afc74380b306f23aea01ec2e906f23aec01f8ebd0e323a1a005c05f0646002c02682771fba0ed406a803d019201540ad8ec6807b035402f800b007a19c406e805b0ce20b0a06ec3ad01d5035602f832100a60a2c33883b5003a42b408482ef013100f60c9803c817f04ec34880ac8017002c05f803e8017017c338800b007902fe338804d017e0c8406a8052817f0c840298671097209ec41085951b6e19c409582c3013201f405f8d8e80bf017c06e8059007d037601e81cd00bf037401f803d0386037401f805f0079037606f82c9028a03740ae4145828a0b9206ec0bf01b905161908053003a1c3476540df82ca0374190805304ee3f5423c832100a61e1476540dd8642014c13f90130ce2051406e8ecb01be38620b2c671109a0576190825482af0c84029410d864200f4760805902ae3b041908053021a3b5c145904120c21fcc2aa8db282af043476b85c1007904360868edf1d9a0c84029801d0529043676685951dda3a44190803d1d8204341038eea821b014c01e8ec10cd204341918ee4807f00fc0268ebb1d8609e483781bf1d0d00fe0ab804d007e05740528eb882bb013475d8157043e36a20abc157055e014a0abc1571d720c8c75f804d1d760074334822882b73b3c0df8e8882a700c47bc4151854a088a0a7ce5d00363e82098c0591be103060de80210bb603fc1cd83a90562030207fc0ff0466014415040c1826203020a1c321006904f62ca801d002a04ce02c8df8824f16547dd41239d8203847da41219f4a08e47d3410d803a07cc17a904120c210940d840dd83e6129c38640498bd60914011810d009203740e4411f8c721232089c45d08d1036601682bb0222087407c85d305420a7c18b80c105f6036207cc02d0576044410e82c501f20362088cc69048605fc2e985e503822a54117829f05f2084c63040d981b2030207cc02d05820c140e340dd8aea197459f85bd030e306a06dc44504b5019603e806481b308241e0407981060e5a035c63b022621aa034c02d05760d8a02ec02f09a229ba02cc59500ba13340348b710b16187c273802f01b61534140856d0ad2043c1ea805901490176018805c80cf01f4734405d80ba019c03583b1005e3f8403c80f904ee) (q (ReplayFast.packedGroup 6 0x1a5425a8a38805b004c052802c804f002429a8283002d009600983b300560a0c1928109002e02940648025088a089c07e804f000d00960048535023a20c40034009804e02940128443004e006c009802b013a002401b80a70b2a2ccc7888deb0102005c7d480150c3600cc79d85a910a202ea019c02b09ce0f5c202802312ce22841358084804b006c009802b013a00cc01b80a71bd611fc00a80248067165400d802b013a009c4328e5500260ecc019803d009641546f5404b803201f401582370522259c4108095087d00ce00b801b0056027401388651caa0064009828f06de00ac72a807d0522047c4108f3b087a042404540278036004c01583b3019202ac01380331e76020c0258595002e1234410829d0fe637aa025c02b088a11dc72a4033805601aa013c0c9005600dc05385951e2237ac0408017053a2084013806b1e75009e01585a9071a01da00dc013006201b2009c01300563e8c0138f970036111405c8e528037006c79c802b1f46009c7cb80130066394c3ff804b1edd00ce7d1819d0c25006e0138f97044e394c00d8445002619cc0158fa304fe3fa41e384b504b60482013c02b1f46004c48d844309ae19cc04d806f0242394c7b7853500fa0064285401380563e8c00380331ca601f40d180270026110c02d80650506005c29a80f7227501960158fa31e72001c0198e530346009c2f4807d005e0b2a02dc02b1f46001c0198e530346009c0098443003201cc7b7401380563e8c00380331ca6068c01383b100b6004c00c8de91ede28a40f3803c80b700ac7d1805b05e63ce202dc02b1f46001c0198e530346009c032802f096a01f403488550656077402d8159021e04541bb86a880d300ac7d180331ca601f42f7801680cb00cc729807d00563e8c0328069002d01960158fa310ee3ce40198e5300fa2154195805b02be14a4288405b846a058c04940338056026c7d1402b809a00cc015805b1ca5017e08d803c80b700cc02680a08083092c1228e408067013419080330082026412e80438b2a005a020c671076a0c94273884d0a562c04152827f028e404c01e8227037a01041338141015d00ae026832103fe00ca014c0c9013e3cda013c0c91f2d009604083988047089c72a4017804a3e840218023004e3de40128fa1002e01347d3805b007a11742dc821b1f61009e012807f1f4100960118017009a3e9c1da81f9004a0192011c0d71e2a005c0268fa71bde06847d080291f6201c41408fb6802f005c0a9801700f6008c0ff8e5c8047005c7d6802b00bd005e7d08fad00fe3de40218017044e3e9c011802680ff01fc3018f4280ff089c021ce5d00fa010a03dcfa701123eb202dc03f004f06846f74023804e008c00340279e86009c25b8043002e3e9c1ae8fb71e2a02cc1a48fb080870edc0a782e48047008c021402780f601fc02d8e5c802f009c00b8fb0804f009c3f981df1bdd009e0268fad02fa00f41138f4300fe009c25b8007096a1ffc15f88311ef20454185801d02c6040478a4017876611dc2fa8f15009a0ecc01b803b1bde00f400b80c504d23eda062c0811f5a03142ce40a396ba02a4029406d835200b2032cfe10079017e02f82271e85017e02f802f007a028c6f7806d00c9028e01e807f009a3eb4017803703d101b603f81f7017608d40368e5d02f2113c20280a280db07dc0268fad00da10142f480d507ad00ae015892b1f4e022678a80891cba138c24c82852066128c062c227012902262f480891bde00940624089802601f4189806580523ec202fc015123d00a60328def00be02247d68f430bc600a41df802f055500a6015802901c60aaa044c04d1f4e017c1318f4280cb2bb403284cd1f59019602f819b1e85017e0328fad00be3e9c2d78fb701ae0a3c2d6803d0886022206bc227077e188472e405f8b5e017a045c4550115017e20c85f50bc60ec45e4896b00be041a032c04d1f4e089c72e807d04f23fdc5d284430b5a10446f7404b803a0bca016c157125600b40648157125600846ed80271c8200ec222804b0bea0192025c04b1ee503260268f9901ae17e47cf80c902123cda06bc0d7036a16547d080d901be05f401e40d981b20c3a06fc04d01c23e6206bce5101ae037c3f98de681bf01f40268f9900261654079811881af01347cc8595007600dc7d0803d077a0382051c0d70145037619080b081ab110c17940d39cea081c73b40cd84a61f92065c2271ca1015e11380568193045c787409f9f2e0d9c2ca8fa0813702e41138f390a6e027c04d8f96817302e43ff8f6e8173089c0648f38813f0ae47d180b9013d03263018f97017300ac2f48196814310ac7b780a101723aec0658fa7044e0d6c79c40b9807e196c6f440a18106027e1138f3881370cdc003408b80760134045820d0805025e0328d9e810f0f7401940858026303203bc6171ca901ae7cc82270506042472a8fad00c63e8c3f98deb12ce11140328237014d018e7cc82791fee094472a822702563cea027ce551ca2173c72e40499b7a0fb40de4041825e08aa003c0071e7e0a0c7da80411f4a01347d5810909ce01247ba804f007a0204031848f010e00546f6406380823e940268fab000e3cfc1418fb50a6a0c947ce81ef147e3962027c0411f4a01347d580071e7e0a0c7da8535076604247f9803b0022013c0b38e58809f) (ReplayFast.packedGroup 6 0x400580071256004401d8017000a0c840018f7d001237cc00f86211cc1001e000800b002e0014003832100063df47648257154e1fcc6f94005800a0034005800f0bea00ec003832105160cfc83080b100260b244b78fd28027153c1e782b1040a1e62007c001001605f43f9803b1256005c003859500060c840e58137001e09e4145883520c2004c0848401085e074c0bd82c9002a060a009c2790006005c005892b00220184139400f802e001c2ca800306423e0c0048132801b003400b800b0b2a000c3f98dab025a37e2006c3210019001600083210016001401d8053006e16d42ca85bd0a8e003c0588009002e001c2ca80031b5636fc0618df8801f0f2c3188798800b004c0038003002e165400585f90bae0c8408485f50b6a1cc4002805309720ecc007801101621aac0108daa800b00040018017000e165413c88350b7a16d42a5800b0642072c23280050946136c0ed841f0926088409b8aeb15fa19245814013802e002c00380030642072c009846507fe107c20e8495026e033406840138002001c2ca85b50b7a002c2a38c9509b6005c1d980030642006405880050036080c009841f0709006e00583b308ed006600783cb03062ecc00ac1050a9d002e000801500161654001801704f218a47fb80191f7e13ec76482b70102044c06e8529079605cc4b780bc803316540018017001609e441a801500323b4429a8ccf1d11006613c906f0b2a000c13a82bd1e39005600d800b0012050a009c32100b20502001c013002a0c8400c8053003a000c00083210b2a16bc09c80dd00a600fc19d81ef1c8d0076190810b00a5006e01280028033006c1908603016100560008321002a04fc145801d1ba2008c00080150032380c012c0c70cd603fa011c31b1b5d00660008007002a0a2c830802300320f62011c001002a00746e88321027e01746ce401d8002001c00a828b20c216bc3cc8e030033094c5708dc2802b008c113801904f216541908053003a1bbc00a40238642058200dc00717921e6411a8253016e05445734019876e0c8401381410032002c19782a91b21006619083b7004e00ec0a082791fee00640588325021220c41c080968033165429b802d12e2367c0178da2802b363c06d8db68027001c190800900a6004c192879904a60a2c8308fd305920a6c1588050802701e406e400d8012014a005c00700b2003419080130016003430182790642014c01f801a801b002c15483211c8a0074006811b1c29003615483211c8a00240608d9a80170c847bd800b1e8a089c14686211cbd002e00080831f72001c09385351a9e352c1908f7b002a09ec13c84d9067a0c546f887a1106a156c23a802110d614142c190d10ff642144148023061a080400680191fc22234763814b0015008e145904104f641ec3d0814d0dfa3294223808f04da06ca00ac32100123dea001c0070006000400a8023007e030200ac001064200547c28dfb003a00fc03382e4802b0004190804700021654190878501de020c0588359002a034c275803f1c05005600080151b85000e00183c9004a00a4060802a805f179c019402b804a04c2014c03f02610096012802786420cec0094025800603041e48d9b0b2a01f4222840f1bfd005602281bc800700540de828f0bb6176401f8321004a3e041d482470402000a012c5db0bb20c840124015864202a46fe8059002a37dc2ec85db004b0cec1d48002802b0c846f180591bee00741978014804701646f9400d851a003414440159d2606f46e2400b80b23c5a000c0070642000414582ef016209fc80980150cd2008c005884d054a0b240d9824d15cd00560038321002a020c05881cb0759005600082e4801719c42954001804600740088321009a0ed40008fe1002e09e47fb800b002a0a3409382270162117c57c40158ce2051a000c00700b2008c00e8007002a0134098813d00020c840a08227049e02c2011c007064201342ca80e5006a01647bd82791fee008c722838d12e2037429483250cf9008e003832100a6013401a80591ef609e41da81bd0037377c11381c50161005e02c80068027089c05840098a1a001e1908039000e22040038387002600240b0802880270c240034009800e0c240044007800e00ac0098f99064202740528017002a00646f580551ca9005e02f80070056004c7cc828f1bd6001c0158321013a09e414582ef1e76040c0114013876e001c004c02b0012018c0214007800e005c00d80130011006e29b82190011005e0048083002701d47794007800e004c01880870011001e003807d0642015c17240078026001c00b80cb00620a0c0464017808221542e78016802700240d48013002a006400d8057004e0a3c01280b50079009e1138d96803706a405880090526004e0d48265050606a4009801b04f2080405880cf004b089c711401b8026005c0048049012200f2009c32f0013004c00480c9004a00ec01b801b014603d40258013004a00ec02f40098026006c01280a3003a00ec01e80090d86006c058801300360094051801d007600f401382e0805b14dc19b4025802600b400d8025016200bc30180c8805f006c01280b10012004c01781fc8097005400c8d968067199407f839307460e6c58082b3015a02fc18582fd0e26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34179 : (runProg 6 (evenMask 217) (s34179,get4 s34179 0) p34179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u37 Z2693 37) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s34179 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1015,Z5067,Z1015,Z1015⟩,⟨Z1815,Z5828,Z1815,Z1815⟩,⟨Z2628,Z6863,Z2628,Z2628⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3852,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u96 Z1232 96),Z5258,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),(R Z6038 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7035,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z500 74),Z4333,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1451 96),Z5410,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2240 u75 75),Z6322,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3132,(R Z7306 u75 75),Z3132,Z3132⟩⟩,⟨⟨Z741,Z4828,Z741,Z741⟩,⟨(R u32 Z1629 32),Z5701,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),Z6664,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3392,Z7529,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3665,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1038,Z5127,Z1038,Z1038⟩,⟨Z1852,Z5855,Z1852,Z1852⟩,⟨Z2675,(R Z6918 u75 75),Z2675,Z2675⟩⟩,⟨⟨(R Z295 u69 69),Z3871,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5287,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6080,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z7076,Z3009,Z3009⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4537,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1505 89),Z5520,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2281 112),Z6368,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u118 Z3201 118),(R Z7368 u75 75),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4900,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z5733,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),Z6729,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3445,Z7596,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R u85 Z1126 85),Z5158,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z5895,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6946,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z332,Z3981,Z332,Z332⟩,⟨(R u74 Z1347 74),Z5334,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2162 u10 10),Z6132,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3044,Z7104,Z3044,Z3044⟩⟩,⟨⟨Z632,Z4677,Z632,Z632⟩,⟨(R u32 Z1535 32),Z5565,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,Z6426,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7421,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z930 u81 81),Z4942,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1734 u33 33),Z5763,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2480 112),(R Z6770 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3505,Z7756,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z182,Z3800,Z182,Z182⟩,⟨(R u85 Z1186 85),Z5200,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u55 Z1996 55),Z5980,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2924 113),Z6994,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z375,Z4169,Z375,Z375⟩,⟨Z1413,Z5374,Z1413,Z1413⟩,⟨Z2203,(R Z6254 u75 75),Z2203,Z2203⟩,⟨Z3086,Z7156,Z3086,Z3086⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4745,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),Z5646,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),Z6574,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,Z7476,Z3327,Z3327⟩⟩,⟨⟨Z980,Z5035,Z980,Z980⟩,⟨(R (R Z1786 u33 33) u51 51),Z5785,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2550 113),Z6799,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z5071,Z1019,Z1019⟩,⟨Z1822,Z5832,Z1822,Z1822⟩,⟨Z2648,Z6883,Z2648,Z2648⟩⟩,⟨⟨Z261,Z3857,Z261,Z261⟩,⟨(R u96 Z1241 96),Z5262,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z6048,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,(R Z7058 u75 75),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z504 74),Z4397,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1458 96),Z5414,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z6338,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3152 u117 117),(R Z7313 u75 75),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z765,Z4849,Z765,Z765⟩,⟨(R u32 Z1636 32),Z5707,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z6708,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,Z7537,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1070 85),Z5137,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1865,Z5861,Z1865,Z1865⟩,⟨Z2679,(R Z6925 u75 75),Z2679,Z2679⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R Z1329 u25 25),Z5293,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2115,Z6098,Z2115,Z2115⟩,⟨(R (R Z3025 u51 51) u57 57),Z7082,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4588,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u89 Z1511 89),Z5531,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2295,Z6390,Z2295,Z2295⟩,⟨(R u55 Z3228 55),Z7401,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z883,Z4905,Z883,Z883⟩,⟨(R u96 Z1655 96),Z5743,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),Z6735,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3455,Z7612,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z160,Z3763,Z160,Z160⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5177,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1963,Z5943,Z1963,Z1963⟩,⟨(R u55 Z2795 55),Z6953,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z344,Z4013,Z344,Z344⟩,⟨Z1360,Z5353,Z1360,Z1360⟩,⟨Z2168,Z6146,Z2168,Z2168⟩,⟨Z3048,Z7130,Z3048,Z3048⟩⟩,⟨⟨(R Z639 u9 9),Z4701,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1549 96),Z5576,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2343 u101 101),Z6448,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7447,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z934 u81 81),Z4957,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1749,Z5767,Z1749,Z1749⟩,⟨(R u112 Z2484 112),Z6779,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3512,Z7820,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z186,Z3824,Z186,Z186⟩,⟨Z1201,Z5213,Z1201,Z1201⟩,⟨(R (R Z2024 u101 101) u119 119),Z5996,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u113 Z2933 113),Z7002,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,Z4201,Z380,Z380⟩,⟨(R u32 Z1420 32),Z5391,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2208,(R Z6272 u75 75),Z2208,Z2208⟩,⟨Z3101,Z7162,Z3101,Z3101⟩⟩,⟨⟨(R Z694 u10 10),Z4758,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1599 96),Z5658,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z6592,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,Z7487,Z3335,Z3335⟩⟩,⟨⟨(R Z985 u81 81),Z5055,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1796,Z5791,Z1796,Z1796⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6809,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨Z1025,Z5083,Z1025,Z1025⟩,⟨Z1843,Z5837,Z1843,Z1843⟩,⟨Z2661,Z6888,Z2661,Z2661⟩⟩,⟨⟨Z270,Z3862,Z270,Z270⟩,⟨(R u96 Z1247 96),Z5266,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z6064,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2994,(R Z7065 u75 75),Z2994,Z2994⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4449,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5459,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2260 48),Z6348,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3157 u117 117),(R Z7325 u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z775 u75 75),Z4863,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1643 96),Z5715,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R Z6715 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3428,Z7554,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3701,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5141,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1873 37),Z5865,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u118 Z2774 118),Z6932,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z308,Z3880,Z308,Z308⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5305,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R Z2134 u73 73),Z6112,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3030,Z7089,Z3030,Z3030⟩⟩,⟨⟨(R u74 Z605 74),Z4625,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1521 32),Z5547,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u37 Z2310 37),Z6398,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R Z3258 u119 119),Z7408,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z907 u50 50),Z4915,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5747,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2472 112),Z6742,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3488,Z7622,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z172,Z3769,Z172,Z172⟩,⟨(R u118 Z1140 118),Z5185,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1970 118),Z5958,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6961,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z349 u69 69),Z4045,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1382 u25 25),Z5360,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u74 Z2177 74),Z6166,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3052,Z7136,Z3052,Z3052⟩⟩,⟨⟨Z647,Z4717,Z647,Z647⟩,⟨(R u96 Z1559 96),Z5585,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2347 u101 101),Z6536,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3319,Z7455,Z3319,Z3319⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5002,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1756,Z5776,Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z6786,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3531⟩⟩,⟨⟨⟨Z190,Z3828,Z190,Z190⟩,⟨(R u32 Z1210 32),Z5227,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2028 u119 119),Z6008,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7016,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z401,Z4233,Z401,Z401⟩,⟨(R u32 Z1430 32),Z5395,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,(R Z6292 u75 75),Z2226,Z2226⟩,⟨Z3108,(R Z7293 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z721,Z4774,Z721,Z721⟩,⟨(R u96 Z1603 96),Z5679,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6600,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3352,Z7494,Z3352,Z3352⟩⟩,⟨⟨Z992,Z5059,Z992,Z992⟩,⟨Z1800,Z5813,Z1800,Z1800⟩,⟨(R u113 Z2558 113),Z6839,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,Z5105,Z1030,Z1030⟩,⟨Z1847,Z5851,Z1847,Z1847⟩,⟨Z2671,Z6895,Z2671,Z2671⟩⟩,⟨⟨Z288,Z3867,Z288,Z288⟩,⟨(R u89 Z1293 89),Z5274,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨Z2998,Z7069,Z2998,Z2998⟩⟩,⟨⟨Z518,Z4509,Z518,Z518⟩,⟨(R u89 Z1498 89),Z5505,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2274 112),Z6352,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,(R Z7355 u75 75),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4879,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z5726,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),Z6721,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3436,Z7590,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5146,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5870,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R u118 Z2778 118),Z6939,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z322 u3 3),Z3902,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u89 Z1340 89),Z5312,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2150,Z6116,Z2150,Z2150⟩,⟨Z3035,Z7097,Z3035,Z3035⟩⟩,⟨⟨Z621,Z4633,Z621,Z621⟩,⟨(R u32 Z1531 32),Z5561,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,Z6414,Z2314,Z2314⟩,⟨(R Z3262 u119 119),Z7414,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z923,Z4927,Z923,Z923⟩,⟨Z1723,Z5751,Z1723,Z1723⟩,⟨(R u112 Z2476 112),(R Z6764 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3498,Z7734,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z176,Z3793,Z176,Z176⟩,⟨(R Z1169 u21 21),Z5192,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1988 37),Z5970,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R Z2866 u54 54),Z6968,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z354,Z4124,Z354,Z354⟩,⟨(R u89 Z1399 89),Z5369,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2183,(R Z6238 u75 75),Z2183,Z2183⟩,⟨Z3075,Z7143,Z3075,Z3075⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4729,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z5616,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z6560,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3323,Z7468,Z3323,Z3323⟩⟩,⟨⟨Z968,Z5018,Z968,Z968⟩,⟨Z1762,Z5780,Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z6792,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3832,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1218 32),Z5247,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z6024,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,Z7024,Z2962,Z2962⟩⟩,⟨⟨(R u74 Z496 74),Z4249,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1444 96),Z5405,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z6300,Z2236,Z2236⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7300 u75 75),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z737,Z4789,Z737,Z737⟩,⟨(R u96 Z1607 96),Z5693,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),Z6646,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3375,Z7500,Z3375,Z3375⟩⟩,⟨⟨Z1010,Z5063,Z1010,Z1010⟩,⟨Z1811,Z5824,Z1811,Z1811⟩,⟨(R u113 Z2615 113),Z6847,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1016,Z5068,Z1016,Z1016⟩,⟨Z1817,Z5829,Z1817,Z1817⟩,⟨Z2645,Z6867,Z2645,Z2645⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3854,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u96 Z1235 96),Z5259,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z6042,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2976,(R Z7053 u75 75),Z2976,Z2976⟩⟩,⟨⟨(R u74 Z501 74),Z4349,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1452 96),Z5411,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2241 u75 75),Z6324,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3141,(R Z7307 u75 75),Z3141,Z3141⟩⟩,⟨⟨Z747,Z4839,Z747,Z747⟩,⟨(R u32 Z1632 32),Z5702,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2406 48),Z6668,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3393,Z7530,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,Z5128,Z1039,Z1039⟩,⟨Z1854,Z5856,Z1854,Z1854⟩,⟨Z2676,(R Z6919 u75 75),Z2676,Z2676⟩⟩,⟨⟨(R Z296 u69 69),Z3873,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5288,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6092,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z7079,Z3018,Z3018⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4549,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),Z5524,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2285 112),Z6374,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,(R Z7385 u75 75),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4902,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z5738,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z6730,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3446,Z7598,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z152,Z3760,Z152,Z152⟩,⟨(R u85 Z1127 85),Z5160,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1924,Z5914,Z1924,Z1924⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6949,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z333,Z3989,Z333,Z333⟩,⟨(R u74 Z1349 74),Z5336,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2164,Z6136,Z2164,Z2164⟩,⟨Z3045,Z7105,Z3045,Z3045⟩⟩,⟨⟨Z633,Z4689,Z633,Z633⟩,⟨(R u96 Z1546 96),Z5571,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,Z6428,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7422,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z931 u81 81),Z4943,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5764,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R Z6772 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3506,Z7776,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z183,Z3820,Z183,Z183⟩,⟨(R u85 Z1188 85),Z5202,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 Z1997 55),Z5990,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u113 Z2927 113),Z6995,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z377,Z4172,Z377,Z377⟩,⟨(R u32 Z1414 32),Z5376,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,(R Z6260 u75 75),Z2204,Z2204⟩,⟨Z3092,Z7157,Z3092,Z3092⟩⟩,⟨⟨Z671,Z4751,Z671,Z671⟩,⟨(R u32 Z1580 32),Z5649,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),Z6576,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,Z7477,Z3328,Z3328⟩⟩,⟨⟨Z982,Z5041,Z982,Z982⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5786,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2551 113),Z6804,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,Z5072,Z1022,Z1022⟩,⟨Z1828,Z5833,Z1828,Z1828⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6885 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z262,Z3859,Z262,Z262⟩,⟨(R u96 Z1242 96),Z5263,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z6050,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,(R Z7059 u75 75),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z505 74),Z4401,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1466,Z5415,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6342,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3153 u117 117),(R Z7318 u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z771 u75 75),Z4854,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1638 32),Z5712,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),Z6710,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,Z7538,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5138,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1866,Z5862,Z1866,Z1866⟩,⟨Z2680,(R Z6926 u75 75),Z2680,Z2680⟩⟩,⟨⟨Z302,Z3877,Z302,Z302⟩,⟨(R (R Z1330 u10 10) u25 25),Z5298,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2121,Z6100,Z2121,Z2121⟩,⟨Z3026,Z7085,Z3026,Z3026⟩⟩,⟨⟨(R Z588 u10 10),Z4596,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u85 Z1512 85),Z5537,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u37 Z2300 37),Z6392,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3234,Z7402,Z3234,Z3234⟩⟩,⟨⟨Z894,Z4910,Z894,Z894⟩,⟨(R u96 Z1656 96),Z5744,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2468 48),Z6738,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3456,Z7615,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z161,Z3764,Z161,Z161⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5178,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u118 Z1966 118),Z5951,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u55 Z2796 55),Z6956,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z346,Z4017,Z346,Z346⟩,⟨Z1368,Z5357,Z1368,Z1368⟩,⟨Z2170,Z6148,Z2170,Z2170⟩,⟨Z3049,Z7131,Z3049,Z3049⟩⟩,⟨⟨(R Z640 u9 9),Z4705,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1556 96),Z5577,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,Z6533,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7451,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z936,Z4969,Z936,Z936⟩,⟨Z1751,Z5773,Z1751,Z1751⟩,⟨(R u112 Z2485 112),Z6780,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3514,Z7822,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z187,Z3825,Z187,Z187⟩,⟨(R u32 Z1203 32),Z5217,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2025 u101 101),Z6002,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7003,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z385,Z4209,Z385,Z385⟩,⟨(R u32 Z1424 32),Z5392,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2209,(R Z6284 u75 75),Z2209,Z2209⟩,⟨Z3103,Z7170,Z3103,Z3103⟩⟩,⟨⟨(R Z697 u10 10),Z4763,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1600 96),Z5668,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z6594,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,Z7488,Z3337,Z3337⟩⟩,⟨⟨(R Z986 u81 81),Z5056,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1797,Z5797,Z1797,Z1797⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6811,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,Z5091,Z1027,Z1027⟩,⟨Z1844,Z5842,Z1844,Z1844⟩,⟨Z2664,Z6891,Z2664,Z2664⟩⟩,⟨⟨Z272,Z3863,Z272,Z272⟩,⟨(R u89 Z1281 89),Z5267,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2073 112),Z6066,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2995,(R Z7066 u75 75),Z2995,Z2995⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4452,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5467,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2261 48),Z6349,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R Z7329 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z777,Z4867,Z777,Z777⟩,⟨(R u96 Z1644 96),Z5716,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),Z6716,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3430,Z7565,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5143,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1875 37),Z5866,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u118 Z2775 118),Z6933,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z309,Z3881,Z309,Z309⟩,⟨(R u89 Z1337 89),Z5306,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2135 u73 73),Z6113,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3031,Z7092,Z3031,Z3031⟩⟩,⟨⟨(R Z616 u75 75),Z4628,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1522 32),Z5548,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2311,Z6399,Z2311,Z2311⟩,⟨(R Z3259 u119 119),Z7409,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z908 u50 50),Z4916,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5748,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2473 112),Z6745,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3489,Z7630,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z173,Z3771,Z173,Z173⟩,⟨Z1148,Z5186,Z1148,Z1148⟩,⟨(R Z1972 u101 101),Z5960,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6962,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z350 u69 69),Z4101,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1388 89),Z5362,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u74 Z2178 74),Z6168,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3054,Z7138,Z3054,Z3054⟩⟩,⟨⟨Z648,Z4720,Z648,Z648⟩,⟨(R u96 Z1561 96),Z5586,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6542,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,Z7458,Z3320,Z3320⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5007,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1759,Z5777,Z1759,Z1759⟩,⟨(R u113 Z2508 113),Z6787,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3533⟩⟩,⟨⟨⟨Z191,Z3829,Z191,Z191⟩,⟨(R u32 Z1212 32),Z5230,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2029 u101 101) u119 119),Z6018,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z2946,Z7019,Z2946,Z2946⟩⟩,⟨⟨Z403,Z4236,Z403,Z403⟩,⟨(R u32 Z1431 32),Z5396,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z6294,Z2227,Z2227⟩,⟨Z3109,(R Z7294 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z724,Z4775,Z724,Z724⟩,⟨(R u96 Z1604 96),Z5681,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6630,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3357,Z7495,Z3357,Z3357⟩⟩,⟨⟨Z993,Z5060,Z993,Z993⟩,⟨Z1808,Z5815,Z1808,Z1808⟩,⟨(R u113 Z2603 113),Z6841,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3658,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z5110,Z1031,Z1031⟩,⟨Z1848,Z5852,Z1848,Z1848⟩,⟨Z2672,Z6898,Z2672,Z2672⟩⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5276,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2084,Z6075,Z2084,Z2084⟩,⟨Z2999,Z7072,Z2999,Z2999⟩⟩,⟨⟨Z519,Z4512,Z519,Z519⟩,⟨(R u89 Z1499 89),Z5507,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2275 112),Z6362,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3182 u54 54),(R Z7360 u75 75),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4880,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z5727,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),Z6722,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,Z7591,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1122 85),Z5147,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5871,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u118 Z2779 118),Z6940,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3938,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5317,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2153,Z6119,Z2153,Z2153⟩,⟨Z3041,Z7098,Z3041,Z3041⟩⟩,⟨⟨Z622,Z4645,Z622,Z622⟩,⟨(R u32 Z1532 32),Z5562,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u37 Z2315 37),Z6416,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3264,Z7416,Z3264,Z3264⟩⟩,⟨⟨Z924,Z4931,Z924,Z924⟩,⟨Z1725,Z5758,Z1725,Z1725⟩,⟨(R u112 Z2477 112),(R Z6765 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,Z7740,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z177,Z3794,Z177,Z177⟩,⟨(R u85 Z1175 85),Z5196,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u55 (R u37 Z1989 37) 55),Z5974,(R u55 (R u37 Z1989 37) 55),(R u55 (R u37 Z1989 37) 55)⟩,⟨(R u118 Z2879 118),Z6969,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z356,Z4129,Z356,Z356⟩,⟨(R u89 Z1401 89),Z5370,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2189,(R Z6239 u75 75),Z2189,Z2189⟩,⟨Z3077,Z7144,Z3077,Z3077⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4732,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5624,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z6564,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3324,Z7471,Z3324,Z3324⟩⟩,⟨⟨Z971,Z5020,Z971,Z971⟩,⟨Z1763,Z5781,Z1763,Z1763⟩,⟨(R u113 Z2518 113),Z6793,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3842,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1219 32),Z5248,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z6026,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z7025,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z497 74),Z4293,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1445 96),Z5406,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u75 75),Z6310,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7301 u75 75),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z738,Z4793,Z738,Z738⟩,⟨(R u96 Z1608 96),Z5697,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),Z6648,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,Z7522,Z3384,Z3384⟩⟩,⟨⟨Z1011,Z5064,Z1011,Z1011⟩,⟨Z1812,Z5825,Z1812,Z1812⟩,⟨(R u113 Z2616 113),Z6849,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1017,Z5069,Z1017,Z1017⟩,⟨Z1818,Z5830,Z1818,Z1818⟩,⟨Z2646,Z6868,Z2646,Z2646⟩⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨(R u96 Z1236 96),Z5260,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z6044,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2979,(R Z7054 u75 75),Z2979,Z2979⟩⟩,⟨⟨(R u74 Z502 74),Z4352,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1456 96),Z5412,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z6326,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3147,(R Z7310 u75 75),Z3147,Z3147⟩⟩,⟨⟨Z748,Z4843,Z748,Z748⟩,⟨(R u32 Z1633 32),Z5704,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2407 48),Z6672,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,Z7532,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1040,Z5132,Z1040,Z1040⟩,⟨Z1856,Z5857,Z1856,Z1856⟩,⟨Z2677,(R Z6922 u75 75),Z2677,Z2677⟩⟩,⟨⟨(R Z297 u69 69),Z3874,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1307,Z5289,Z1307,Z1307⟩,⟨Z2110,Z6094,Z2110,Z2110⟩,⟨(R (R Z3021 u51 51) u57 57),Z7080,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4569,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5526,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2286 112),Z6378,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,(R Z7386 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4903,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1653 96),Z5741,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),(R Z6732 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3452,Z7602,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3761,Z158,Z158⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5167,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1931 37),Z5930,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6950,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z336,Z3993,Z336,Z336⟩,⟨(R u74 Z1350 74),Z5337,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2166 74),Z6142,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3046,Z7106,Z3046,Z3046⟩⟩,⟨⟨Z634,Z4693,Z634,Z634⟩,⟨(R u96 Z1547 96),Z5573,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,Z6440,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7444,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z932 u81 81),Z4944,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5765,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R Z6777 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3508,Z7781,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z184,Z3821,Z184,Z184⟩,⟨Z1191,Z5203,Z1191,Z1191⟩,⟨Z2010,Z5992,Z2010,Z2010⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6998,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z378,Z4193,Z378,Z378⟩,⟨(R u32 Z1418 32),Z5379,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2205,(R Z6268 u75 75),Z2205,Z2205⟩,⟨Z3099,Z7160,Z3099,Z3099⟩⟩,⟨⟨Z679,Z4752,Z679,Z679⟩,⟨(R u32 Z1581 32),Z5651,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),Z6578,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,Z7478,Z3331,Z3331⟩⟩,⟨⟨(R Z983 u81 81),Z5042,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5787,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),Z6805,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5077,Z1023,Z1023⟩,⟨Z1834,Z5834,Z1834,Z1834⟩,⟨(R (R Z2652 u50 50) u51 51),Z6886,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z263,Z3860,Z263,Z263⟩,⟨(R u96 Z1244 96),Z5264,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z6052,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,(R Z7061 u75 75),Z2991,Z2991⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4405,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1476,Z5416,Z1476,Z1476⟩,⟨(R u48 Z2255 48),Z6344,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3155 u117 117),(R Z7319 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z773 u75 75),Z4860,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1640 32),Z5713,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),Z6712,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3425,Z7550,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3697,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5139,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1869,Z5863,Z1869,Z1869⟩,⟨(R u118 Z2771 118),(R Z6929 u75 75),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z303,Z3878,Z303,Z303⟩,⟨(R (R Z1331 u10 10) u25 25),Z5303,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R Z2131 u73 73),(R Z6108 u75 75),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3028,Z7086,Z3028,Z3028⟩⟩,⟨⟨Z590,Z4601,Z590,Z590⟩,⟨Z1519,Z5541,Z1519,Z1519⟩,⟨Z2302,Z6396,Z2302,Z2302⟩,⟨Z3249,Z7404,Z3249,Z3249⟩⟩,⟨⟨(R Z905 u50 50),Z4911,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1657 96),Z5745,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2469 48),Z6739,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3460,Z7617,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3765,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1133,Z5183,Z1133,Z1133⟩,⟨Z1968,Z5954,Z1968,Z1968⟩,⟨(R u55 Z2797 55),Z6957,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R Z347 u69 69),Z4025,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1380,Z5358,Z1380,Z1380⟩,⟨(R u74 Z2171 74),Z6160,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3050,Z7134,Z3050,Z3050⟩⟩,⟨⟨(R Z643 u9 9),Z4708,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1557 96),Z5580,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2345 u101 101),Z6534,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3317,Z7452,Z3317,Z3317⟩⟩,⟨⟨Z941,Z4992,Z941,Z941⟩,⟨Z1752,Z5774,Z1752,Z1752⟩,⟨(R u112 Z2487 112),Z6783,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3527⟩⟩,⟨⟨⟨Z188,Z3826,Z188,Z188⟩,⟨(R u32 Z1206 32),Z5224,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6004,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u113 Z2936 113),Z7006,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z391,Z4212,Z391,Z391⟩,⟨(R u32 Z1425 32),Z5393,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,(R Z6288 u75 75),Z2217,Z2217⟩,⟨Z3104,Z7171,Z3104,Z3104⟩⟩,⟨⟨(R u74 Z702 74),Z4769,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1601 96),Z5669,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z6596,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,Z7491,Z3339,Z3339⟩⟩,⟨⟨(R Z988 u81 81),Z5057,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1798,Z5799,Z1798,Z1798⟩,⟨(R u113 Z2556 113),Z6815,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,Z5097,Z1028,Z1028⟩,⟨Z1845,Z5846,Z1845,Z1845⟩,⟨Z2669,Z6892,Z2669,Z2669⟩⟩,⟨⟨Z285,Z3864,Z285,Z285⟩,⟨(R u89 Z1284 89),Z5269,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2074 112),Z6068,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2996,(R Z7067 u75 75),Z2996,Z2996⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4465,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R Z1490 u21 21),Z5470,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2269 112),Z6350,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3179 u54 54),(R Z7331 u75 75),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4869,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z5718,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),Z6717,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,Z7566,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5144,Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z5867,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u118 Z2776 118),Z6936,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z310,Z3886,Z310,Z310⟩,⟨(R u89 Z1338 89),Z5309,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨Z3032,Z7093,Z3032,Z3032⟩⟩,⟨⟨Z618,Z4629,Z618,Z618⟩,⟨(R u32 Z1523 32),Z5550,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u37 Z2312 37),Z6400,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3260,Z7410,Z3260,Z3260⟩⟩,⟨⟨Z920,Z4921,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5749,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2474 112),Z6746,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3495,Z7631,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z174,Z3773,Z174,Z174⟩,⟨(R u55 Z1155 55),Z5189,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1977,(R Z5966 u75 75),Z1977,Z1977⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6964,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z352 u69 69),Z4117,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1390 89),Z5363,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2180 74),(R Z6234 u75 75),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3055,Z7139,Z3055,Z3055⟩⟩,⟨⟨Z654,Z4725,Z654,Z654⟩,⟨(R u32 Z1573 32),Z5597,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z6546,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3321,Z7459,Z3321,Z3321⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5015,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1760,Z5778,Z1760,Z1760⟩,⟨(R u113 Z2509 113),Z6790,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3534⟩⟩,⟨⟨⟨Z192,Z3830,Z192,Z192⟩,⟨(R u32 Z1215 32),Z5236,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z6020,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,Z7020,Z2958,Z2958⟩⟩,⟨⟨Z404,Z4237,Z404,Z404⟩,⟨(R u32 Z1432 32),Z5403,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z6295,Z2229,Z2229⟩,⟨Z3115,(R Z7297 u75 75),Z3115,Z3115⟩⟩,⟨⟨Z735,Z4778,Z735,Z735⟩,⟨(R u96 Z1605 96),Z5684,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z6632,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3359,Z7498,Z3359,Z3359⟩⟩,⟨⟨Z999,Z5061,Z999,Z999⟩,⟨Z1809,Z5816,Z1809,Z1809⟩,⟨(R u113 Z2604 113),Z6842,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1036,Z5116,Z1036,Z1036⟩,⟨Z1850,Z5853,Z1850,Z1850⟩,⟨Z2673,Z6899,Z2673,Z2673⟩⟩,⟨⟨Z293,Z3869,Z293,Z293⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5278,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6076,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3005,Z7073,Z3005,Z3005⟩⟩,⟨⟨Z522,Z4533,Z522,Z522⟩,⟨(R u85 Z1500 85),Z5508,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2279 112),Z6364,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3184 u54 54),(R Z7361 u75 75),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4882,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z5730,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),Z6724,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3439,Z7594,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1124 85),Z5152,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),Z5872,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨(R u118 Z2780 118),Z6943,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3954,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 Z1342 89),Z5330,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2158 u10 10),Z6120,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3042,Z7100,Z3042,Z3042⟩⟩,⟨⟨Z627,Z4673,Z627,Z627⟩,⟨(R u32 Z1533 32),Z5563,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,Z6422,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7417,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z926,Z4932,Z926,Z926⟩,⟨Z1730,Z5760,Z1730,Z1730⟩,⟨(R u112 Z2478 112),(R Z6766 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3501,Z7752,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z179,Z3797,Z179,Z179⟩,⟨(R u85 Z1177 85),Z5197,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1990 37),Z5976,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R Z2891 u119 119),Z6970,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z357,Z4148,Z357,Z357⟩,⟨Z1404,Z5371,Z1404,Z1404⟩,⟨Z2193,(R Z6242 u75 75),Z2193,Z2193⟩,⟨Z3078,Z7152,Z3078,Z3078⟩⟩,⟨⟨(R Z668 u69 69),Z4741,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1577 32),Z5631,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),Z6566,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3325,Z7472,Z3325,Z3325⟩⟩,⟨⟨Z972,Z5022,Z972,Z972⟩,⟨Z1765,Z5782,Z1765,Z1765⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6796,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3540⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3848,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u32 Z1221 32),Z5252,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z6030,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7026,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z498 74),Z4296,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1446 96),Z5408,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u75 75),Z6314,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7304 u75 75),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z739,Z4803,Z739,Z739⟩,⟨(R u32 Z1627 32),Z5698,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2403 48),Z6650,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,Z7524,Z3385,Z3385⟩⟩,⟨⟨Z1012,Z5065,Z1012,Z1012⟩,⟨Z1813,Z5826,Z1813,Z1813⟩,⟨(R u113 Z2617 113),Z6854,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3639,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1018,Z5070,Z1018,Z1018⟩,⟨Z1821,Z5831,Z1821,Z1821⟩,⟨Z2647,Z6871,Z2647,Z2647⟩⟩,⟨⟨Z258,Z3856,Z258,Z258⟩,⟨(R u96 Z1238 96),Z5261,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z6046,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,(R Z7055 u75 75),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z503 74),Z4389,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1457 96),Z5413,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z6328,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3150,(R Z7311 u75 75),Z3150,Z3150⟩⟩,⟨⟨Z749,Z4848,Z749,Z749⟩,⟨(R u32 Z1634 32),Z5706,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2410 48),Z6704,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,Z7536,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3670,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1041,Z5133,Z1041,Z1041⟩,⟨Z1860,Z5859,Z1860,Z1860⟩,⟨Z2678,(R Z6923 u75 75),Z2678,Z2678⟩⟩,⟨⟨(R Z298 u69 69),Z3875,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1328 u10 10) u25 25),Z5291,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2112,Z6096,Z2112,Z2112⟩,⟨(R (R Z3023 u51 51) u57 57),Z7081,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5529,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2287 112),Z6380,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u55 Z3222 55),Z7398,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4904,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1654 96),Z5742,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),Z6734,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3454,Z7604,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z159,Z159⟩,⟨(R u85 Z1129 85),Z5173,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1950 u54 54),Z5942,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6952,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z343,Z4009,Z343,Z343⟩,⟨(R u74 Z1353 74),Z5339,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2167,Z6144,Z2167,Z2167⟩,⟨Z3047,Z7128,Z3047,Z3047⟩⟩,⟨⟨Z638,Z4697,Z638,Z638⟩,⟨(R u96 Z1548 96),Z5574,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2342 u101 101),Z6444,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7446,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z933 u81 81),Z4946,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5766,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6778 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3510,Z7784,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z185,Z3823,Z185,Z185⟩,⟨(R Z1199 u119 119),Z5211,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2021,Z5994,Z2021,Z2021⟩,⟨(R u113 Z2930 113),Z6999,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z379,Z4197,Z379,Z379⟩,⟨(R u32 Z1419 32),Z5381,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2206,(R Z6270 u75 75),Z2206,Z2206⟩,⟨Z3100,Z7161,Z3100,Z3100⟩⟩,⟨⟨Z680,Z4757,Z680,Z680⟩,⟨(R u32 Z1582 32),Z5652,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z6580,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,Z7486,Z3333,Z3333⟩⟩,⟨⟨(R Z984 u81 81),Z5053,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5788,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6808,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3645,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1024,Z5078,Z1024,Z1024⟩,⟨Z1839,Z5836,Z1839,Z1839⟩,⟨Z2659,Z6887,Z2659,Z2659⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨(R u96 Z1245 96),Z5265,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z6062,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2993,(R Z7062 u75 75),Z2993,Z2993⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4417,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1482,Z5417,Z1482,Z1482⟩,⟨(R u48 Z2259 48),Z6346,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3156 u117 117),(R Z7322 u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z774,Z4862,Z774,Z774⟩,⟨(R u32 Z1642 32),Z5714,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),Z6713,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3427,Z7551,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3699,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5140,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1870,Z5864,Z1870,Z1870⟩,⟨(R u118 Z2773 118),(R Z6930 u75 75),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z304,Z3879,Z304,Z304⟩,⟨(R u89 Z1335 89),Z5304,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2133 u73 73),Z6110,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3029,Z7088,Z3029,Z3029⟩⟩,⟨⟨(R Z591 u10 10),Z4617,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1520 32),Z5543,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,Z6397,Z2305,Z2305⟩,⟨Z3253,Z7405,Z3253,Z3253⟩⟩,⟨⟨(R Z906 u50 50),Z4912,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1658 96),Z5746,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6741,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3465,Z7620,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3767,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1138,Z5184,Z1138,Z1138⟩,⟨(R u118 Z1969 118),Z5956,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u55 Z2807 55),Z6958,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R Z348 u69 69),Z4029,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1381 u25 25),Z5359,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u74 Z2172 74),Z6164,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3051,Z7135,Z3051,Z3051⟩⟩,⟨⟨(R Z644 u9 9),Z4713,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1558 96),Z5581,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2346 u101 101),Z6535,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3318,Z7454,Z3318,Z3318⟩⟩,⟨⟨(R Z958 u51 51),Z5001,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1754,Z5775,Z1754,Z1754⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6784,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3528⟩⟩,⟨⟨⟨Z189,Z3827,Z189,Z189⟩,⟨(R u32 Z1209 32),Z5225,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6006,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7007,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z400,Z4221,Z400,Z400⟩,⟨(R u32 Z1426 32),Z5394,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,(R Z6290 u75 75),Z2223,Z2223⟩,⟨Z3105,Z7172,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z715 74),Z4773,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1602 96),Z5671,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6598,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3351,Z7492,Z3351,Z3351⟩⟩,⟨⟨Z989,Z5058,Z989,Z989⟩,⟨Z1799,Z5801,Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z6817,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3653,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z5100,Z1029,Z1029⟩,⟨Z1846,Z5849,Z1846,Z1846⟩,⟨Z2670,Z6894,Z2670,Z2670⟩⟩,⟨⟨Z287,Z3866,Z287,Z287⟩,⟨(R u89 Z1287 89),Z5272,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2076 112),Z6073,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2997,Z7068,Z2997,Z2997⟩⟩,⟨⟨(R u74 Z511 74),Z4493,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5483,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2273 112),Z6351,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3180 u54 54),(R Z7353 u75 75),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4878,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z5720,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),Z6718,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,Z7588,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1116 u21 21),Z5145,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1886 37),Z5869,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u118 Z2777 118),Z6937,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z320,Z3894,Z320,Z320⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5311,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2144,Z6115,Z2144,Z2144⟩,⟨Z3034,Z7094,Z3034,Z3034⟩⟩,⟨⟨Z620,Z4632,Z620,Z620⟩,⟨(R u32 Z1530 32),Z5560,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u37 Z2313 37),Z6412,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R Z3261 u119 119),Z7413,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z921,Z4926,Z921,Z921⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨(R u112 Z2475 112),Z6747,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3496,Z7632,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z175,Z3774,Z175,Z175⟩,⟨(R u55 Z1167 55),Z5191,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u37 Z1978 37),(R Z5968 u75 75),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2840,Z6965,Z2840,Z2840⟩⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,⟨(R u89 Z1397 89),Z5368,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2182 74),(R Z6236 u75 75),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3056,Z7142,Z3056,Z3056⟩⟩,⟨⟨Z660,Z4728,Z660,Z660⟩,⟨(R u32 Z1574 32),Z5603,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),Z6548,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3322,Z7460,Z3322,Z3322⟩⟩,⟨⟨Z967,Z5016,Z967,Z967⟩,⟨Z1761,Z5779,Z1761,Z1761⟩,⟨(R u113 Z2512 113),Z6791,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3536⟩⟩,⟨⟨⟨Z193,Z3831,Z193,Z193⟩,⟨(R u32 Z1216 32),Z5242,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),Z6022,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,Z7021,Z2959,Z2959⟩⟩,⟨⟨Z405,Z4245,Z405,Z405⟩,⟨(R u96 Z1440 96),Z5404,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,Z6298,Z2232,Z2232⟩,⟨Z3121,(R Z7298 u75 75),Z3121,Z3121⟩⟩,⟨⟨Z736,Z4779,Z736,Z736⟩,⟨(R u96 Z1606 96),Z5692,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z6644,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3372,Z7499,Z3372,Z3372⟩⟩,⟨⟨Z1005,Z5062,Z1005,Z1005⟩,⟨Z1810,Z5823,Z1810,Z1810⟩,⟨(R u113 Z2605 113),Z6846,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1037,Z5122,Z1037,Z1037⟩,⟨Z1851,Z5854,Z1851,Z1851⟩,⟨Z2674,(R Z6917 u75 75),Z2674,Z2674⟩⟩,⟨⟨(R Z294 u69 69),Z3870,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5280,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6078,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z7075,Z3006,Z3006⟩⟩,⟨⟨Z531,Z4536,Z531,Z531⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5513,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2280 112),Z6366,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u118 Z3189 118),(R Z7363 u75 75),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4888,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z5731,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),Z6728,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3443,Z7595,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3758,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5156,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z5879,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6944,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z331,Z3977,Z331,Z331⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5332,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2159 u10 10),Z6130,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3043,Z7101,Z3043,Z3043⟩⟩,⟨⟨Z628,Z4676,Z628,Z628⟩,⟨(R u32 Z1534 32),Z5564,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2328,Z6424,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7420,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z927,Z4940,Z927,Z927⟩,⟨(R (R Z1733 u33 33) u50 50),Z5762,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6769 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3503,Z7753,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z180,Z3799,Z180,Z180⟩,⟨(R u85 Z1185 85),Z5198,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 (R u37 Z1993 37) 55),Z5978,(R u55 (R u37 Z1993 37) 55),(R u55 (R u37 Z1993 37) 55)⟩,⟨(R u113 Z2921 113),Z6992,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z366,Z4153,Z366,Z366⟩,⟨(R Z1411 u75 75),Z5372,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2202,(R Z6244 u75 75),Z2202,Z2202⟩,⟨Z3080,Z7155,Z3080,Z3080⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4742,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z5644,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z6568,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3326,Z7473,Z3326,Z3326⟩⟩,⟨⟨Z979,Z5024,Z979,Z979⟩,⟨Z1770,Z5784,Z1770,Z1770⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6797,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3850,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1229 96),Z5253,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z6032,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7034,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4309,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1450 96),Z5409,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2239 u75 75),Z6316,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7305 u75 75),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z740,Z4808,Z740,Z740⟩,⟨(R u32 Z1628 32),Z5699,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),Z6652,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3388,Z7525,Z3388,Z3388⟩⟩,⟨⟨Z1014,Z5066,Z1014,Z1014⟩,⟨Z1814,Z5827,Z1814,Z1814⟩,⟨(R Z2626 u119 119),Z6855,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34179 ok34179)
