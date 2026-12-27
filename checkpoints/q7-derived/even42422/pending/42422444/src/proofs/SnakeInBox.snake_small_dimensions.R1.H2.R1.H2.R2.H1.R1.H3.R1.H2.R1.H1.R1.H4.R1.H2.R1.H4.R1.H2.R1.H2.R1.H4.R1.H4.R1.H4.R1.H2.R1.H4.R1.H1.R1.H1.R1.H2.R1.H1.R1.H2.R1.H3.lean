import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s39984 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3260711) (lf 747687700647411732) (lf 2113540)) (node (lf 1368103) (lf 927843788759089210) (lf 1368103) (lf 1368103)) (node (lf 117661570236615) (lf 6715425585324827770924) (lf 117661570236615) (lf 117661570236615)) (node (lf 1056863) (lf 909835987185123398) (lf 1056863) (lf 1056863))) (node (node (lf 112709673787531) (lf 3457359) (lf 1098962979258777626) (lf 112709673787531)) (node (lf 11879702695) (lf 7600770206279531741200) (lf 11879702695) (lf 11879702695)) (node (lf 14027448463) (lf 8855419042361449857082) (lf 14027448463) (lf 14027448463)) (node (lf 17114456239) (lf 74770146295816) (lf 17114456239) (lf 17114456239))) (node (node (lf 1728659) (lf 3383707) (lf 1098969576328544294) (lf 1728659)) (node (lf 16577454263) (lf 8043591147639215128600) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716114) (lf 891801246301208588) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13872528070710259286072) (lf 7305550241306580729868) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8043618172539944263826) (lf 900809546275553310) (lf 1098993765584830546) (lf 8043618172539944263826)) (node (lf 9298010295745849426076) (lf 7600815249972386922526) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003542139083) (lf 88521021685786) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056889) (lf 1107963581577723918) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 1125991174495322132) (lf 11208302727)) (node (lf 22542605918217) (lf 1135019267223158860) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712329) (lf 7896107278036934131756) (lf 1712329) (lf 1712329)) (node (lf 1810641) (lf 1098989367538040865) (lf 1810641) (lf 1810641))) (node (node (lf 43433863553039) (lf 3490139) (lf 9076743924857162055706) (lf 43433863553039)) (node (lf 7583703057) (lf 8855211853688846254096) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 9372081013107238862932) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 9224065665972369047560) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671562887) (lf 918823943845543952) (lf 1098969576329019430) (lf 10671562887)) (node (lf 12416639129) (lf 7895918118056491204636) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 1157516373229092878) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702428837122097210) (lf 6051225687487578062860) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 846764701413228684) (lf 963862690173468712) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819292335) (lf 8043564129339985739806) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 891802890870751265) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 738668411462385678) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92918464454791) (lf 3391803) (lf 1098989367538040852) (lf 92918464454791)) (node (lf 11342749833) (lf 1144031964036055126) (lf 11342749833) (lf 11342749833)) (node (lf 129207314768011) (lf 8043618181331607306286) (lf 129207314768011) (lf 129207314768011)) (node (lf 195720855257124) (lf 137449758998636) (lf 195720855257124) (lf 195720855257124))) (node (node (lf 113811198828687) (lf 3285391) (lf 891802890870865956) (lf 113811198828687)) (node (lf 168229171806259) (lf 9372026932528314974224) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948497) (lf 725156514947497992) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 9076545756577952743432) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1253401) (lf 900809545872900120) (lf 1126010965704917042) (lf 1253401)) (node (lf 8254873651) (lf 6715425576528734748700) (lf 8254873651) (lf 8254873651)) (node (lf 8120901705) (lf 91270269943828) (lf 8120901705) (lf 8120901705)) (node (lf 9298289549712696230074) (lf 747674507313201164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 105014032031887) (lf 1080958479508570156) (lf 105014032031887) (lf 105014032031887)) (node (lf 401441) (lf 7822257243650597011486) (lf 401441) (lf 401441)) (node (lf 14832853149) (lf 1125990077601628196) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 1098956382189010958) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624369291) (lf 3424585) (lf 738675008532152346) (lf 13624369291)) (node (lf 59926403915789) (lf 6346382602065745772560) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432077) (lf 8043618185729653817398) (lf 14027432077) (lf 14027432077)) (node (lf 68727060930605) (lf 9076428662987640897544) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072140) (lf 3473785) (lf 9076707901557701165092) (lf 82209907429036952849072140)) (node (lf 134153036562613) (lf 6862900447727854010392) (lf 134153036562613) (lf 134153036562613)) (node (lf 1089990970954113170) (lf 1157559253780561928) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204444672243) (lf 9002920909869565952008) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1270064574955225115) (lf 900809546141335580) (lf 9076743949046417866822) (lf 1270064574955225115)) (node (lf 4094074925) (lf 9371783744745506291740) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 738678859909857306) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609204125884) (lf 9224263826554996965388) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1351843) (lf 927840490224205876) (lf 1351843) (lf 1351843)) (node (lf 2105521) (lf 9298140884738121613342) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 1157562554328760358) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 1098956382189486094) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3424553) (lf 945846087204503572) (lf 1204363)) (node (lf 161631296618535) (lf 1080966176089964602) (lf 161631296618535) (lf 161631296618535)) (node (lf 117661570228358) (lf 7600869300864496861228) (lf 117661570228358) (lf 117661570228358)) (node (lf 1056861) (lf 108858899480609) (lf 1056861) (lf 1056861))) (node (node (lf 95118293082253) (lf 3277139) (lf 7748524308352129875994) (lf 95118293082253)) (node (lf 12819226767) (lf 8855148803294062952464) (lf 12819226767) (lf 12819226767)) (node (lf 14966972619) (lf 9298239979323086733370) (lf 14966972619) (lf 14966972619)) (node (lf 139654084542638) (lf 74774038609928) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 46731190542357) (lf 3506559) (lf 7748524314949199642662) (lf 46731190542357)) (node (lf 3825655861) (lf 9371864807339775852568) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470535) (lf 1157540562351046668) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130777) (lf 9224011624975863758860) (lf 16712130777) (lf 16712130777))) (node (node (lf 1286173) (lf 981874339568369694) (lf 1126034055449444460) (lf 1286173)) (node (lf 4228341791) (lf 6641602572536254922782) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 1157560354500165658) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105593) (lf 693632411296284686) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 7248166932) (lf 13355835527)) (node (lf 10920724719606218145828) (lf 1080977171206242382) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646729) (lf 8043699245025388494892) (lf 1646729) (lf 1646729)) (node (lf 2105561) (lf 115455969345569) (lf 2105561) (lf 2105561))) (node (node (lf 87420906365067) (lf 3408225) (lf 1125984577426128922) (lf 87420906365067)) (node (lf 16174686383) (lf 7600842263873569800208) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 9298276023513268551766) (lf 7583965257) (lf 7583965257)) (node (lf 8389599349) (lf 7453223270889304653832) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429905049) (lf 981874338628845584) (lf 9224471006431507546150) (lf 14429905049)) (node (lf 16711622837) (lf 9297870667660967264284) (lf 16711622837) (lf 16711622837)) (node (lf 14967038151) (lf 909815644944941070) (lf 14967038151) (lf 14967038151)) (node (lf 140204713140443) (lf 693631315676971020) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 990895282853224588) (lf 1134999476013858856) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325167) (lf 7379508364282998194206) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 909817289648668705) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 747675606824828942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261177481) (lf 3375425) (lf 1108000964973576212) (lf 110512261177481)) (node (lf 3959808045) (lf 1135039058432458864) (lf 3959808045) (lf 3959808045)) (node (lf 1053962173263995018) (lf 9298077843139431333934) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16711753897) (lf 1157562559697469558) (lf 16711753897) (lf 16711753897))) (node (node (lf 7600842271574581174410) (lf 3482023) (lf 1098968476816916516) (lf 7600842271574581174410)) (node (lf 33538661834789) (lf 6420169582758764707864) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157846528083) (lf 88519813005320) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982863540) (lf 945830694041829384) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330573028833030774792) (lf 981874339165716504) (lf 134148204101682) (lf 10330573028833030774792)) (node (lf 138001394393243) (lf 8043591149838238384156) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 108862456250388) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366109) (lf 9002758782482003574796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14966841503) (lf 810743601377476654) (lf 14966841503) (lf 14966841503)) (node (lf 1564857) (lf 9150422816960100646942) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 891803996489564198) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 891790798793261070) (lf 3277077) (lf 3277077)))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 747682203894595610) (lf 24740957921293)) (node (lf 846773498580074636) (lf 7526974222785304559632) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 9372026953419035902006) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315497005) (lf 6051171642093026263048) (lf 7315497005) (lf 7315497005))) (node (node (lf 97316511015049) (lf 3219847) (lf 9076743930354720194596) (lf 97316511015049)) (node (lf 1499191) (lf 8043492068447412797464) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 88520081440780) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775308983) (lf 9002956938666584981512) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008792731) (lf 963859940924637212) (lf 1126008766681940038) (lf 102815008792731)) (node (lf 8389107757) (lf 9371864809538799108124) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195859) (lf 88521021210650) (lf 67626341195859) (lf 67626341195859)) (node (lf 14093889002893577273406) (lf 9076743917160580661260) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 3020234789) (lf 1080962877555081268) (lf 3020234789) (lf 3020234789)) (node (lf 14228750536) (lf 9372026940224896368670) (lf 14228750536) (lf 14228750536)) (node (lf 14967070927) (lf 111061479538738) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 9224470993237368012814) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 872488965) (lf 3162411) (lf 1125990074983677972) (lf 872488965)) (node (lf 96218610196615) (lf 954873083104755784) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477229061658451976) (lf 8855247897879028072492) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 663585) (lf 1107994370789785670) (lf 663585) (lf 663585))) (node (node (lf 774704907479523466) (lf 3424597) (lf 9224263834251578359834) (lf 774704907479523466)) (node (lf 3288719401) (lf 6641602564839673528336) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 9298113888429124780108) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161132188794928) (lf 6051225685288554807304) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 46732801187861) (lf 734173610343907344) (lf 7748542329347709157414) (lf 46732801187861)) (node (lf 3825639465) (lf 6198817663272125448220) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856315822150) (lf 88520215658510) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 16711884985) (lf 76969169551372) (lf 16711884985) (lf 16711884985))) (node (node (lf 33537051025421) (lf 774711505823563816) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341879) (lf 7600833264370896437278) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 1157562553523453978) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 9002704740385986658318) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3277107) (lf 909835981346619412) (lf 1122313)) (node (lf 92919941079177) (lf 981901277938794580) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033081294923) (lf 9298086849239174463532) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 1098993768604794962) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113809185431687) (lf 3514795) (lf 747687701452734500) (lf 113809185431687)) (node (lf 11879653521) (lf 8043618164838932889616) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 9372063014101892137072) (lf 14027448521) (lf 14027448521)) (node (lf 8389566549) (lf 9076536749378697986056) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429905055) (lf 734172511369134104) (lf 108858899480626) (lf 14429905055)) (node (lf 9150418326558640242840) (lf 6641602571436743295004) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 141296774512654) (lf 1777753) (lf 1777753)) (node (lf 139105067032763) (lf 738667308058443788) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 52231030431771) (lf 819749701120606252) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 8043591150937750011934) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 945846090358997028) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 747675610717143054) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900812294115631238) (lf 3506497) (lf 137447141638164) (lf 900812294115631238)) (node (lf 19998916654) (lf 1144052854756982908) (lf 19998916654) (lf 19998916654)) (node (lf 12249124504285802504266) (lf 9372080992216517935150) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16644636840) (lf 6051162634893771505672) (lf 16644636840) (lf 16644636840))) (node (node (lf 9346855575561) (lf 3252619) (lf 7748524313849688014884) (lf 9346855575561)) (node (lf 64324987412501) (lf 7526974227183351070744) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953392339) (lf 747686057956655112) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 1125974681821003784) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 1144003925751349272) (lf 1126034055449444402) (lf 14564139161)) (node (lf 1126004373065261210) (lf 7379535384781250838556) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 111061479538708) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 945832893065084940) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270367) (lf 981880387217866798) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 9371864810638310735902) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 945847192018108454) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 7748542316153569624078) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42333143932933) (lf 3293515) (lf 747682207786909722) (lf 42333143932933)) (node (lf 103365704188044) (lf 9297861653864642740240) (lf 103365704188044) (lf 103365704188044)) (node (lf 12322848423588720623686) (lf 8855355991966666555450) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16175161551) (lf 7748272096877392019464) (lf 16175161551) (lf 16175161551))) (node (node (lf 114908697043081) (lf 3375485) (lf 1125990074984267812) (lf 114908697043081)) (node (lf 65424633258023) (lf 9371657641756916432920) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262711230484) (lf 1157509776025010188) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1117028513516011702) (lf 1107960283043561480) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102814874558603) (lf 1134996726765027356) (lf 9002956974950468698186) (lf 102814874558603)) (node (lf 12685107357) (lf 9150566931048665137180) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 891797397272313882) (lf 67626072694859) (lf 67626072694859)) (node (lf 17114816703) (lf 9076897039547911536652) (lf 17114816703) (lf 17114816703))) (node (node (lf 3020201989) (lf 837769597188259894) (lf 3020201989) (lf 3020201989)) (node (lf 1736908) (lf 8855211866882985787432) (lf 1736908) (lf 1736908)) (node (lf 17114587351) (lf 17247862834) (lf 17114587351) (lf 17114587351)) (node (lf 3473695) (lf 84665750994964) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 2483134469) (lf 3309867) (lf 945847186716147732) (lf 2483134469)) (node (lf 819750800901554310) (lf 1117002669690388552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512009) (lf 7379535393577343860780) (lf 13490512009) (lf 13490512009)) (node (lf 1827025) (lf 945866977925742625) (lf 1827025) (lf 1827025))) (node (node (lf 918828892453732493) (lf 3473751) (lf 9076707896060143026202) (lf 918828892453732493)) (node (lf 3288702993) (lf 7600833256674315042832) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 9372081008709192351820) (lf 1712209) (lf 1712209)) (node (lf 1974449) (lf 7748326140072920563720) (lf 1974449) (lf 1974449))) (node (node (lf 10182981059645553156100) (lf 810737552788455440) (lf 945847188461338662) (lf 10182981059645553156100)) (node (lf 8120639529) (lf 6862900449926877265948) (lf 8120639529) (lf 8120639529)) (node (lf 16577667287) (lf 738668406630522894) (lf 16577667287) (lf 16577667287)) (node (lf 69827377979451) (lf 76973061865484) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736280076) (lf 900812295390167080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 9297933719155262193694) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 90163309215777) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 738668407570071566) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926016521) (lf 3424565) (lf 1107994367903711252) (lf 40134926016521)) (node (lf 11342766217) (lf 981902377450422358) (lf 11342766217) (lf 11342766217)) (node (lf 120410416455883) (lf 9298140892434703007788) (lf 120410416455883) (lf 120410416455883)) (node (lf 16242262178) (lf 1126015363751493665) (lf 16242262178) (lf 16242262178))) (node (node (lf 96217938911371) (lf 3178861) (lf 747687705345048612) (lf 96217938911371)) (node (lf 1378133375436881971) (lf 9371864802941729341456) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948557) (lf 88521021857818) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028083) (lf 7453232278088559411208) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 963870386419859602) (lf 783715955561054232) (lf 945866977925742642) (lf 963870386419859602)) (node (lf 67624193450035) (lf 9371720694350722990108) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401625) (lf 1157562552718147598) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501134042) (lf 738667311950757900) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10551960982613844549646) (lf 927836092177694764) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 499745) (lf 9297978755151535980574) (lf 499745) (lf 499745)) (node (lf 8389369885) (lf 1098968479837356068) (lf 8389369885) (lf 8389369885)) (node (lf 3293455) (lf 891790796242960398) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10403029131) (lf 3227975) (lf 738675004639838234) (lf 10403029131)) (node (lf 3020201997) (lf 6420151563962208682000) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 8043618184630142189620) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250187) (lf 7453115184498247565320) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175837705) (lf 3375481) (lf 9224263839749136498724) (lf 26939175837705)) (node (lf 134702591025317) (lf 6198817661073102192664) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089990970954121427) (lf 909815644542287880) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69826975031351) (lf 9002902895471056437256) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50029859676187) (lf 783715955829489692) (lf 9002920943954426413126) (lf 50029859676187)) (node (lf 1548349) (lf 8043618171436002656284) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 17247862804) (lf 16711884953) (lf 16711884953)) (node (lf 139104664395965) (lf 1125976880844259340) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319071) (lf 819754099167117364) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 8043735266125826129950) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 1098969579348983846) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 9224281842053018107918) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9887797121270329483268) (lf 3490125) (lf 891797393312727066) (lf 9887797121270329483268)) (node (lf 3288719375) (lf 6420178585559972954128) (lf 3288719375) (lf 3288719375)) (node (lf 14027448523) (lf 8043735281518988918842) (lf 14027448523) (lf 14027448523)) (node (lf 16174932143) (lf 9224011622776840503304) (lf 16174932143) (lf 16174932143))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 891803990382493734) (lf 7674638256168252850316)) (node (lf 135802102669479) (lf 7600842268271616311320) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206611) (lf 747686058225090572) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393817) (lf 5682236762817187397644) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120407194820747) (lf 783715955963707422) (lf 1107996566927278154) (lf 120407194820747)) (node (lf 16980091061) (lf 9372080982320913285148) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961242) (lf 909811795781828634) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099733975230) (lf 891790796242714638) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 810742502202319010) (lf 981884785264377910) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 179225630408775) (lf 9372026945722454507560) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587295) (lf 137447141163041) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 84669643309076) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 1138823) (lf 3309863) (lf 90163309215764) (lf 1138823)) (node (lf 30239724216359) (lf 954865386523361338) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583378350214) (lf 6862999537914772619308) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 778273) (lf 1157536168196784198) (lf 778273) (lf 778273))) (node (node (lf 95118293049483) (lf 3539279) (lf 1107970178647736346) (lf 95118293049483)) (node (lf 11879702671) (lf 7822131135164449013776) (lf 11879702671) (lf 11879702671)) (node (lf 122609439695047) (lf 9150566947541339553850) (lf 122609439695047) (lf 122609439695047)) (node (lf 139654084772046) (lf 891787497707831304) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 14161240211) (lf 3408255) (lf 1107976775717503014) (lf 14161240211)) (node (lf 16577388711) (lf 7379517368183718068248) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 909815644810723340) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125068344) (lf 7453124193896525578252) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8043618172539944263818) (lf 918823944785068062) (lf 1108000964973789266) (lf 8043618172539944263818)) (node (lf 1564735) (lf 7895963155152276619294) (lf 1564735) (lf 1564735)) (node (lf 138003542139035) (lf 141297579819034) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056881) (lf 1125977980355641358) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13355786375) (lf 3506477) (lf 108856349179924) (lf 13355786375)) (node (lf 26940786663433) (lf 1144026466477916236) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 8043681230626878980140) (lf 14027399305) (lf 14027399305)) (node (lf 2105565) (lf 1098989370558283850) (lf 2105565) (lf 2105565))) (node (node (lf 43433863667727) (lf 3539291) (lf 9224317877447106904090) (lf 43433863667727)) (node (lf 11879702701) (lf 9150359758868735950864) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 9298140915524447191126) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 6125057697579801018376) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282224793) (lf 927831143100301328) (lf 1107976775717978150) (lf 12282224793)) (node (lf 16711622839) (lf 8043492070646436053020) (lf 16711622839) (lf 16711622839)) (node (lf 14430134471) (lf 88520215904270) (lf 14430134471) (lf 14430134471)) (node (lf 1702429936633724986) (lf 6125012663782550487052) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 990879889489084556) (lf 981877088682983464) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819292319) (lf 9150368773764572102686) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 891802896977936420) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 9002749776382260445198) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110510650499207) (lf 3506491) (lf 1107996566926999572) (lf 110510650499207)) (node (lf 11879653513) (lf 1117012565295038554) (lf 11879653513) (lf 11879653513)) (node (lf 1053962173398221003) (lf 8855274920576303972398) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16712081609) (lf 141304022384748) (lf 16712081609) (lf 16712081609))) (node (node (lf 6420178585566483398790) (lf 3408241) (lf 909817289648783396) (lf 6420178585566483398790)) (node (lf 1482805) (lf 9372080975723843518480) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 630578723279699976) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641074869) (lf 9224119709167897591816) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 31337759285257) (lf 927831143637172248) (lf 115455969345586) (lf 31337759285257)) (node (lf 67623924949019) (lf 6862999529118679597084) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973286937) (lf 141298384551956) (lf 5973286937) (lf 5973286937)) (node (lf 9372076526007534436538) (lf 7305658327697637818380) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 122606218076303) (lf 1116987276527599660) (lf 122606218076303) (lf 122606218076303)) (node (lf 1056817) (lf 7896044219945569435678) (lf 1056817) (lf 1056817)) (node (lf 14832804045) (lf 1157562554194542628) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 1107963581577969678) (lf 3490065) (lf 3490065)))) (node (node (node (lf 909811796654784651) (lf 3457353) (lf 9002749782979330211866) (lf 909811796654784651)) (node (lf 90673421238059478307602444) (lf 6420169578360718196752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832738445) (lf 9371864823832450269238) (lf 14832738445) (lf 14832738445)) (node (lf 62129722466349) (lf 9224002615577585745928) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072136) (lf 3506553) (lf 9224281854147646013476) (lf 82209907429036952849072136)) (node (lf 134152768102564) (lf 7526983234382605828120) (lf 134152768102564) (lf 134152768102564)) (node (lf 1744981) (lf 1107974028146950152) (lf 1744981) (lf 1744981)) (node (lf 136905775538391) (lf 9076707886164538376200) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1270064576834273307) (lf 918823944650850332) (lf 9224317901636362715206) (lf 1270064576834273307)) (node (lf 4094074909) (lf 8043681221830785957916) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 1157515274522755098) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 909804097791148044) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 954862087988478004) (lf 1368227) (lf 1368227)) (node (lf 2105505) (lf 9371927861033094037534) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 108862456250418) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 1107963581578444814) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3457321) (lf 90167201529876) (lf 1335435)) (node (lf 161631833489447) (lf 1116994973108994106) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646665) (lf 7822230229749414133804) (lf 1646665) (lf 1646665)) (node (lf 761889) (lf 108862456561734) (lf 761889) (lf 761889))) (node (node (lf 112710479126669) (lf 3293523) (lf 891797395863027738) (lf 112710479126669)) (node (lf 855780697969049742) (lf 9150296708473952649232) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439694991) (lf 9372026955618059157562) (lf 122609439694991) (lf 122609439694991)) (node (lf 139653681889454) (lf 1098953083653881864) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 46732801155093) (lf 3539327) (lf 891803992932794406) (lf 46732801155093)) (node (lf 3825655849) (lf 8043744270026546003992) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 141296640294924) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114393) (lf 693631310173995020) (lf 16712114393) (lf 16712114393))) (node (node (lf 15944730714125) (lf 1080953531370700830) (lf 1126035154961088620) (lf 15944730714125)) (node (lf 8523341883) (lf 6862963501421172195358) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356811) (lf 1125984577425514522) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 7305604285601620901902) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1368199) (lf 3162419) (lf 134148203626516) (lf 1368199)) (node (lf 10920724719606218145800) (lf 1117005968225271886) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399305) (lf 9371864818334892130348) (lf 14027399305) (lf 14027399305)) (node (lf 1777825) (lf 115459526328402) (lf 1777825) (lf 1777825))) (node (node (lf 96216999387275) (lf 3440993) (lf 9076897047244492931098) (lf 96216999387275)) (node (lf 11879686313) (lf 7379517363785671557136) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 9298239996915272777818) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 7748371176069194350600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282224787) (lf 1080953530431176720) (lf 9224480013630762303526) (lf 12282224787)) (node (lf 12416524441) (lf 9371657643955939688476) (lf 12416524441) (lf 12416524441)) (node (lf 16577716439) (lf 1157536164438687758) (lf 16577716439) (lf 16577716439)) (node (lf 140204713140411) (lf 9076491715581447454732) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1302559) (lf 1144006675268616232) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 7600869293167915466782) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 1157536165915082788) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 7305658328797149446158) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261243017) (lf 3408193) (lf 1126015363751493652) (lf 110512261243017)) (node (lf 163831125229612) (lf 1144046257687216240) (lf 163831125229612) (lf 163831125229612)) (node (lf 1053962173398212746) (lf 9371864819434403758126) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16644964552) (lf 5239505895649074839560) (lf 16644964552) (lf 16644964552))) (node (node (lf 7600842271574581174406) (lf 3506545) (lf 1107975676205875236) (lf 7600842271574581174406)) (node (lf 33538661834773) (lf 6641530511643681980440) (lf 33538661834773) (lf 33538661834773)) (node (lf 185823237144659) (lf 74775447896072) (lf 185823237144659) (lf 185823237144659)) (node (lf 1117027414004367540) (lf 74774038855688) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 84628054252200188107194376) (lf 1080953530968047640) (lf 135247849947186) (lf 84628054252200188107194376)) (node (lf 138001528610971) (lf 9371756723147742019612) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 108860308766740) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 9224119711366920847372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122608365592719) (lf 837765199141748782) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564849) (lf 9297996769550045495326) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 909818389160312865) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 9002902898769591320590) (lf 3293461) (lf 3293461)))) (node (node (node (lf 42333143965709) (lf 3195211) (lf 7305658335394219212826) (lf 42333143965709)) (node (lf 103365905588388) (lf 7600761199080276983824) (lf 103365905588388) (lf 103365905588388)) (node (lf 44535523139599) (lf 9372062982216054931510) (lf 44535523139599) (lf 44535523139599)) (node (lf 68726792233005) (lf 6124958618387998687240) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059465) (lf 3244411) (lf 9224317882944665042980) (lf 114908697059465)) (node (lf 31339772796967) (lf 8855148807692109463576) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711230546) (lf 76974471151628) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204310192311) (lf 9076743914961557405704) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407194837147) (lf 981874339434151964) (lf 9076897071433748742214) (lf 120407194837147)) (node (lf 8389107741) (lf 8043708243428550230044) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195851) (lf 84671052791834) (lf 67626341195851) (lf 67626341195851)) (node (lf 14093889002893308837950) (lf 1098955282677858316) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 3557105701) (lf 1116991674574110772) (lf 3557105701) (lf 3557105701)) (node (lf 14228750536) (lf 9298275992726942973982) (lf 14228750536) (lf 14228750536)) (node (lf 17114587355) (lf 141300800766002) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 9224480000436622770190) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1409359877) (lf 3195179) (lf 91262820859924) (lf 1409359877)) (node (lf 819750800968704162) (lf 963880282359513160) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 14027399367) (lf 9150395803058917769260) (lf 14027399367) (lf 14027399367)) (node (lf 106390194915959185433296928) (lf 1157560357452955718) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918820095555379338) (lf 3473749) (lf 7748542322750639390746) (lf 918820095555379338)) (node (lf 3288719377) (lf 6862963493724590800912) (lf 3288719377) (lf 3288719377)) (node (lf 13893165199) (lf 9371927886321861476428) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200477232) (lf 693629112761401352) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 46732801122309) (lf 756694357259911184) (lf 909818391442309158) (lf 46732801122309)) (node (lf 3825639449) (lf 6346391615862070296604) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 141296773791758) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 891789696731086860) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537050976269) (lf 810740302842593320) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228243487) (lf 7895981169550786134046) (lf 4228243487) (lf 4228243487)) (node (lf 120410684874907) (lf 747687700647411745) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 9076491716680959082510) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13745036271621) (lf 3309875) (lf 945864778902454292) (lf 13745036271621)) (node (lf 11342766245) (lf 1117009266760155220) (lf 11342766245) (lf 11342766245)) (node (lf 181424653697099) (lf 9371873825534146887724) (lf 181424653697099) (lf 181424653697099)) (node (lf 1990891) (lf 1157559258746617938) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3539297) (lf 7305658340891777351716) (lf 96217938927759)) (node (lf 16174686377) (lf 9297996761853464100880) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 9372081028500401651824) (lf 16174948559) (lf 16174948559)) (node (lf 8389566517) (lf 9224110701968642834440) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429905031) (lf 734173610880778264) (lf 1098987168514752562) (lf 14429905031)) (node (lf 1531963) (lf 6862963500321660567580) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 1098966829294845966) (lf 5973401685) (lf 5973401685)) (node (lf 140204578791643) (lf 7305649320498383061004) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10551960966121102983182) (lf 837764099630121004) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 516129) (lf 8855247890182446678046) (lf 516129) (lf 516129)) (node (lf 6241820701) (lf 1157540563961659428) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 9002758783581515202574) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900812294652502150) (lf 3522881) (lf 1108019656671526932) (lf 900812294652502150)) (node (lf 1417261) (lf 5756068777307456864272) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458444) (lf 7822239241346715402292) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136355549610152) (lf 6124949611188743929864) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 26939175854093) (lf 3277175) (lf 891802893421166628) (lf 26939175854093)) (node (lf 64324987297813) (lf 7600761203478323494936) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605361361107) (lf 1157516372826439688) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827109511255) (lf 7453376393276635529224) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 972878685320454280) (lf 734173611149213724) (lf 1126035154961088562) (lf 972878685320454280)) (node (lf 1126004373065261210) (lf 7527109337371195686940) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 115459526115348) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245789) (lf 76973062111244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270365) (lf 1116988376039227438) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 8043708244528061857822) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 1157540564095877158) (lf 6376087639) (lf 6376087639)) (node (lf 3473689) (lf 909805197302775822) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42334217805837) (lf 3342667) (lf 9002758790178584969242) (lf 42334217805837)) (node (lf 846773498580074636) (lf 9371648630159615164432) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322848423588720623630) (lf 9298077849736501100602) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16175161519) (lf 639585921125171208) (lf 16175161519) (lf 16175161519))) (node (node (lf 114910844559501) (lf 3391869) (lf 9076897052742051069988) (lf 114910844559501)) (node (lf 11437512784544570728498) (lf 6641602569237720039448) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14564368595) (lf 738667307118895116) (lf 14564368595) (lf 14564368595)) (node (lf 1144050661371592886) (lf 9224470989938833129480) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407060603019) (lf 1144003926019784732) (lf 9076743951245441122378) (lf 120407060603019)) (node (lf 16980091067) (lf 9298140883638609985564) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 1157533966220705818) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783967) (lf 738668406630416398) (lf 17114783967) (lf 17114783967))) (node (node (lf 3557072901) (lf 900819991971561526) (lf 3557072901) (lf 3557072901)) (node (lf 1630279) (lf 7379517376979811090472) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 134151224066098) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 891797393312530452) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 2483200005) (lf 3326251) (lf 91266713174036) (lf 2483200005)) (node (lf 1384489) (lf 1135017068199903304) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 7527109346167288709164) (lf 14027399367) (lf 14027399367)) (node (lf 2105567) (lf 945866983227408458) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 3539287) (lf 9224281848650087874586) (lf 1171471)) (node (lf 7583703085) (lf 7822194185559232315408) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 9372026966613175435342) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 693629116653715464) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671562899) (lf 819744752043212816) (lf 9002956955159259398182) (lf 10671562899)) (node (lf 8120639513) (lf 7379409283991684235292) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 738678859104550926) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727731871803) (lf 1098955282677137420) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85837127663781805736230924) (lf 918826693899681832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 6641611579735509680158) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 90170758414372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 7305649321597894688782) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 1126008766681628692) (lf 40134926082057)) (node (lf 11879653541) (lf 1080981569252753494) (lf 11879653541) (lf 11879653541)) (node (lf 113813212455051) (lf 9150666019036560490540) (lf 113813212455051) (lf 113813212455051)) (node (lf 958573) (lf 1157562557281550418) (lf 958573) (lf 958573))) (node (node (lf 113810124955787) (lf 3244397) (lf 9002758795676143108132) (lf 113810124955787)) (node (lf 1378133375436881971) (lf 8043708236831480463376) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432081) (lf 91270270689318) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 7748380183268449107976) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870386017157254) (lf 810737553325326360) (lf 111057922768946) (lf 963870386017157254)) (node (lf 4228341787) (lf 6862972507520915324956) (lf 4228341787) (lf 4228341787)) (node (lf 5973385289) (lf 88521021014036) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134010) (lf 9002749775282748817420) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10671579279) (lf 954857689941966892) (lf 10671579279) (lf 10671579279)) (node (lf 466993) (lf 7379535385880762466334) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 1157559255659610148) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 909805195020877838) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13624254603) (lf 3260743) (lf 7305649328194964455450) (lf 13624254603)) (node (lf 7315234853) (lf 6862873421732043227152) (lf 7315234853) (lf 7315234853)) (node (lf 14832738507) (lf 9371864822732938641460) (lf 14832738507) (lf 14832738507)) (node (lf 8389533805) (lf 7748263089678137262088) (lf 8389533805) (lf 8389533805))) (node (node (lf 44531361882121) (lf 3408249) (lf 7748542328248197529636) (lf 44531361882121)) (node (lf 134702859460773) (lf 6346391613663047041048) (lf 134702859460773) (lf 134702859460773)) (node (lf 981902380739747986) (lf 945844441561317384) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1684415537923153974) (lf 9076689871766028861448) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 50031738724379) (lf 810737553593761820) (lf 9076707920249398837318) (lf 50031738724379)) (node (lf 4094124085) (lf 8855274910680699322396) (lf 4094124085) (lf 4094124085)) (node (lf 9150562459341049888920) (lf 141303619682324) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153060609606975708) (lf 7453376395475658784780) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319069) (lf 837768497676632116) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 8043744273325080887326) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 1157559255793827878) (lf 6376054863) (lf 6376054863)) (node (lf 3277083) (lf 945833994321805326) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9887797121271134789636) (lf 3359055) (lf 909811792090644506) (lf 9887797121271134789636)) (node (lf 4228243495) (lf 6641539514444890226704) (lf 4228243495) (lf 4228243495)) (node (lf 114912858300559) (lf 8043744288718243676218) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114685647) (lf 693629111150739464) (lf 17114685647) (lf 17114685647))) (node (node (lf 7674638256168252850312) (lf 3506557) (lf 909818389160411174) (lf 7674638256168252850312)) (node (lf 16577405111) (lf 6715425574329711493144) (lf 16577405111) (lf 16577405111)) (node (lf 16443416787) (lf 1157516373094875148) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393785) (lf 6051171644292049518604) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 120409073901723) (lf 810737553727979550) (lf 1126010965705195594) (lf 120409073901723)) (node (lf 12684992669) (lf 6420223629252828135454) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 1157536165243994138) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 945833992576466958) (lf 2105473) (lf 2105473))) (node (node (lf 94569275629730) (lf 1144014371850010678) (lf 94569275629730) (lf 94569275629730)) (node (lf 179226167279687) (lf 9372080988917983051816) (lf 179226167279687) (lf 179226167279687)) (node (lf 778333) (lf 137449758998578) (lf 778333) (lf 778333)) (node (lf 3162407) (lf 1098962979258581012) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1204359) (lf 3326247) (lf 891802890870751252) (lf 1204359)) (node (lf 1324087980348211239) (lf 963872585778118714) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 113263121064070) (lf 7379508371979579588652) (lf 113263121064070) (lf 113263121064070)) (node (lf 761945) (lf 945864784204152902) (lf 761945) (lf 761945))) (node (node (lf 112710479093899) (lf 3195219) (lf 1125984577425653786) (lf 112710479093899)) (node (lf 12819226791) (lf 7895918111459421437968) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 9298140900131284402234) (lf 13893198023) (lf 13893198023)) (node (lf 139654084772014) (lf 909801896485748744) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 15944596496389) (lf 3441023) (lf 1125991174495420454) (lf 15944596496389)) (node (lf 1107989974287311014) (lf 9371765728147973521432) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106587207) (lf 945832893064945676) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130805) (lf 639588120148426764) (lf 16712130805) (lf 16712130805))) (node (node (lf 8043618171440365453450) (lf 927831144039825438) (lf 1126015363751706706) (lf 8043618171440365453450)) (node (lf 4228341815) (lf 8043537107742221467678) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 1098966830100152346) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 6051225688587089690638) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1171591) (lf 3522861) (lf 111055640870932) (lf 1171591)) (node (lf 31338833174537) (lf 963883580894396494) (lf 31338833174537) (lf 31338833174537)) (node (lf 1777865) (lf 8855337969871575646252) (lf 1777865) (lf 1777865)) (node (lf 1810593) (lf 1157560357721391178) (lf 1810593) (lf 1810593))) (node (node (lf 1216014783430656015) (lf 3318163) (lf 1098962979259252762) (lf 1216014783430656015)) (node (lf 11879702697) (lf 9297933711458680799248) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 9371927891819419615318) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 738665109035188232) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429708441) (lf 954852740864573456) (lf 1125991174495895590) (lf 14429708441)) (node (lf 12416622761) (lf 8855148809891132719132) (lf 12416622761) (lf 12416622761)) (node (lf 16577650899) (lf 891801246435426318) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140467) (lf 693631311784656908) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 990895282853224602) (lf 1080956280485314600) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325175) (lf 9297942726354516951070) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 891802894830452772) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 9076536752677232869390) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92919001391241) (lf 3522875) (lf 115455969345556) (lf 92919001391241)) (node (lf 12416524425) (lf 1135026963804553306) (lf 12416524425) (lf 12416524425)) (node (lf 981897982156300426) (lf 9297996778346138517550) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712081577) (lf 1108019659557224564) (lf 16712081577) (lf 16712081577))) (node (node (lf 7600770206283894702214) (lf 3441009) (lf 945846087204618276) (lf 7600770206283894702214)) (node (lf 31339638579237) (lf 5829873772398985314328) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 1157502079175065608) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 891787497708077064) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 48929945329673) (lf 954852741401444376) (lf 1098993765584617522) (lf 48929945329673)) (node (lf 8254873627) (lf 7379508363183486566428) (lf 8254873627) (lf 8254873627)) (node (lf 8120901657) (lf 10804936724) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 7748380185467472363532) (lf 2072701) (lf 2072701))) (node (node (lf 12819095695) (lf 1135001675037114412) (lf 12819095695) (lf 12819095695)) (node (lf 96718788214909369626001440) (lf 8043618172535514284062) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 91270270042150) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 1125977980355887118) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1155085) (lf 3490121) (lf 9076536759274302636058) (lf 1155085)) (node (lf 97318390243469) (lf 6641530507245635469328) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 9371900852629469298742) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389501005) (lf 639585915219591176) (lf 8389501005) (lf 8389501005))) (node (node (lf 82209907429036952849055752) (lf 3539321) (lf 945846088949710884) (lf 82209907429036952849055752)) (node (lf 134153036538020) (lf 7600770210677578252312) (lf 134153036538020) (lf 134153036538020)) (node (lf 48933972369429) (lf 1125988426656464904) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204444672215) (lf 9224281838754483224584) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1270064576834289691) (lf 927831143905607708) (lf 1098987168515063878) (lf 1270064576834289691)) (node (lf 8389107765) (lf 7822338307344378200092) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 747686059164614682) (lf 67626206978075) (lf 67626206978075)) (node (lf 14093889002893577470014) (lf 945832894810177548) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1351717) (lf 963869287243235380) (lf 1351717) (lf 1351717)) (node (lf 9445588753034933305504) (lf 9150666011339979096094) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 141300532297778) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 1125977980356362254) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335443) (lf 3506473) (lf 1098968476816801812) (lf 1335443)) (node (lf 161631833538599) (lf 1135009371618508858) (lf 161631833538599) (lf 161631833538599)) (node (lf 48933166964745) (lf 7896017206044386557996) (lf 48933166964745) (lf 48933166964745)) (node (lf 1056857) (lf 141300532609094) (lf 1056857) (lf 1056857))) (node (node (lf 112711552868493) (lf 3342675) (lf 9002902905366661087258) (lf 112711552868493)) (node (lf 1450033) (lf 9297870661063897497616) (lf 1450033) (lf 1450033)) (node (lf 13893197967) (lf 9372026963314640552008) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 1107960283042840584) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465157) (lf 734170311808974864) (lf 9002902911963730853926) (lf 29139004465157)) (node (lf 3825655833) (lf 9372026936926361485336) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907527) (lf 1098966829160628236) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712114361) (lf 738667307118788620) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537051025429) (lf 1134996726899245086) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309039) (lf 7379472335485979164702) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 1125988427864424474) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 7453178238191565750286) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3195187) (lf 135247849472020) (lf 1630343)) (node (lf 10920724719606218129416) (lf 1135020366734786638) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270217) (lf 8043708252224643252268) (lf 14564270217) (lf 14564270217)) (node (lf 2105553) (lf 141301337915474) (lf 2105553) (lf 2105553))) (node (node (lf 113809185431691) (lf 3473761) (lf 9224470999834437779482) (lf 113809185431691)) (node (lf 11879686289) (lf 9371765723749927010320) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 9372026973210245202010) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 738665112927502344) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429708435) (lf 1116982327450206224) (lf 909835981346619442) (lf 14429708435)) (node (lf 16711622825) (lf 6862945485923151052828) (lf 16711622825) (lf 16711622825)) (node (lf 16577650887) (lf 78072573599758) (lf 16577650887) (lf 16577650887)) (node (lf 139105067229403) (lf 9224065668171392303116) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 34636696870927) (lf 783720904101576748) (lf 34636696870927) (lf 34636696870927)) (node (lf 516157) (lf 7822230222052832739358) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 945846087204503585) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 7453232281387094294542) (lf 3178761) (lf 3178761)))) (node (node (node (lf 756688309946753158) (lf 3440961) (lf 134148204101652) (lf 756688309946753158)) (node (lf 19998818348) (lf 1135043456478969976) (lf 19998818348) (lf 19998818348)) (node (lf 1679437) (lf 8043744282121173909550) (lf 1679437) (lf 1679437)) (node (lf 16644964520) (lf 630578715964833800) (lf 16644964520) (lf 16644964520))) (node (node (lf 7600842271574514024582) (lf 3539313) (lf 1125990074983792676) (lf 7600842271574514024582)) (node (lf 29140480991253) (lf 6862891440528599253016) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505580115) (lf 141296371138568) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135041812513849524) (lf 1098953083654127624) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12416393353) (lf 1116982327987077144) (lf 137447141638194) (lf 12416393353)) (node (lf 104466222637210) (lf 6863008536317934354460) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384921) (lf 141300532297748) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 891789696731332620) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843104910) (lf 927837191689322542) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 9371783745845017919518) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 909818394999078950) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 9076689875064563744782) (lf 3375385) (lf 3375385)))) (node (node (node (lf 42334217707533) (lf 3244363) (lf 7453232287984164061210) (lf 42334217707533)) (node (lf 96768634421388) (lf 7822122127965194256400) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232104534087) (lf 9372080996614564446262) (lf 52232104534087) (lf 52232104534087)) (node (lf 13429788193594314162220) (lf 639585917232857096) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 114910844559503) (lf 3277179) (lf 1098968476817391652) (lf 114910844559503)) (node (lf 65424767508519) (lf 9150296712871999160344) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544200349672429731860) (lf 141296639574028) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144050661371822294) (lf 9224317867551502254088) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102814874558611) (lf 1080953531236483100) (lf 9224480031222948347974) (lf 102814874558611)) (node (lf 12685107381) (lf 9298113862040845713436) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 141297579343898) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114816759) (lf 1107962482066817036) (lf 17114816759) (lf 17114816759))) (node (node (lf 2751766533) (lf 1135006073083625524) (lf 2751766533) (lf 2751766533)) (node (lf 1671368) (lf 9372080983420424912926) (lf 1671368) (lf 1671368)) (node (lf 14967070879) (lf 141301337702450) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 738675003700232212) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 2483101701) (lf 3244331) (lf 891803990382395412) (lf 2483101701)) (node (lf 783718705347707014) (lf 981894680869027912) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 9371756731943835041836) (lf 14564270279) (lf 14564270279)) (node (lf 1827037) (lf 1126008769299300422) (lf 1827037) (lf 1827037))) (node (node (lf 918828891648401546) (lf 3359063) (lf 909811794372542490) (lf 918828891648401546)) (node (lf 7583703087) (lf 7379472327789397770256) (lf 7583703087) (lf 7583703087)) (node (lf 14966972559) (lf 9372026965513663807564) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161132188794928) (lf 7305604282303086018568) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10182981046451145187332) (lf 774708755769425936) (lf 9002920926362240368678) (lf 10182981046451145187332)) (node (lf 8120639541) (lf 6420178592157042720796) (lf 8120639541) (lf 8120639541)) (node (lf 14564384979) (lf 725164211931660302) (lf 14564384979) (lf 14564384979)) (node (lf 2056315) (lf 909804095509004300) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 819747502097350696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8523341871) (lf 8043555122140730982430) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 747687708901818404) (lf 138003407855771) (lf 138003407855771)) (node (lf 3260675) (lf 9224065669270903930894) (lf 3260675) (lf 3260675)))) (node (node (node (lf 22541666230281) (lf 3326259) (lf 108858899480596) (lf 22541666230281)) (node (lf 11879653543) (lf 1135023665269669972) (lf 11879653543) (lf 11879653543)) (node (lf 181425459003467) (lf 8855392013067104190508) (lf 181425459003467) (lf 181425459003467)) (node (lf 1925283) (lf 1108000967859552338) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 3424613) (lf 7453232293481722200100) (lf 113810124972175)) (node (lf 16174686353) (lf 9371783738148436525072) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 9372081032898448162936) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 747672308289945608) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 819742003801768070) (lf 756694357796782104) (lf 1107994367903711282) (lf 819742003801768070)) (node (lf 4094124083) (lf 7527046286976412385308) (lf 4094124083) (lf 4094124083)) (node (lf 5973401673) (lf 1107974028549603342) (lf 5973401673) (lf 5973401673)) (node (lf 138005018534075) (lf 7453223273088327909388) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10551960982613844549658) (lf 900814494413422636) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1056831) (lf 8043600158137004769310) (lf 1056831) (lf 1056831)) (node (lf 8389369933) (lf 90167201529889) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 9076545759876487626766) (lf 3211535) (lf 3211535)))) (node (node (node (lf 900812294652559497) (lf 3547567) (lf 1126034055449444372) (lf 900812294652559497)) (node (lf 3288702989) (lf 5829855753602429288464) (lf 3288702989) (lf 3288702989)) (node (lf 12249124504285802504204) (lf 9371765743541136310324) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2056427) (lf 630578717978099720) (lf 2056427) (lf 2056427))) (node (node (lf 44531361898509) (lf 3309943) (lf 9002902910864219226148) (lf 44531361898509)) (node (lf 93091568025198314593337380) (lf 7895909108658213191704) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410819158163) (lf 88519813251080) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827109511223) (lf 7748524298456525225992) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269787) (lf 756694358065217564) (lf 7748542346939895201862) (lf 1269787)) (node (lf 137451571470490) (lf 7600896313666168111132) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885001) (lf 115457378631700) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245757) (lf 1098955282677383180) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 1135002774548742190) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 9150512888952648220702) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 91266713174049) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 9002920913168100835342) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9887652997286160605188) (lf 3391821) (lf 9076545766473557393434) (lf 9887652997286160605188)) (node (lf 1433647) (lf 6198817656675055681552) (lf 1433647) (lf 1433647)) (node (lf 12322848423588720590862) (lf 9371864826031473524794) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114734799) (lf 9002650693891923230728) (lf 17114734799) (lf 17114734799))) (node (node (lf 114910844559497) (lf 3416479) (lf 9224471005331995918372) (lf 114910844559497)) (node (lf 11437512784544570728486) (lf 7527046284777389129752) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134704738771155) (lf 738678858970333196) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050111280234678) (lf 9224479997138087886856) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120409073885339) (lf 756694358199435294) (lf 9224317903835385970762) (lf 120409073885339)) (node (lf 12685058221) (lf 9371927859933582409756) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 909811792090505242) (lf 67626072694811) (lf 67626072694811)) (node (lf 17114783935) (lf 747675606019375118) (lf 17114783935) (lf 17114783935))) (node (node (lf 10773132750418941878276) (lf 927841589735833654) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 47834058006599) (lf 9371765736944066543656) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 141303619682354) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 909811792090447892) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 9597689991) (lf 3375405) (lf 1098969576328445972) (lf 9597689991)) (node (lf 26940786663461) (lf 1144024267454660680) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270279) (lf 8043618180232095678508) (lf 14564270279) (lf 14564270279)) (node (lf 1826977) (lf 1157540566511796298) (lf 1826977) (lf 1826977))) (node (node (lf 25840603766799) (lf 3359067) (lf 945840591391571994) (lf 25840603766799)) (node (lf 3288670225) (lf 7895981161854204739600) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 9372081009808703979598) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 9002704737087451774984) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282175635) (lf 837759150552727568) (lf 9076743931454231822374) (lf 12282175635)) (node (lf 12416639157) (lf 7600770212876601507868) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 1157515273717448718) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243499579) (lf 1107962482066096140) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 103914386186381) (lf 927833893154439208) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 6862972508620426952734) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 90168610930724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326211) (lf 7453223274187839537166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205152083120300036) (lf 3522871) (lf 945866977925742612) (lf 9740205152083120300036)) (node (lf 101716168319113) (lf 1117010366271782998) (lf 101716168319113) (lf 101716168319113)) (node (lf 129207314784459) (lf 9372026947921477763116) (lf 129207314784459) (lf 129207314784459)) (node (lf 892965) (lf 141303619682412) (lf 892965) (lf 892965))) (node (node (lf 113811198697611) (lf 3309933) (lf 9076545771971115532324) (lf 113811198697611)) (node (lf 168228903354419) (lf 9298086833846011674640) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948553) (lf 17247862817) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576181) (lf 747672312182259720) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386419859590) (lf 819744752580083736) (lf 1098989367538040882) (lf 963870386419859590)) (node (lf 8254906427) (lf 7600842270470639566876) (lf 8254906427) (lf 8254906427)) (node (lf 8120901717) (lf 84671052595220) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501002938) (lf 9076536751577721241612) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 12819095707) (lf 963864889196724268) (lf 12819095707) (lf 12819095707)) (node (lf 466977) (lf 7527109338470707314718) (lf 466977) (lf 466977)) (node (lf 14832853197) (lf 1107975676944629796) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 945833992576712718) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10403045515) (lf 3293511) (lf 7453223280784909303834) (lf 10403045515)) (node (lf 7315365933) (lf 7600743184681767469072) (lf 7315365933) (lf 7315365933)) (node (lf 13758980237) (lf 9372026952319524274228) (lf 13758980237) (lf 13758980237)) (node (lf 7584194637) (lf 630578721870413832) (lf 7584194637) (lf 7584194637))) (node (node (lf 82208726765350394861289480) (lf 3424633) (lf 909817291930681380) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 6420178589958019465240) (lf 103366442524836) (lf 103366442524836)) (node (lf 1089988771796639890) (lf 141296371859464) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1684412239320891446) (lf 9224263824355973709832) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50031738740763) (lf 819744752848519196) (lf 9224281872839343685702) (lf 50031738740763)) (node (lf 4094124061) (lf 9150422815860589019164) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 135250735710228) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 7748524300655548481548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319065) (lf 900818892459933748) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 8855419026968287068190) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 1157560355305472038) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 9002956941965119864846) (lf 3293467) (lf 3293467)))) (node (node (node (lf 86321394720907) (lf 3408207) (lf 945840589646479386) (lf 86321394720907)) (node (lf 3154436111) (lf 6862900443329807499280) (lf 3154436111) (lf 3154436111)) (node (lf 14027448519) (lf 9298122885732774887482) (lf 14027448519) (lf 14027448519)) (node (lf 17114685615) (lf 738665108095533064) (lf 17114685615) (lf 17114685615))) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 945847186716246054) (lf 7674638256168252833928)) (node (lf 12819292327) (lf 6862999526919656341528) (lf 12819292327) (lf 12819292327)) (node (lf 16443449557) (lf 88520081686540) (lf 16443449557) (lf 16443449557)) (node (lf 13872528070710259515480) (lf 6124958620587021942796) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 6862900449933387776138) (lf 819744752982736926) (lf 9076897073632771997770) (lf 6862900449933387776138)) (node (lf 16980091053) (lf 6862945487022662680606) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439179) (lf 945844442769276954) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056895) (lf 78072573493262) (lf 1056895) (lf 1056895))) (node (node (lf 98967322140834) (lf 900822190994817082) (lf 98967322140834) (lf 98967322140834)) (node (lf 179226167328839) (lf 6641611587432091074604) (lf 179226167328839) (lf 179226167328839)) (node (lf 778329) (lf 141304022384690) (lf 778329) (lf 778329)) (node (lf 3211559) (lf 1107970178647539732) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1335431) (lf 3408169) (lf 909817289648668692) (lf 1335431)) (node (lf 1324087980348211239) (lf 981886984287633466) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117661167575174) (lf 7527082324569524437036) (lf 117661167575174) (lf 117661167575174)) (node (lf 761937) (lf 1157540566243360838) (lf 761937) (lf 761937))) (node (node (lf 112711552835723) (lf 3227987) (lf 7453376403172240179226) (lf 112711552835723)) (node (lf 11745419407) (lf 8043492064049366286352) (lf 11745419407) (lf 11745419407)) (node (lf 113813078204559) (lf 9371927876426256826426) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957100495022) (lf 945830694041583624) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 29139004497941) (lf 3473791) (lf 7453376409769309945894) (lf 29139004497941)) (node (lf 1515577) (lf 8043618169236979400728) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 945844441829752844) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554777) (lf 9076437672385918910476) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8043618172539877081226) (lf 963859941058854942) (lf 9224480037820018114642) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 6420241643651337650206) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 1107974029354909722) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 6125012664882062114830) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 115454224252948) (lf 11208351879)) (node (lf 89462576903014139050622984) (lf 981897979403911246) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14564270217) (lf 9150485875051465343020) (lf 14564270217) (lf 14564270217)) (node (lf 1777873) (lf 1157562556744679498) (lf 1777873) (lf 1777873))) (node (node (lf 1216014783430770703) (lf 3375457) (lf 1107970178648211482) (lf 1216014783430770703)) (node (lf 11879702673) (lf 9371720687753653223440) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 9372026971011221946454) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 7305649318299359805448) (lf 2007157) (lf 2007157))) (node (node (lf 12282175623) (lf 963859940119330832) (lf 9076897053841562697766) (lf 12282175623)) (node (lf 12416622745) (lf 9150296715071022415900) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 909805195020738574) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204713140459) (lf 7305604284502109274124) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 8117414157133615939724) (lf 1116985077504344104) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819226783) (lf 6862999530218191224862) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 1157533966891794468) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 9224110705267177717774) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187435657) (lf 3350935) (lf 1098993765584617492) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 1144034163059310682) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1053955576194228362) (lf 9371783754641110941742) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16174882985) (lf 1157562559563251828) (lf 16174882985) (lf 16174882985))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 90167201644580) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 6346382606463792283672) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033618231379) (lf 725157614459142152) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 909801896485994504) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10330573028833030774804) (lf 963859940656201752) (lf 1126015363751493682) (lf 10330573028833030774804)) (node (lf 94905178124558541550665754) (lf 7822230220953321111580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384981) (lf 108856349040660) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084845) (lf 747674511205515276) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14966579343) (lf 1144008874291871788) (lf 14966579343) (lf 14966579343)) (node (lf 1564861) (lf 8855274911780210950174) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 141298384650278) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 7453376396575170412558) (lf 3178773) (lf 3178773)))) (node (node (node (lf 15944059559941) (lf 3539273) (lf 9224110711864247484442) (lf 15944059559941)) (node (lf 103915460010125) (lf 6862891436130552741904) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9371909859828724056118) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 5682236760618164142088) (lf 8389500973) (lf 8389500973))) (node (node (lf 79724190736521) (lf 3187075) (lf 9002956954059747770404) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 7822131139562495524888) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51132995624981) (lf 639588115115261964) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204444672183) (lf 945830695786921992) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 87421711769739) (lf 954852741669879836) (lf 1107994367904022598) (lf 87421711769739)) (node (lf 4094009373) (lf 9298077833243826683932) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 1157516374034399258) (lf 52232909905995) (lf 52232909905995)) (node (lf 115457138711704186634616894) (lf 9002956940865608237068) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29140078370853) (lf 981883685752750132) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295867593) (lf 9298239963929923944478) (lf 14295867593) (lf 14295867593)) (node (lf 14967070935) (lf 111055640870945) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 9076897040647423164430) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 89070240874630) (lf 3522857) (lf 1107975676205760532) (lf 89070240874630)) (node (lf 100617059377319) (lf 1144016570873266234) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039095304) (lf 8043591158634331406380) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 729121) (lf 1098987171535028294) (lf 729121) (lf 729121))) (node (node (lf 112711552966797) (lf 3391829) (lf 9076689881661633511450) (lf 112711552966797)) (node (lf 3288719405) (lf 6420241635954756255760) (lf 3288719405) (lf 3288719405)) (node (lf 14966972615) (lf 9372081006510169096264) (lf 14966972615) (lf 14966972615)) (node (lf 1657395039200706608) (lf 1125974681820758024) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 46731190509573) (lf 734172510832263184) (lf 9224263840848648126502) (lf 46731190509573)) (node (lf 8120639543) (lf 9372080980121890029592) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856315822162) (lf 1157562552583929868) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905641107641) (lf 747674506507747340) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237069845) (lf 1144003926154002462) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309023) (lf 7527046288075924013086) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356763) (lf 1125984577896005658) (lf 138003676356763) (lf 138003676356763)) (node (lf 3195139) (lf 7748326143371455447054) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3227955) (lf 137447141163028) (lf 13356032135)) (node (lf 97318121824421) (lf 1144027565989544014) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 8855364991469339918380) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 1098993765584617505) (lf 1712289) (lf 1712289))) (node (node (lf 96216999387271) (lf 3490145) (lf 9224480007033692536858) (lf 96216999387271)) (node (lf 16174686381) (lf 7527109330774125920272) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 9372081016405773746266) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 9002749773083725561864) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905043) (lf 1134996725959720976) (lf 945864778902454322) (lf 14429905043)) (node (lf 16711622809) (lf 8043537106642709839900) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 88520216379406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067163867) (lf 6125057699778824273932) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 52228882915343) (lf 810742501865848876) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 7896017198347805163550) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 945846092506480676) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 7748380186566983991310) (lf 3178765) (lf 3178765)))) (node (node (node (lf 900803498022609030) (lf 3473729) (lf 135247849947156) (lf 900803498022609030)) (node (lf 19998916652) (lf 1144050655733727352) (lf 19998916652) (lf 19998916652)) (node (lf 59928551710733) (lf 9372026949020989390894) (lf 59928551710733) (lf 59928551710733)) (node (lf 16107765928) (lf 5682227753418909384712) (lf 16107765928) (lf 16107765928))) (node (node (lf 1187857) (lf 3211639) (lf 7453376408669798318116) (lf 1187857)) (node (lf 64324987412517) (lf 7379400274593406222360) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505596499) (lf 725164211529007112) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982617780) (lf 1107960283043086344) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14563877001) (lf 1134996726496591896) (lf 1108019656671526962) (lf 14563877001)) (node (lf 137451705696443) (lf 9371765730346996776988) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 111055640731668) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672121417788) (lf 909804095509250060) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 963865988708352046) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 8043681222930297585694) (lf 2105535) (lf 2105535)) (node (lf 9298154428528259072156) (lf 1157536166049300518) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408153) (lf 9224263827654508593166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 24740957888517) (lf 3260747) (lf 7748380193164053757978) (lf 24740957888517)) (node (lf 103365905588364) (lf 8043483056850111528976) (lf 103365905588364) (lf 103365905588364)) (node (lf 43435743043599) (lf 8043681238323460374586) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114734827) (lf 7305550239107557474312) (lf 17114734827) (lf 17114734827))) (node (node (lf 97316510998665) (lf 3309947) (lf 1107975676206350372) (lf 97316510998665)) (node (lf 34638307680295) (lf 9297870665461944008728) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 725164211797442572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371822262) (lf 1098953083654602760) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120407060603027) (lf 1116982328255512604) (lf 945866979670638666) (lf 120407060603027)) (node (lf 12685107373) (lf 8855419025868775440412) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 891801247240732698) (lf 67626341195803) (lf 67626341195803)) (node (lf 17114816735) (lf 1125976880844734476) (lf 17114816735) (lf 17114816735))) (node (node (lf 3557138469) (lf 1144013272338382900) (lf 3557138469) (lf 3557138469)) (node (lf 1736904) (lf 6641602578033813061672) (lf 1736904) (lf 1736904)) (node (lf 14967038159) (lf 10805411890) (lf 14967038159) (lf 14967038159)) (node (lf 3440927) (lf 747682203089190932) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1409392645) (lf 3260715) (lf 909818389160312852) (lf 1409392645)) (node (lf 819747502366670982) (lf 1080973872671359048) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646791) (lf 9371765739143089799212) (lf 1646791) (lf 1646791)) (node (lf 1827033) (lf 1157562556476244038) (lf 1827033) (lf 1827033))) (node (node (lf 918828892453707914) (lf 3424599) (lf 9002920919765170602010) (lf 918828892453707914)) (node (lf 3288703017) (lf 7527046280379342618640) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 9372062994310682837068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974481) (lf 7453178234893030866952) (lf 1974481) (lf 1974481))) (node (node (lf 10182981059645284720644) (lf 783715955024183312) (lf 9224281855247157641254) (lf 10182981059645284720644)) (node (lf 3825541145) (lf 6641539521041959993372) (lf 3825541145) (lf 3825541145)) (node (lf 14564384967) (lf 693632416597884942) (lf 14564384967) (lf 14564384967)) (node (lf 69827377979483) (lf 945832893064839180) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736280084) (lf 837761900606865448) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 8855211861385427648542) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 1157516374705487908) (lf 138003407790235) (lf 138003407790235)) (node (lf 3285391) (lf 6125057700878335901710) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 3391797) (lf 1098987168514752532) (lf 40133852274697)) (node (lf 12416524455) (lf 1144030864524427348) (lf 12416524455) (lf 12416524455)) (node (lf 181425459019851) (lf 8855419034664868462636) (lf 181425459019851) (lf 181425459019851)) (node (lf 1990819) (lf 1157560358258262098) (lf 1990819) (lf 1990819))) (node (node (lf 113811198713999) (lf 3506533) (lf 7748380198661611896868) (lf 113811198713999)) (node (lf 32439284441139) (lf 8043699229632225706000) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 88520216551438) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 7305658325498614562824) (lf 7852433461) (lf 7852433461))) (node (node (lf 963857191877623942) (lf 774708756306296856) (lf 1126008766681628722) (lf 963857191877623942)) (node (lf 4228341811) (lf 8043555121041219354652) (lf 4228341811) (lf 4228341811)) (node (lf 8120901719) (lf 1125988427059118094) (lf 8120901719) (lf 8120901719)) (node (lf 138004481663163) (lf 7748371178268217606156) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 86441664369572614550798350) (lf 918828892922937388) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499761) (lf 8855256897381701435422) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 141298250907684) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 9224119712466432475150) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597722763) (lf 3211591) (lf 6125057707475405668378) (lf 9597722763)) (node (lf 7315267629) (lf 6346364587667236257808) (lf 7315267629) (lf 7315267629)) (node (lf 14027432139) (lf 7822257255745224917044) (lf 14027432139) (lf 14027432139)) (node (lf 1925323) (lf 7305541231908302716936) (lf 1925323) (lf 1925323))) (node (node (lf 26939175854089) (lf 3342711) (lf 9076689887159191650340) (lf 26939175854089)) (node (lf 93091568025198314593222676) (lf 8043483061248158040088) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133605361377491) (lf 891801246032773128) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440148023) (lf 891787500258377736) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437673631771) (lf 774708756574732316) (lf 909835983628353606) (lf 32437673631771)) (node (lf 137451705688218) (lf 7822257242551085383708) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564270233) (lf 10805411860) (lf 14564270233) (lf 14564270233)) (node (lf 139105067049149) (lf 1107962482066341900) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270353) (lf 1144009973803499566) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 9298086841542593069086) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 141298385125414) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 9076707889463073259534) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9887797112474236461060) (lf 3457357) (lf 9224119719063502241818) (lf 9887797112474236461060)) (node (lf 3288719399) (lf 6346391609265000529936) (lf 3288719399) (lf 3288719399)) (node (lf 114912858300615) (lf 8043708259921224646714) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734767) (lf 9076437670186895654920) (lf 17114734767) (lf 17114734767))) (node (node (lf 7674566190327676371080) (lf 3441021) (lf 9224480012531250675748) (lf 7674566190327676371080)) (node (lf 12416639143) (lf 7822194189957278826520) (lf 12416639143) (lf 12416639143)) (node (lf 14832804051) (lf 1157515273583230988) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 639588114242846732) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776331) (lf 774708756708950046) (lf 1098989367538319434) (lf 102815008776331)) (node (lf 12685058205) (lf 9372026939125384740892) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 909815645750247450) (lf 67626072629275) (lf 67626072629275)) (node (lf 17114587327) (lf 78068681179150) (lf 17114587327) (lf 17114587327))) (node (node (lf 99517413531813) (lf 963870386754863158) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 8043618178033072422952) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14966972575) (lf 141303753916466) (lf 14966972575) (lf 14966972575)) (node (lf 3178789) (lf 945840589646282772) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1122439) (lf 3391789) (lf 1107976775717404692) (lf 1122439)) (node (lf 31338833174565) (lf 1080976071694614604) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512009) (lf 8855274919476792344620) (lf 13490512009) (lf 13490512009)) (node (lf 1810649) (lf 141300801044554) (lf 1810649) (lf 1810649))) (node (node (lf 43432789811215) (lf 3391835) (lf 9002956948562189631514) (lf 43432789811215)) (node (lf 7583703081) (lf 8043555114444149587984) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 9372026969911710318676) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 9076491713382424199176) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429659283) (lf 900809545336029200) (lf 9224317884044176670758) (lf 14429659283)) (node (lf 12416639145) (lf 7822131141761518780444) (lf 12416639145) (lf 12416639145)) (node (lf 14967038163) (lf 747686058359308302) (lf 14967038163) (lf 14967038163)) (node (lf 1702429936701104186) (lf 1125976880844013580) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 121506572230797) (lf 954855490918711336) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 7527055295275178770462) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 141298250432548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 7748371179367729233934) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432583) (lf 3359035) (lf 111057922768916) (lf 84122371432583)) (node (lf 12416524453) (lf 1135024764781297750) (lf 12416524453) (lf 12416524453)) (node (lf 129207314800843) (lf 9372080991117006307372) (lf 129207314800843) (lf 129207314800843)) (node (lf 958501) (lf 141303753916524) (lf 958501) (lf 958501))) (node (node (lf 113810124955783) (lf 3342701) (lf 9224119724561060380708) (lf 113810124955783)) (node (lf 168229171789875) (lf 8043744265628499492880) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027399313) (lf 137449759055994) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 9002758780282980319240) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963870386419810438) (lf 837759151089598488) (lf 1107996566926999602) (lf 963870386419810438)) (node (lf 3959840795) (lf 8043564128240474112028) (lf 3959840795) (lf 3959840795)) (node (lf 5973385241) (lf 90170758299668) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034554964132026) (lf 9224110704167666089996) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14966579355) (lf 981879287706239020) (lf 14966579355) (lf 14966579355)) (node (lf 1056825) (lf 7600896314765679738910) (lf 1056825) (lf 1056825)) (node (lf 16980353243) (lf 1157560355171254308) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 78072573739022) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13624270987) (lf 3342663) (lf 7748371185964799000602) (lf 13624270987)) (node (lf 7315234829) (lf 5829873768000938803216) (lf 7315234829) (lf 7315234829)) (node (lf 121509793849485) (lf 9372080995515052818484) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930637) (lf 9002641686692668473352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 9002920925262728740900) (lf 82209907356971112272592904)) (node (lf 1098981675520925860) (lf 6641539518842936737816) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089990970819895442) (lf 1098966828892192776) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1684415537855774774) (lf 909801898767892488) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1270046982769180699) (lf 837759151358033948) (lf 945864780647383110) (lf 1270046982769180699)) (node (lf 8389107771) (lf 9297996768450533867548) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 738675003700289562) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606779068) (lf 891789699281633292) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319057) (lf 918833290969448500) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 9150566932148176764958) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 1125991177113255974) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 9224317870850037137422) (lf 3375389) (lf 3375389)))) (node (node (node (lf 95117487743115) (lf 3440975) (lf 84669643505690) (lf 95117487743115)) (node (lf 11142112670088899641358) (lf 7526983229984559317008) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858267791) (lf 9371909862027747311674) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772278959) (lf 747672307484491784) (lf 15772278959) (lf 15772278959))) (node (node (lf 1269907) (lf 3359103) (lf 91266713272358) (lf 1269907)) (node (lf 135802505322663) (lf 7822230218754297856024) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443482325) (lf 891789696731193356) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445950812216) (lf 639588116256112652) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043492070650799079562) (lf 837759151492251678) (lf 9224480033421971603530) (lf 8043492070650799079562)) (node (lf 16980091037) (lf 7379454321087469649950) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 1157540563290570778) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 1098956382188765198) (lf 1056893) (lf 1056893))) (node (node (lf 98967590576290) (lf 918836589504331834) (lf 98967590576290) (lf 98967590576290)) (node (lf 113812943986823) (lf 7600842279266732589100) (lf 113812943986823) (lf 113812943986823)) (node (lf 778321) (lf 909835981346619425) (lf 778321) (lf 778321)) (node (lf 3227943) (lf 1125984577425457172) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p39984 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5c38188dd0f461efc21492cd19c22ab415086cf25ba4b2413952dd80ca023455681d725b94b8618c831b17ea012c58252df8f0a1e2c634878718da0f9c631865f19bb10a466e52dd895a039296dc5771c394b6615084ad0d294b5e1b28750a5ab2d3c04781a8a5a7236c968c8f511e54b3e0a98b04a59b18b41f183e1011a03f2965c7a90fad4b260fb864ca58f342c12c8db6a58b18a41f183dd003e054a961c62307c60f5c0d452c187ae0f3c6f283509bdb1a946f652bf8682473295ec05d030d4aee267927980022224460879491cf1e2c3c4878524f21a0a3fdc815110d1eb694f8d82807b00f43fd88e70f5937b63c387850e7216546f24805900a37b41fd52b9882e101295bc3e1079e00ac012828aa56b040c959c05d001d4ac62b884cca55f38342378d30a55b1e142fa8630a5570e740bb81cca55316b42e992a0a4e349bc93852a7855607dc12352a58f0214dc2e98612a547497442652a1a4b6066a934c61b0f0a49a20b8c3cf0c3607320b6c17102da003a94fc05901294a761bb929b83b6069294cc4af07d9497e309925f11554a5e3be85a70e3a4a4e30992930ecd4a56309921b252723fc453528583b61704942529183b60dc41cc83e4a51f49d42cd518f87b20f248c7528d8142027c56e528b8d3a18e2944c2a304dd4a1e42b83faa50b17a43185283884218c2902c54f0a01060e13e92048303060c0048180882b12c420a51d78c3618741f244158bd24a0420a91d70a9e18c2940c5bb0b7a0fc293fc439092d2be6572809d15f149f642583c4a4f7123c31852798c661bb293bc27d0411105625884150c6149d626d84dd0d4a167a939c43908c949c610c8246a49b49341e2526f83c2078c123526d8d361bba20ac415092d49ae1ff800ea4d3125c32b8684a4cf016404852658d421bb2931c341058149863d488b2a4bf1c0492ec7a311b9496e30987e111ea22a292cd23703290846108828aa4af171c92ac5cb07e1494e0ed85cb011e069a928c8f5111d22be3d388af0c2521e61b488238b6a19ac1318455104622c443c524f878a486c926c84911ff240447f524b8872166a924d0eb0ae6438a923c2d7078a20dc47a884aa48b221c3ecc8d10fb12bb657786ad15d933d667b8cf507c9490e1558375248307dc1344dc19b82370c1f2523f83360b5c3f1883991be20e291ec6a10c7148ee0fb837505bd48e61e383cb04d548de3f383c50f4e214291acd411a860f92919d1010c7643fa918c399069948be87a863b21e148b63ed922b9182205a914c013200d47ae31d90dca36b10cc8da824e8ffb47ac3fe5227886a48964368886a4330dac90c52238cb2112a3b5c77d0bba1daa3c8c3f910ae1e444358432907f240441f52218caa18e290fc76d0de948763be85e10ed5486e3be876aa4331dfc2dc83c50336212c90bc8f50fc148563c1869324270f1446388c9109d484635184e08f2f05943ed879710de10da907c88711d72344475520d882e100244ac901112921ee480887a9173239c45c520ba36a10d2904c05b08ba024a8d6c27d2359481e409824ca35b46b41265205a35a4802304c83710721e843d1884b0fc60f14304819aa40715d48f84e139c260fe242ec8a510b9480613e8250a3ff0074062481b802e478400091b70fb11e7e3cf881a8f3720643ccc0010f361e628fec43723f346d412851c98f3e2012703c8051beb0ff46f6c79f10bd379632a878b0f121e1c3c286230c3637d435087390e76472434186ed0dde1574199859b08ce140c17484851bca0b048e6882d1c0e1e4442b83fc9bcb37b48f78de48f6b23a43da51c5a38a08326fac6550f161e1434183cf0caa1e1c3c283d71bea0d3439f51c385e2470c8f451cf8f161e24325864d0816086c1fc82091c27217445288029beb119c6fa878b0f1215748e78591090a10e470991f91c6e47f48cbc79110ae465a8fec885099a47ee27183f0a3f319543c587890f0a0bc43428275041a200c3cd885d232f465c1fc4e138f161e247098d7305e20cfc8f4882d0f2219343fe91d0a39f0f3c32a87870f0a188c30d83d7239e166a8fbc8570f2221ac21b4df58caa37d28e7c6a5239d47d632a91f38f161e1434151f18a1647be1fe84cf23db215c8f5c8e9110921b6468886ca3d30bc416051a9882e101a6fad1a90d3a37d28f3c45d07e1478e1f083d700b6117413580968fef1fdc4084df5a3c637d28f2c18b002e01ea8f1c63b1be11f1e47387c6a3c3062c0b151df85e2142c8e651dd8d5a1aac8edc2bf239613328ecc8a51115475e21c83f0a3ab230444451d3882e192a8e8c21b041546a63c387852351473e1a6873aa39b133c16091cb9116229441951a9a3521cea8e4c7890f0a149437651c7841647163fe8791105a0b0215cc2b9238708348c8882ca3830af441687910ffa082a3fbc8e70fed46fe16782be8f5f239c3d751bd918220c28ddc4352373000443691b791a21e4a8d9c057236546d640c8871914a21c28d9c029001d46c621b91af87fa467443551ad90261e443fe8208a357009400751a987ae0f3c1a651a7831601ea8d2c057003a003a8d1c057001d46863c483e1233f0f74325864d0852091a8cec8e910ad20564688814a337097c2278c28a33338cc31d8e2ca32f102c3255195841a464e409919191d21ff28c7c1e305154636254829f0d25) (ReplayFast.packedGroup 6 0x3fc31183e3034a2ddc1b585b918962c3458286a702020754032877b0c361f8447981990e9a056438a859d195934863c5878507c60f841e7805700b234841458171189e2fa404e8ac1010201fc16a8b0925ca375a582c7870f0a1e2c6598789196218a431183e307ba0f5c08080ff05c214040d28c5d193e2c143568d5a9a431e1c3c2878b1966188c30d83d7079e015c02c805b1a4237941a9859f1a72322c38d8caca5d3107c02752e78f161e248e952e58f161e141f083cf013609f41458c4ea5474a8c1e24e379c6e0094021c7890f1618b41f183e101f6010c0208652a5c31e2c3c2862d24d21a2296ec78b0f12192a71bc0250f1638dc016862d07c20f3c96e821124d14b7671b87850f161a241f083cf042138de3c2878b158200140018c4b161a07540328a4b17f200d414e801f16d24b743d187bf01ca0374250809b193649ac71b52dd806a1e143c4878b19620c6c2a281d50fa2052296bc1d50296039496ac7d111be1efa3d3c1d511c61e9c3ea8146a3bb15dc6564e378f0a1e2c31683e107c603ec560861b0942129c64d82d508ba125a625d2c518961e2c3c2878719661e24658877b02364b5408f811d020203fc5f48b77194e0a7c37985370dae0c3c1c78d891c6e37dc0ac815723ba322c37f92c111ca0bd441ec7a91079312e032878b0f0a292c1f183d7079e003c02b805900b6312c0b88b7717d24b5c970829f0252329c2ef92dd0f0e1e143c58cb306d616e40e9877b07ae0f3c0cc87df0fce1eac3d387eb11f606d43a6838925c71c541a98c8aa5c31e1c3c2878b19660dac2dc81d30ef6188c30d838f25c206643ef87e70f561e9c3f588fb036a1d342ec87150b3e32b2970c7850f160f5c1e792dca5bf240441d52dd82ae0d3464552d78f0a1e2c3c38cb30f1232c41ee83d70d4e1ab41708c5ca5ab188c1f183d701fe0692625c62307c60f5c62552cf91c64b2645887d4a47f017c91f52c38f161e141438684a47f009c0074e2d86d6066a6dbc6ad25ad356664a88a6997b1f4446f88aa8f4b1e943e04c978f52228a64ac9010fd5324e0a58c17033531d647488ce98d71e243c387850d361bb437786c90a060ba41618c678996472c15e4c6580b205c262dc801237a0af262ac24103f930fe3c487870c6e1b225e8ce0d1c5a142c71f4b098f161e1c3c28b0917a232ca615c571257d07f60f081fc97a3198c61f4b098f161e145844b698f161e243294b098cbe19ac61e42d58f161e1464a87871932196c6f882d51b6e1e145848c5b059a3562584c3dd07ae0b7255cc42907d920de3c587890472193240ec7850f1632543c38c9907ae0f8416a8273185619846db83dd1ab220746f8481f8f521f1240ec2dd059a316a16acc6707da315403281e50f0a1e1c64c878b192a207401880491572075c15084ad01ca1ef43d0881f05aa316c0fb8c2b0cc20da413142d58f0a20740258b0900922ae43c48c970f0e326435682d4903b1e143c48c970f0e32641ee83d7103a1a9c35682e118b5207662a806503ca1e243c28c970f0e3264316862907c60f841ee8837157203ec02b881d16d2025c2dc836b03ee316c18a8821020e3192410c1d3247d207631683e107c603ec04d8c5500ca07943c2878719321e2c64a877b0c460f5c0448c2b053619841b48cbd04c6207441087ab0f4a1fac47c81a50ea205542fd81b303762f4241bcc550c460f8c1eb80cf106e07dc04c8095189701640d248378f0a18a41f183dd18b6319416ac7890f0a325c18a878719320d943c58c950542075c0f2877b0c460f8c1eb854518d6041c5b481a525861e8441b88f305aa312c1e2884d0f4623743814c4b8f0a1e1c64c877b18962f440b4816b18ea324c19c85ab0e99312e3c28a2307120e4c63a8c4b256e05b2961c7890f0a325c18a8cdd8ef631b646d870298d71e243c28c970a8a0c543c38c9906ca075c0f282d7106e1e843e7814698d318b41f183e1009203f262ac7850c460f8c1eb8c6718aa06a45b44c678f161e243264c6582a62c2262ac78518aa316c3c38c990f16325431683e307c207dc1208c2b01fa2d3c55c4c638f161e24119864c98ab1e243c28c970f0e32643c583dd079e0b0c3568c631c7a1b246f8869b0c9a38fc1198c551bad318e3c2878719321e2c32d8c9498ab0c14178829e982f1f8447a87ce918f1e944634bf587ba0f5c35382e6969f0624129866100d202646854b4b91c2218e4648862960b042c0848b4a955b0794173480f8f52203a14fc78b0f12192c3c2878b18d22c1463184a50f0e31b432f85b50f1231ac3bd83dd07ae2ab4032845510ea21dc3d087a5118623e434a83b705360a7c3a88c1717ea1a9c3568c5503ee0b9a556c785160a318c66e80310c5a0f8c1f080fd169e2ab2582cb0518ca38f41f387850f121e1c314861b0d8e1a6c34f8e3f1c5a105c706852f0a16319a632c7850f1231ac3c38c6d0d560f9c6324b058f0a1e2c634878718da198460b92c919ba00c43c48c6b0ef618a431183e307ba0f5c1f38c650d5614f42d8870311b61e8444784f102a62c1408492d4969f1e143c58c690f0e31b432f8d0b00d64b0c5a752cd80c2003a66ed2c925be3372964c7850f1231ac31483e307ba0c6c97092ce99c3021c0074cdd8f0a1e246358c650a7a1e1c63686ab0f1631a466e865f18c6198460b877b07c2)) (q (ReplayFast.packedGroup 6 0xb563c387850f1232d41f183dd0c52054c587854506361a9c3bd870311c622c43ea81d502924b7446e88df1156236c47a88750c5a188c1f083d71b121f041f38c9908a606a407e8b7915861bcc01a806b18be2fec36b82d488a7034c25287870f0a29443bd83e30c46186c1eb80651a4206945bc85b70c26114c217859b195e159c2b68d7e8f831e1c3c2877b0d4e0f8c1ee862902a62c3c3c48cb5111e188c1eb8ca107e204245bc81a50352021407f8aa6875b075c04f85e301c21eec3e0890111921fac3f281b7075a0652560c5b91c5a208c3a847a18a4604da16ac7a105a92a9e00783dd07ae078416e8c3e94e710641f648f38d3631ac27186c6911f075418d8545028e4b3c381484b8b720dac3a88197104723ec3f3c8b10fcd207634d86388f9f1f3c5ba8b6102ba2caa3e7c7cf179a056464347e18fc20d1419f8dfc8f531ea43fa47e19b220d046b647a385aa2c243d14695a4261a523e7c15b02ae2f8a3d5c345049d1e8e3c283e107ae342c13787a314e601cc55347a380d601b459c412d882e0fba069c78b0f0a188c1f183d7025a034c0d48b768f432c2468546d787c20f5c92046539af6113c678429f83a60a7a21dc53d03a60c6c084829f8296305c0cb417187ae0f3c1a7411f86d616e43a692d30dfd035e47b87a3112213c2069c0d7025a1e2c3c283e107ba0f5c1e78273187a034c08f825b19e9047e06987850f1604b41eb83e101ae09cc12f8c3c81a71e143c580d701a61e84479878719660dac2dc878919621dec6db875117ea317206bc0d70852035c1208b6881af1e2c3c280d30f42047c64f87e1053e035c3c2878b07c60f743148153161a041c62e862d07c204b407e8ac1191a2da40b881f700d230f214fc7850f1618b41f083e3025a03f45608787196616e40e98e2d00d620741f38c8d0f0a1e2c31683e107c604b407e8ac10c520f740a98ccd006e2c3208fc7850f16223c3c38cb30b721e2465886ab0a7a13c43c587850c520f8c1ee8109023d05c63c2878b0c5a0f841f1812d01fa2b0431483dd198a00dc08fc1531619035e63187850f1618b41f083e3025a03f456080d30f4221d43f0878719660dac2dc81d30c46186c1f382d500d6129c0cc8cfb08a605546f2842f1a1e167c8ee40d38f0e1e143c58cb306d6074c0968789196218b41f183e10f9e236c0698c5d01ae2c342a2831b0292051c018810901fa327c5608035006e2fe4646811f03ca07dc61e806905320f9c16a84a71045047e3bd83dd07ae0a7a06bc12d0f0a1e243c5862d07c60f8406b8ac101fa0114023865281af1e143c4878b1962035c65380d318ba1b5c08f831902e22fe208fc7850f16034c62e80d7194e212c0e987870f0a1e2c659836b0ef6236c36b83c5115205c408f429f85ce1a9c381411fa58a0f8c1ee862902a6033c3c287890f1632c429b8a4b0ef60f5c028829f001e047c17086a70dfd0a7e3c287890f1632c429b8787196616e40e9812d0ef618b430d829f17d2177c1c98613189e129c250881d193602f421d8419092d0a7e3c587850c360f8c091829f070a0e346458c4f01724aaa0b8c3e307ba18a40a98031258a1e143c4878b196214dc45487bd0f0e32cc2dc81d314961dec0258c8d0956184c95280e30bbe32b404d8be9023605c40bc800e81af1e143c5884b0f0e32cc1b581d30f1232c43bd812502522fa414f830f071e0f143c2878b01a631743c4862907c60f740a980d70dae2b0402286528daf04b43c58785053a0a645fc92431879035e3c58785008e012c560829d17f1034e42587ed0f9e1e1c3c2878b19660dac0e9812d0f1232c43bd862d07c60f8418a86f3161a1b5c2fe8537194e04940948be9053e0e3c1e281b9013603e456080d70f161e141d880d3037204945f440d78f0a1e2c3c48cb10dae15046468537194e17f43e786f3161a0c5442587ed0f0e32cc1b581d3025a1dec092812917d20a7c1c783c503720a7406b8bf90096331236bc7850f161e2465883150f0e32cc3568cdc823f1e143c4878b1962047c08e8ca70dae0a7a379c31503a615140838146825b1e1c3c2878b19661e24658806518962c340ea854506361bcc62e8c650f0a1e2c0968be91c6e312c58681d51496188c1f183d7034a055402c816d25c6003c64588f102de0e243d58cad0fd617640da52e38f0e1e143c58cb30f1232c43798c5d0d5a0d9471b8a4b0ef601640b6800f191605bc65685ab0e361d32936c26b0131202e464880a9927075464946f38de60f741eb8c6305b937de3c4878524d936263c4878709f634e634f86c69a4303fc582c059001d21361e28149109a1f4646f87d0825b2c1471b878b0f0a292c0968c6d8256003a096c29f160a38dc3c2878b149604b40074c6596ee16e40838e2d182e051a41dc84d078904b63c287890f1632c441d86d7025a329a582c3e300ae319241dc0ff0de608043c287890f1632c46258b0d063615143c38cb30ef6188c1f183d7079e2c140d286a716ee1bfc2dc836b11b2236c3d587a1107623cc17a874d070a4b8a379ce370f161e1452587891962348400780ff18da2fa4095812d053e329c37986d71b1237746fb8de5258239241a18c8a98db1e143c58e37149634840078c4b161a2c14353878919620c6c2a2877b1a721e846364d398f0e1e143c58cb307ae38dc5258d21001e) (q (ReplayFast.packedGroup 6 0x4aaa930c325254d48ee192923a81fb077c07e40f783be03da07dc1df01f503e60ef80f88347076c0d141a183b606820d3c1db034d46363c1918c82a707740a9421583c608523b0c7870ec1085e0f182168433078c10c421383c6084a389c7890e2507ee0f081fa83f307840fc41ff83c207fa0e6c1d903991de63c287788ebf1e1c3af475d8f0e1d723adc7870eb5317e0ef8c5ea4a70dec929480991be2022474c2c11062093a429c3c50c26498442948cf8c7a45ba445cca520b1212642483c49113133c4428889111623a446088a5119e21bc41986df0dba10dc15e85e10ed20c5492652e5878a2154429522b85820944418d22b10614b8e0dd80c4a5bb124c0148408a5b7015c0738094a58b4b14969d05b257b03fc0dd92bca59f1024652905aa58b124c20452a5886a1334943c44d23f5329602e8ca4a4ff10dc934d225099d490e285857123dd490634f8638a427102c1fd4c69a34631a28d5c0ff23553876712850b1c39482e35286388f2b1e5400041a58f0e1e140d25205866647328f1c01f1a4147763c387850b2e1a8439c51b9a33a20b2654c6b5195146de2ba84cca3370ba42818ca28f7322943dc4e378aea133a3c9c7930001226644088c91131384e2c9844a9beb1e1c3c285910e71234e46088d291db23044764d7b9c2e39242858e3a9adb35b496d8d7e9adb15d42b88d7a9ab7188c30d859f0206166263fc78b0f0e034c6558719190131f6709820c98e31e1c3c28c71189231fc38b8c7c9ab315c46a6d1b9086d350e2b991f09a2715dc21b4c718f0e1e146388c7a9a1f37d441a4cc5804a3312685c799100533ee12c824e99e3000412888150f2533b62338cdd84ea1a22666c723241e133a662c0ff037604fa65ec101001d32d61fe88578002215c474878e996723a49434cb180920312653c7190e2e47f2652c02503760332651ce07041932860dd818698e3328c38c8ca498931c7438d8042969f33ec12f8dd68fd7113c12f8c9c87c710bc31183d707c6069c3f5862d08ca1e2c3c3861b079e0d4c2cf8cb3189232843298aaf16a631c45a78c728ca710bc3298577193d32863c5878719413126659862d085e188c2328787049232c46248719194d32ce21786230c36167c3c38cb30ca6327c2bb8c38996710bc311861b0b3e18b42328cad194d32c62178653068a327a657c2e9041932b660d871d1851329e21786230c36167c31684651a1e3644721919b04be306c0ae8b8e994332045ac8c85169e2ac2329c6531b0530e660e87191871327e687844f1c853276905824e9937005c03c4c99813e02845d04c9789c64ac23dbc0a7000246dc3db487583a6042418b814a8faf052c20788750fad323e01b829900d24b5a646c6bb0c71322e15680f898d717c42974c65a326092a62fc4c1056a03ea62ec37f0ebd3146257927e989f12dc2de86308d271e0c3494c4b897e03e261fc2950d2130f636285c50eb92fee3c383290d821c4a0d4c1db03512fe6156826e97eb0dac3a74be9992a23c25bcc6150c3211925bbc5490bde12c43184b758c8619140284b69894611525b0c02501852ce63098d5903712cae0e9835d02b6065a3fac1b50af2325c3fa4b0f8a72051a586c1d700d616dc0cd4b098efe16c435a8750954f0b3c169902291bb0c6c2a28613197a051a3e2c05b08890696350873a808706941f1862d0c460f841eb804300ae017402f81a70f8a03f43f5c62d0c460f841eb826f08ca1e8a3e2c4290f8711941f64043834a1e1c3c28a51008646aa2b6c8050415010e3e180430f0e1e143c48cb507ba0f5c6ad856d19421abc3e247c3800a1e1c3c283e30c52188c1ee83d70fd610a40a98b0f0ada32840848b790f8606a22b6c0430c52188c2b647eb808618a431183ef0adb040428041a5a5ce0692229c3190459069602187870f0a0f8c31686290c460f841ee83d708a603ec56181a502a606a45878b790ada041c3e2c2e118bd15b66768ccd01a2344a0d2c2110f0e1e1452883e30c360f3c0d287eb17d906963c38785034a019431683e107c6114c07d8ac30f1232d406986290c360f740a98b0f0f8a323c46e803517f615b46898d4d013a027c64e91cf092e350c63191e291bb114c3c287870c5a0f841f180fb1586069431480d30f1232d403283dd02a62c3c3e28c8f0f1633342b6864c8f8b151425682a103ae00dc07284110f8a21d642a88668fd734840e641a584221e143c383e314a2188c1eb8d2103491f0e02187870f0a29441f186290c460f741eb8153034a2c3c02c800f020648141708ca10216317a3e0c103160915b602187870f0a0f741eb8b790212041c6508c5f07ce0b9c0fb809887ff04242d98c9284234b743c5862d0ada0ffc934878b0f120f841e782110c991dee22e80948adb4adc3c2878b0d110b5646580af91621f0a021c7870f0a1e2465a80d30ef61a9c16a92c5161e0c6c2a2870311ba237c46280af00862b0c15087c0815f15b403287870f0a1e2465a86a705aa4b14587831b0ef6151438188dd11be23143df81d501a6026c3ea8ac3015e02c46288c9d052a127c34947d5854212b4070456d81a61e143c382d50ada2b0c150877b0f1232d435392c5161e0c6c2a2870311ba237c46287c1895a1a4a36bc8e311621f540a4c1d5029115b61f1862d07c203f400e80f885ab0b54229c42925b9) (ReplayFast.packedGroup 6 0x46f440c91d9102631d486090d505e22c3a967c715049e093413a827d04f609dc967935926b715cc61f8885110e467443683fb251a10d29acc33326b23e6482c883f194a157423391b0a6b3195438a82f12606102c1f784e309962214987d19d18ea4c3c1fe5357889a4caa981c2f107f615b442d91bd23aa234c15e84cb099e1b7c36e83110ace1da429e870325a7497448252cf866636946d08f9b21820bc419a833f11121574969484391163e6241fd2bd20b10bb631e8715082e4b9c8d48405260617bc233847d09264b3c13e935704a2093412b825d0cd210cc43587b523220294053820d03ae0e3c17882ed068e210c41f87f3109218040da5357903221c49a5d25908654b3e68d9350a58b10cc43791d524274c941f751958c7a1954281850b2352369c6d19195258a484c12f8f3307de0fb42e184610c76435434e84fd0c6243043b792cf240209447cd8275092a1a2a967c333067e1d0c2c7905aa58b204c40c8817232247648de90c107de0bc416084e306660cfc266855d25a63e6c950c27d0419484e8d48655049e0934199827504fa3e6c31d90d52516002c00690c107de0cfc27e921309024b3a8cac5032352142c31e8655084a10a42108ea70c764354945800b001a430417891950cd24a148f48833105e21c4219843508ce15cc40a920104a23e6c13a92cea50b092410688030f32004c802519591d20ccc19f9213232a0932909d05b1b4e09d413e8f9b259e4b140dd928502f9328644088a895f34d5c9a5863d216636546cb86551942097c79792a124260fbc1f684e30b86113423091af1f2e18ec85d869d09fa18c424a876f09961a2c4438275102a21b4128843506662be2950c85910b6205443691d5187e19a482b91af086610d47cb84670aba4baa650d357269618f48598655194218ec85d869d2516002c00690b107de0fb427185c3089a132c8d78885110e3e5c8ce881510da4a84127824d086a119c199833f04ea157482b80c70e8206143aa808b0351328632a840b07f6216442d881523aa093c61f863b0666415c85d928b00160034995844d099e46bc2ae8ca11f2d4d5e31e8d971b2a4d5620b8405080e11f42479350a6a718ec85d535187de0fb42a385c30c614d3e2a58712a697142c9a5934d8c7a42ca9a5c50323514d261828321026d4d1e3a18741030a1e140ed85cd0c614d16265934388164d0627183eea67f157421a533d84fa093299dd2ed0ed14ce68ec8871266f15cc9525335843607ea999c23103f14cc61a4931ea65f19a421a532d8f3209d440c824ca35f11bc8d78432a6570fb41f8840b09c64ca61fd91eda3da132a993c79910660af2992c4e309954c8e3ce887308654c86009879ca637231c349434986924c6a98fc69d0caa1d0c3a087710eaa0f9298ec4bb01f54c6e1a583e4a6331c9431c53178b9a0dfc0d4428191b64b443a6422f850208bc10a531588c60fc2989c0130f314c460688078a61f119c986c6df0ec61a2a985cdb90c614c269459036a60f0ba410c5305886e140c2338408a60715cc202840708ce140c21b9225187d489e2b99227187d4c061438214a5ff13a41688c66a5fb09d412652fb8ae630fc19f8887239a2054174825104ea08623a9c69d0ea61d0297cc0d100221e4c3d88078a5ef0cfc47452f5867e4bce15f824f25e30b0c12981fea5df195490c52ed915e2422587c69d05820ccc58752eb994a4af413a833304a14b6601681e11a414aa62338432a35701748d552a187ee4a5e219928d8816496622683ec996732cc3c7521983c24a2a716c4190046013a709c44f086536de2b9833f086e323e160883510e530fe2b984ce97eb00b46904b6988de0ff2587c6df099e1d8c57cc55d0e851f5e2a187d68feb07443fa4ac183a64a82480c1d324b123d60e992a891bf0e2c94b48dd8956323a1d6c4a10759047e3bf811e91a3075446e48c983a62b02410c363104118260e9860887ff14fc1ff443b8b6610ea425c1d3109523069468af89177074c90c48b780c2384a43ac53f10e922d63c18c3e911f1e0444748b383aa2c3a458c5af16d122963bf8bf491431e046db485583a638b2381c7810e051c063c087008dfb1e0437e419983a606620cbc1d3032d06560e981948337074c0cd47678efa1d9a3b4c77d0ed11d963be876481bb075c06e40df83ae037a37fc7810dfd03960eb80e481c3075c070468f8f061a3a0a5c1d50295051e0ea81468e9b1dfc3a647518efe1d423a7c77f0e9d1a463c18690908b2154422482990aa20a2412c85510491fa642a87e890cb22c44504847916221923f9c8b10fe51e76423879c906b211c41a47dd914a1f723e5c8a50f951ece45287b2910323244404877919221da413c8c9104d22ae46f88aa912f237c44b489191be2242430c8df10c1227e47a889e908323d4420489d920222723edc8c10fb51f2646087c8915b234445d47b191a21ec2320c8b70c8122ae45a86408c2722cc30948a9915a184a453c8ab0c2521464548612909f229c30943c590a20f123c6c84f078900063c680008f3b1e74000478f8f1e00020d9c1d1036506d60e881b4836f07440db40e383ae038a0dcc1d10371477632c91dc98a317a46284c3d8f0e30f262ec78718b9322e0ef8c8a9897077c6254b0986ca2c223eac1d70fa92cae2d68b2aa5571e0c96c52a783b2)))) (q (q (ReplayFast.packedGroup 6 0x93a1fbc6a50caa18e4006926d08ce11bc1fb84350aba141a1fbc6a50caa18e4006844d089e0fc41f684fb07ee3cea283c6550d4a137c9ac84fb0a063e8c2c38813105a4bac2834db18d4a195431c886b10de46748de86db0a060fec2c3840b05e24ddc86446db801a1a9426e93590b2a13ec283d0c91b2e418a1a5c6550d4a368c9b690d484bb18ec6ca85130c7a0bb438a90d11b6636bc8738655218a0bc41a5850710b2216c42f881511a64724106827504fa3e7c36d8433086a119c12e930c8db7113494b83f10902125427e84ff0c61141e176863d1b2a144c868863b21ce0d2c86282f124da119c2378f9f0a0e204c40b9191237a08346cb8275194a417a283c2ed0c7a144c8688d950c76439c32a834b24da11bc7cf8467218a0bc46d78db30e2a4a5c21a855d04ba161c4168d9725d6417a12ec55d08de3e7c236846908ce0bc46d68db10a0e4bac82f833f1b2e158c1278251105a22bc12b825d04f6464463a8909078a082c3b483190db54a5e32a844d0cd20fc41f6824d09fa13fc21082750c621dbc345526da52e0fe21a5c655218a0bc434e8639001a001c368886b10de46748c88587237a0834105850304ea09f410d8f9f1b2e417c6628ca50376119c09b83f90642102c18283ef0ca21dc41a586bf0e75365e19f91e88b0f46446cb820c87ef19546f686a508160fdc1fd84670a0613749ac84f709e60f9c2c3926d0c7218c400584bd097e1a1c04a809305464c3e1bd826a9b2f09d49874d958c7a0bb485b86550d4a36546cb863b21764db627d8639001a4d561f783f109be10942c38c4ea4f70ccc3a143f788160fdc21b850326d9144e31e927b0a26001c9aa93798d4a48829bbc4fb07dd144e9aa863b0a254c2e27d812c8a2719546f68417080a101c1f683ef08fa123c28985c309f64c2a9b6c55d26d94d56176865526aa001c9bad28b0c76439a9aac2ed1b5e36cc9aa527b8c7a195417690b70d4a36546cb84170c72001c1f7840509ee13cc23e927aa6e7193c3259371865a1c4a9b7c41110c622a22bfc57f0b0e18c2936c3df07aa076c0ef926ca6db1a949ac936b801a18e29a5c46726954da620b83eca6c713ec1f853598d4a13829a3c25f1e610bde11b82f7042d4d060098794a6130b0c15e48ad886e1ff691284cc85db18f417681e30ffa4d1c9a0934726120bb431e88ad04be1ff49ac91af0c76078c32a928b26c63e8c1438215201a08e49afc0131d5d4d660f18f3321824bec690905a8ffb00bc20b9269080a140c3fe521390de475420b8503242522b6176863d03c64d1c9ac88ad2683009c9af844d268246bc32a928b26c318ec7d1535f85da4d649a3863d03c64d82456d359268e0bb431e81e3115a18ec9af93678f3a223426584e30f3a217c9b2c3fb08160fba9b1c1e30caa4a2c7d1828704320ba4987878ea6134d649a382ed0c7a078c31d935726bd22b69ac934705da18f40f19361089a18ec9b18885110e467463a881510da22b4126824f086a09d4199855d042a086411c82e926121b7436f83fb0dee1d8c205864b0e7a1a343a2866ca6c7078c26584e307de102c214930907f6216442d881510da234c126843304ea119c10a82190c8e0ba436f87630d114c26753865500264c229b0d1fb07da2214205919d07f64d029afd0d526bb19549455359a68e0bb40178417080a1ff623387fca68f0bb431e81e30a06142c93493418caa4a2c967c63b21a9067e0bf81db033e18c2962c4e909954aa69128436a50b1ee440c5283a4f2132a8fdd1fb099549a601791a8a4b310a41f7519580261e4a6d2c79f0499367e016840495f30c6c429473f8826101239ec73f0c661cf2445d32110e51ff692c92c48e1b00543cc42ed85da001c32a871525162be431e8d9f0e1a097c31d866921920bc43fe90d511162c3a3fec007251600a420b8fa3268209f426587fd04191c3632a8007251618f46cf863b0e1a001c9458029082e3e8c9a0827d09961fec1264d9f8a1618ec01690d495f30bb40038655251618f49a94889a4d210d2421c7f3078920fe23381ab0199160e2ae92bc85db2be4421825f0caa0bb48ca863d0e2a222431d8669235e222c5878f9921923cc402b928b001a489c82c81bb0b0609444098819233a21c41fd83fd086a102c233855d07da0314045817e8b07489c82c8d9f1b3646bc7cc83331b4a20fc401858f0b064d6421292829b4b21c48ec8435187e157441f4b0f85e248ac106833710064c0c8ec9344911746bc32a827504922c3c7cc8d9b1b3e4324798888b233a0fec1fe840b08ce0fbc1f6868b0b8613f4230876f0c61222e4358885086630fc233888a961f0bc4160930f1059222612e825f04ae195438a8da51b42430479982f10c7619a486a869d2516002c0068b0f24560ccc19f8337250a416c4448ea70aba10a455c874307de11843b784fd268d2c3e1788da11b4a09d413e827b04923e6c44491e90ae620cc82d887125523292421caf905da465431e863b0e1b195426286d1259e204c40c919d232231d48ec8c3f161e0fec1fe840b08ce11bc8f9884304ea083410482e905e2086c7cc8d9b20b243243288283198a1c34385935d2661210e34587630dbe0bc44215359898a1b441999359041a082417482f104363e6482c90c90ca220fc662870b26bb163c297535984ea09ec9ac4b0f902e) (q (ReplayFast.packedGroup 6 0x1e1466e47c18f1646823d6c78b0f12192c205864d0f0a20dc631868923e6195413a8287041e18cc377862d07c203ec1eb826b03c6310c6178cf727a2034c3e0825b1c1a34c423787911b7e11343d647c18422310c6d38d1d248636fc6d987c11ac530be1eb83e104d6310c701878b0f0e1e146d28c2f186630c432f8ca69c07310c68e863d255d34766d3846f1a39373e31e8da69b57102c1fc4d2b87c20f3c14592e0842300941084c439886318c6d5863d1c3d310e9738d2b04ea310c6e7878b0f12188c30d8e030c9a192c8e7821b0816119c10491f3100618cc31a865510ba0fec9ea85031c3a040427092b718d2167c6f5c05d25c534ae6e7878b0f121e149738e030c9a192c10d840b0d0a1a24319846707f2217c8e4820b05d21bbc71282f11bd5310e6e78e1f0f161e1c1f083d7079e34ac145827d27d2389c1a78deb0682310c32d8c44a7d319541f083cf05161e2c3c28684a7cf14b418253e5990a055c5b94e3f868248aa6dfc577068a47f2653cca71c85034e71f825b1b7d010e069865f00854f8e0158214a7c3008400753df80c2164c2245285a50a029a9eed3d1068a360c12d8d62a7b7016c22e844698e7198c3308c72a7b3102c3c853d78e96214a3c8c46f0f214f563c487850dda4f4e28183faa7a30f841ee83d7079e390c12d8dc0a58f015c1374cf7a58e096c12f8cf6a783236447f8766995706d43d4861299131c543c5878707ae0f3c0818d5b06a232ac6248c88a61b1e2c3c28433086a119c624930d0d1133b643693c10f161e141268ced086d328e1788ca2a3f347e421953cf846207ea9e6c0110f354e3e10d938e9b4b36942194e1d9c3a380a8eec78b0f0a0f841e7828b091a1a0a0d2c3d7079e06948ee834c9beb1a946fa53cb8f161e142428682a793008c20353c790e210d29e2c04901f54f0e96888509b77318c6dd53c19892093a724cde11c920bc46fe53bf9a16082a9ded19d07f14eee0088798920f231c48353b986661cf29dbc02104294ed64408906a7670d0447443bb83ae22a445387a50fa2038c1dd814aa76316ec2cf53af81824e9a9d6c05f001d4eae1bd826ea75300bc10c53a7874e07329d2c04b0656054a9d1c6a50b2a040c26f53a190ae0fe29cfc40b0c9d4e761d0939b86420c129ccc0cd018a4e5e15380fca72b1bdc36e539384ea4c1a8dcd1b905794e460fd81fd04a60b0c28951c3867e470a9c4c54d02a54cd6968927ca6130ba498451c584920afa7e5c79b049d38ce12f8ddb802e062c03d87b10f25376605080e29b2b09f48e24d7f84be005c7ee4d09873a0d32103c2070d4a09740f092209a0f16540819358961f078431c458784a64cd22c1c36d069908be1ba82a307c9081e2c18587045e097432a81e1251618ec1039144845f19542c1825d03c218ec945911b1c6238cc119822e9113342468383e4906335fc6be83e4845f08bc0fd81fd042a085c1ba8285063a0f922c1c5871b2a160c12e850b0caa078438a935b251618ec58790811062204c126825303f60904766902b00261e3a418d19d16d24e42362c69d0d8a1d022c1cd950b0e0974285865503c24a2c31d8831046608fc11d91011bb2376c9b6907326560d2422691af1112160c7d948318a1607ec129824d102646745b48fcb10620ba410b93889f9744047e08287242536562c38fcb04ba19540f0928b1b2a18ec899820785e2081c10d8830a7030bc415e420785e2081c3ff8801102a46f412692f105794dd631d8d849fbb1e6c1264fcb84ba19540f0928b1f9608cc7ee82169f9709746ca8fcaa6070b449934fdd83fa07ec18e837505c120c60fe81fb0586094c15e883104993f2e9c093748b0f161c13a8fcb04fa3f2c32a825d03c24a2c31d8fdd228a4c0c8d5909ea71f0b0c0fe530385e2365c19f882d11d24644129933504153f2e12e92130caa0784945863b2235161e12e863b1f96142c13a92130caa078438a928b26ae4e2413d938f0b0e4d6c84045878a160bc4981858711094e3e28581e1271e22149819391a3563f02981c50b268a4c0a9c7d19d0b0e0ff41788467194a3f029c4c1e11f6644049b691ab20e54d5e9ab91ae9f9718ec32a938904ba09d490981e125164434899827d26da3f2c8d5908ca71b4974381537584ba41ac9ba937f1f554e2e28583faa713365412e92ef1b624b9c95c91a9082e123c1f783ed0a8e170c31d8e310c614e1e2598404a42708cc10a4d95a352484c6ca524da49a1da29c2c4e309994e0e34382b5018d4e069b690f8a6ff07848d5537d847e0b6616c81fca6eb09740f090f926da41ac9ba8d2101363d0c12f92f91d6e090455c842900a207ec9bdc4bb19154dd62278d211e854db699c9365903220cc97a535584be01e26d2cda510e54d2e226936885db0cfc915425d85da1a9412e930f83c64882986c27504a14bae8de8794a52f1d0c39c927b86e61d82936c3230e2537b698780929b6311f439f42ed84ba18f432a81e305da4dd26cac41726961012469c46f24d9144e127834b90620afa12ec63d0a2636541a5825c8db710d422683f08a0f46f46cb43f789b2140c9b2434b8d4a195431c800d1bda18ec1a582f11b36432427d9354869718ec32a8ded069636c4352863907ee216442d885f102a46f446991c90db6083428182750dbe1d8c3458467086610dc334855d24f6) (ReplayFast.packedGroup 6 0xa9c05b80f89baf15542a883ee9ba71cf43a1869d0ec1373e1d287789b8f179c1aa8dc38a92151c1f74dc187ae17bc1f7854706a936ee1f8844907da153c2f485bb09620d5267bc5e719ed36ce2f993a6915b15c44564da7a7861d326c8c5cb035108f611e81fc9b13009c14382189b0707ec1ba81fc9af708cc0fd4d738ae2133a6b6c37703fd359e19581349ac7138c3654d5b8ae249fa698c5e90bde1382695c59126b1347611c93b699ef15241f04ced8bee17e43454cdd84661942118c1df03ba0084118804c99a70f541ef826a995b0d3c0be4ca98a8e329e2f78354993f16442244c8986f64a6a643c683016e1a1263fc659089131ce374926c98c7198414d4c4f8202149435184dc8453203c97282ef0451311e1c2830924f91a462dc80730cd60664411874e85370a6c3484c398be20e94375877897a30df43af4b778ab20cbc0a9478b856a03f23c4c5490aae04ea3c3c75f0caa1e1694587608ef72ae40a946bd805a14b42044631982e051a316c6bd06f218e432a875e827b109432841398272001409e46298b7a170c26f4237812e024c15680fa845f08dc17c82168087010c117461b80864cc22bfc043263d10560219350833f010c0cf43e5808615fa1a4c04306910f860218c4e87af010c5bb43cf808610521abc04325210d56021863085cb010c1f242e386820d147f841a586aa0f1c1ab417185ca0f44171404382e247d4233861b008619646fa8629034a4f2c29783e118721a743c38785079e38346f88bd11c7a0ff48f7885b0aba4ee41eb43cf808605c432c878b0f0a1a148ee8c390d3a18ec1e743e182e230e434e80430cb237d48cc43d78f121e1c8de91d5057e132c3578ca882e305c41eb83e1008630e4319878b0f0a1a148ee8c6304d647cc24687890c9619343168c7327ba33dc030877a82e330e43c587890c96102c02186330f0a1a148ee8c6304ea47cc23393cb049a204c8ce817107f2369a0b8c63d02e2311c639c043187218cc3c587850d0a47746318c7f187218cc02193cb1b9e30e4319878b0f0a1a1413a91f308ce1e246394c7f987218cc3c587850d0a09d402191f308ce4f2c3c48e0d18e709448cb881298e302340284c698056003a624c55d08ce112a623c3411be131169f28be08c5b18b41f093c4988705645af4c3980861e2c3c286570d0a18e40f191dc8497161c1254c2fa5d60b02329cc45188e1c5c62043dd920e1a4a1e7c63d1b7505c6721865325ce385c721878b0f120f841ee83d7079e192c205863d1b8236246178e3b1bfa200c0b8885d1af60fea618c45d157130be3c4878b0c9a086c6318de104160ba46fb8e48906f119c41b4b8b84be09325a7c5e5072e4a4a479c3970ed1239e174850325fd2166081859502fd1ffe5898b9502b62e2a3f0c09f013a36923e0c6350c6e1ce40bd873a8f5b039c02746538c76391a311c7d50f4a1f921f1c27524550d4e18d85450e02084634988c711c1010e973804282e31e243c388f281a723ac39040bb91d62054127866b0e41010e1a9817101a602ec621878b0f121e14311861b0c9a192c9bf821b08164b042cf821104ea010c23386830c660f8c10488030ffe2174438881507f6140c47386531af6040427046538ca6360c3d1c34504a1194e126866926190f8e3c38e0d1c2e35cc1a28577190a094463f88190cbe4f1a108c78b0f0a010c233868880871e2c3c4864b08160d4c0b8937f188608440218e0d07c6360a108cc4301a60d4c0b8937f0f161e24325840b03c2084470b8d9107f221644368433086e327c2b991a3020238ea021cc430176034c1a9817126fe1e2c3c4864b0816188c30d859f0086216496087870ca60d142bb8c850cb631fa329c3f91ae5010e62180bb01a60d4c0b8937f258207841088787102a21b42198437089a010c3298d6d18921c5c8d1824f18e632221f1c3f90aee47da1a9c0bb04021e2c3c2862d0c360f841e7849705161a220b8c3e1017608043c58789233d034e05d817101a608043e041718c5a186c24b91f481a702ec9bf8de4817718b430d87ad092e02ec32a92c30f8207843f040bb817637847218c630c7a370a05dc17101a61e2c3c4864b0c9a18b430d87ad092e08441f083d70e2a02ec0f18c6318d209ac8d192b30c5a188c232871518861e1c30d83d7079e0d4c2cf81a70f4632b43298c38817705c43c587890c961934316861b0f5a125c1088c4307c20f5c3e081e118d2468c007826f017602f402e83e282e3034c3c4878b0c9a310c1f083dd07ae0f3c00681710f82090466987e11bc248d400987990f26206467647e19886375c10886550c721a841038ddc82e318b430d87ad092e0f841ee83d7079e318c961865502e2390c31e8dc082e318b430d87ad092e4b0c32a83d707c2318c13580d302e2356c00691ab020235b43f08c1c81a71eb46188b4f18c633dc316861b092e4b0c32a8211050e08649e881711ab6003410887890f0a3484080812f060635b49ee8c7101a6321c3698c82969f30c45a78c2f0f8130c6316861b0f5a125c1088c31169e1f04619c05703c2003a618c1e318c6468c67b483784ea36923d6c2110f5a1f040f08837169e34ac8d18c2f83c2310c1088d210202359c6e9936d1b8d20de3d687890f1619341e783dd07ae0f843e0824119a620dc12688190f32004c91a48378f16))) (q (ReplayFast.packedGroup 6 0x3245d084a119320e1c65b93f08cb7311418b81df03b2055c543829d006a0d740e7877d071629bc97283c50316242c05780e50bfe1da21d7c1d90ca6055c4c481df150e31142b281cf03b60f543128b2f0cb60ebc186831b06262ed45ef8bb10c8a2f7425686730f9e2fec36886e917b617743b38909115e497c936c6c10ec12fee0ec815703be2a1c1ae862b17f649b492f8be10d4e1d3447c8b73918e3892339c62b0c3a0f3437393c724d9196e329815703b226242b281db0ce60e1c1c2838b17422ed43e7820f0cee2f745b98be10cb6391e1ed83cd0609196e3b6865b1c812dce1ea86250ebe2dbe3a487608ce7194c0ab8b2f03be07645438565039e076c1ea862516de0a4c1508ba117ba19cc32386790cee2f3c5e987cf1ba612ac2f0875f0ed2497c9764b6f8ca6055c59781df03b22a1c1ae8c45039e20ec1e287d1015e2dac5e78b6f0c922f7a5b8c74d17c12dbe329815703b231140ef8a87039e2cbc1ae883b0fa20f140578b6b179e191c5ee92e511fa23941ea862516de1d84353870296df194c1ae81570aca07640ed925f17c222943a686ad0cc21a9c5d8923b0ffd2dae01b84ab16c7052c59fc18b01c92cbe0ec87830f022f743228bde94df00d414e8e470295194e0ed865316e6076c31283d50ebe1d844b5935c8e9318741e68727103a4f1a329c1d903b62c8c1c481df14de31143a2835f0ca62dc418d85450e921cf4597829305422cfc33b8b6e965f151418d877f03b60f6c0e783d525ca239438186a70d5a0b845a4474983b607642b2861d079a390459787790f9e07640ed8b230bca1dfc0ef8a6f039e2d8c5b782a1095a4b9442988e50e921c0a5b1c1d903b62c8c2f2877f03be29bc0e78769120a2424485925d25ca1c0c1498749167e22bc33c84a116d52cbe3bf81db03be29bc2b281d9039e1b4438088d911ca23fc972829305422cfc5b786770eca1f3a329c745188a194c39e856503b6077c53793f319ca00dc01a8b630c922cba9f9c01f0852077c0ee804e91c3015401a8ce48ca71d14315861d07b60f3432987790e26195434e87408ca707640ee88e08acb18740ec83cd03ba1c5432987790aca238637386e502711aa645388970a1d1596329862507aa1c543af81d903b61aa42b2815d02b61c6c59445658e2a18741e687790da2077c0ed8b5d0aca23840ac8a67095a12845ad867516a915962b2856e9793077c0ec8a7d05422f1a5aec1d903b62f240ac8b5c988707640ed8c4291c3077c0ec8a7d095a12845e38675177d15be0ec81db03ba2b340ac8ae08acb15bc2b281cf11c14fbe3ea818b028d1aa638a861d079a194c3bc86d10c4a0f543af83450d51497e0ab85b917c131160ec81db03ba2ba40ab8ad691c31e0418d854524bd1aa60ef81d9039e076c0ee8bc5156232145ac8b0719061dfc2dc831b0a8a1c0447088e3118e3894640867518ee178c25088ae8ca718941ea87150ebe077c0ec81cf03b607743e7877d188a4fbc5e28ab1190a2d6458385e50b721aa4150829d052632045fb86530c8a191c33c8c8318de31dc2a280370956027c45483bb0f4a062c06f46a983b62d6431283d50e2a1d7c64285b906d607645e285e5072e077458381df15621df40e793f325ca23949fa8c810d52320c3218c6f0956150c42946a98c4a0f5438a875f190a077458385450d521c0a9fac1cf25ca23340ef8e2515614fce0ec8bc50bca077458381df15621df40e7831706362fdc6418645190212b4324869318de232c2a188aea7e3038c3c6c7a50f1931160ec81db0e3a1c6462253ef83b2076c38b8c4398862f2a9f6cd7719de113c6c053eb88ba4f6c2248dfd079e0fb29f4c50b25891d4e2de8752a7cf170464453dd83a6075c0e88a5f008e2c6a9eac7d902c14f4619393cb8aa6054a9e4c5c1034d4f1e9ae8778a78b14d42ed8612811f023c6c853b989fa13fc1aa537f860636229acc407096210229a8c37505b94a169428250a6631124257844aa63f16f4232530d8f2a1f248de811902b60afa20cc41927914c0613689b6a5cf17e43bc4dc78b7a0fbc25b8dc6a5c7040c45b859325c318cc27052d588ba111294bc659252d32a625786a50c521a949ac8ca909bd4b0e27983eea583145426d52b78cae112a907c4cd241e1c82959c5c5255f17241f85293882e193a948c1df03b6024a93fc3db03b20f340ee802d026a4f9c09b522b8eda1a0a8ffc135027200b429751f7804a03128fac1d903ba00ac07f8303026947ce20591ef843619428eec1df03b247fa8d0d1a11c09473e0ef81d90052121c06251a18b2635ba8cfc2cd057d1e860ec81dd02021e828ccc7050d91465e0cb8e49836a32543ef4e478fa220ea721c5e5072e06da5f9c36b0e992c0e0ef81dd043600d402a8cc09557077c0ee8bf3160600d45554e3d8642085a6eec4b51bb9032e192831d042d032606480030195107e2e081a884e3107c011840484db09b41e982709c7711bc65a4e2780a601342a484bf06a9389615084ad0d25387e18d854502924b540714e1d813a0e4c0dc4e17803e04fa706c45d07d9380e2a78547080d0996132826705c930f61bc8c3c9bfb017c24384469bef102434386890caa30e2403d2d1100d37d601393009be3195c246844685fb00ac17e82189bcb12fc07d4043842e0e8418e80429bc30eac2fc81cc9bbb) (q (ReplayFast.packedGroup 6 0x207c5b141b18eda18ac30e83d50c4a14bc35281010e8206c426f4205806607640a385d5177e06be33a818f80662f240ec8bc7028e15bc0d68b5d0a8a0c6c0ed8b190b5a25fc0ef8a7d0aca06347128c431196230c1b580af25a2063c45286a70d561ab432f866117822e9c5de82730ffd06b61ee81d9006625fc0a381db040a06b40d785d30bae2f0c40587ce87bb0764019897f0aca076c1ea86250efa1dfc65f87cf16de2f2a0d6c1d90066051c2b7853f0a862f045dd82e70c862f240ec8bc7040a077c53e864916fa00d407280af03590b9e0ec81df14fa076c58c806b07ce2ef2102c1d903be29f425684ab178e190c5dd41af828e07640ed8033163216b40ef8a7d0ade073c45788510c2623ec406921724a2207c96581af178e19143218b7d17760a7418b8b6a835f051c0ec81db00662c642d681df14fa15bc2b283d50c4a1a3415081af0d4e1d8462188a50cbe19845de87ff040a2f041398ba706262dac1f38bba84e707640ef8a7d07b60f54139806501ca00d417381f716f909ce1ea83df04e607dc1f3864e840b07640ef8a7d03b62c641ea83df02121ad442a8ba700ca09cc0f281f716fa00d418b822c835f07640ed8b1907aa18945f98bcb0ec21afc5e0810909e100ce0a3856f03be07640e781db07aa18940ac85d914ce06bc3e7877d040a2d6c25680330ebe1d846e986a70cb20f745ae86bf0d822d5c5a185a70a7e042c4288d5124a215cc27743dd83b6051c0ac82050bb207640d787cf0efa18941ea80330ec21a9c2b7831b0a8a1bdc0ef81db14ce2d6c25681cf0c961c0c47188af0b52169c5a983e716ad00ce0ef81db028e0564533820516b612b415081d9035e1f3c3be80330bb215bc2b281cf18861cf42d58e4107ba2d7418d854510a622bc3a588e30e050f760ef81db14ce4fcc6728037006a2d443248b2c875f0f743b4428187aa189432a8dd2840b07640ed81af0f9e1df401981df028e0564533895f0bb215bc2b281dd031a1da4621873d120a242448585ab1c8249741028b5d0c8a190c4708b2c840b077c0ed8a67039e0c6c2a28703115e1d2c25092e516aa0a4c33c8b3a835f00cc0ef81db028e0564533895f0bb2159431583db03b2073c0d78b5b0cee19d4337818d16762d54064820518860a4c04e84a11a5e34dc3bf876d26ba34d43898d3316ba1be437d93d6835f076c0a3815912be07640ee81af05022d720d7c1df03b6056453384ad05421e0c2ec856f039e15140d781db12be16ac0c68b5e850319cc4058138840b076c4af83d50c4a16ac2d38b5f16ae06c66468760835f22bc0d6c8cb0d2500ce0ef81db028e0564533895f0ade15940ec83b1072e06b41c9838f0f9e2cec5a686770ce62d6c5ae84ad1c3e00d40198799165a200c10782051bbe1db4723414783b2076c1d78bc5028e32040d7839707261f3c33b8c40835f076c1d78b5903b22f145038147190206349f2836b0b720774583860d1906151418d865303be2ac42b281cf035e1f3c2f287691212242c45792e509420a4c63b8679188106be0ef8ab103b22f140e786770cea310463b82930bc6128442941918bca23ca0c7c2810e0506361ea86250f0d051e0ee83af160e183464185450636194c0ed8b5903be2ac40ec8bc5039e0f5431283df054212b40d893e50ebe1d840c7814706c60d9c0c6819118b2307496b803517ee07dc135418f940e07645e281db072e1d243e74147835e12b41508853078a063c9648146835f0a840d741b18542151418d836b0cb606be0d881af078a02bc96493ee8cb70dac2dc84ad0542151418d88530c2606b440f87d503162342306c653075e281c0ee8b0703b62d640ef8ab103b22f142b2862b07b6073c1ea8625167e183418b830d06262fdc6308c590c8a19cc64087cf095a179432d87610e2619249f286d118de16e42a18b4e8cb7077458381db16b207645e281cf0d4e1b0c3608c7927ca16cc29f8da68ca70ebc50381d9178a15940ed83d50c4a1df43bf8cbf0f9e4f9439387848c1b0ebc5b88b3f0c1a077458381db16b2077c55881d9178a15940e783d50c4a0f7c1e2927d107602bc964865b25a220246378b2f17ee00d443a8c790ca61d849f286430b7222941168c8103ca12b433080e5183a01941394b2f875e2dc459f860d165d2dc650381d9178a076c1cb838f0f9e19cc6304b3f83b60ebc5ac81d9178a0f54312836306d6316493693e4965f077458381db16b2077c55881cf078a196c3248c6e8cb74b24057854316d5194e35386bf27ca16e43a6460d83be2ac414e82a117ee191464043af8aca077c0ec81cf03b63114329815706ba2a1c4c483af0bfa1834302853f0a72150c2a28bd917b62f3c5ef865b10161f3c5978b3f25ca0a741508b850c8e2f7259fc1d9062e19245c24b2f8c560f6c0ec890b11fa1d9c36887130d4e1afc5b8480b8c5618741ed83cd0dca1efe9e387128cb707644c481db070a0e2c5da86730f9d0ebe0ec865302ae26240ef8a8706ba31142b283db039e076c1ea83af170a00d414e83170cb61f3c5978bdd0f0612b459f8385176a19cc5ef880b25ae039408387bf17624974404870308a61a9c556480b862e0a7401a81d903b60f541ef806500d2062c3ff814b04e61f4c0f2880b08a52cfe18b829d006a0f1453780af167d2cbe0ef81d9150e073c33a867717a6) (ReplayFast.packedGroup 6 0x19b42d580c907120d7c38d81b717d21d32064c7e11a2a077c0ec81db03ba46d41278467035e204c40c80c923220a1c6b28209262600d414e83ad159913be2ec84ee8adf22f445f88710f3e10cc0d7824c89df1f543dd8c950365064e0ed81df07aa0f7c0c9920904dd114e120804c832707640ed81810066051c2778cef08a6064c59980671f95159601b8c1888a713bc67781db166e019c2b284531fb915960ed8b3700ce345404e8fdc89df077c0ed92088327051c2ec8389085e07640ed81810066360467781931a2a06dc3f687f1113e1e941ee8453049a206440888b90cda0a8425693bb01c5114e0ef81d904ea123406443dd8b561c6c2bd4193806607640ed818119de36040688ccf0c7a358406dc24103f503660ec81db030200cc0ef83ed082e102c6b780d919de48249488d7700ae1e4468a40d9806607640ed81811b0218ec6c283f11a760f341ea83db07be13ec4188ab9199e004c1f684171ade138c0a38cb9039e077403280db01b209bc9418b3515ea30a460d85d30a0a064c2d681430712214a19cc2091ac90b9e18b8a6e84e71c1432541ad8e0a19320c7d1ed07f906362858ca2828f00cc0ec81db0302051c0c781ad0e4e18941ea87611b0207641ef818d24323584135825b12ed06b60a381d903b606040198d810caa1d0434e9374831f0a040a3c1d903b606040198d8d1b02051c3a38d850c3a0f340c78273178a25fc5ce8717035a2f32139c61d03b20f3438d871913122e845f181ad8ef219f440e418f83b2076c0c080331b1a36040a387471b0a18740ef83cd035a1c6c38c8a8713122f8c0d78779031e2f4a0d6c1d903b606040198d8d1b02051c3a38d850c3a077c1e68bc514fa25fc38b81af179a2efc3bc818f8cf620720a3c1d903b606040198d8d0c4a0f543af818f028e2f845e5871d06ba2fb413981ad067235a20d6c1d903be06b4546427383ba0764577898d061a0c6c5dc867317d506be13a81df03b2119c0d7418f806607640ed818103be0f54312818f0ebe363413982e717c22f2c546871d17da19dc33a83dd035e2e92173c1d90c4a0f540c7875f0066076c0c08d8d04e6360430e83cd0e8e36142298bc512fe1c5c1738bcc88a718740ec83cd0e361c644c48be305cf1de4337881c84e72f1c5ee871b17cd063e140818f028e00cc0ec81db03020f5431281dd04e60f74575898b17ce0b9c3b043dd83b219d44c2818d17ad09ce32a876d03b2076c0c0862b07b60f543a287410d3a1c4c6c282730cea2f5435682e11755063e01981d903b606040c7828108ce077c0ec83dd0cee032468a8453151a02845d2445383be07641ea86250ec2114c05089110319114e4bc935c87bb07641ea862513162dbc5f341af819206ba173c62d1766041c69d418f8e8a1cf4233803303b2076c0c0862b07b6077c3b686551b0e1d0434e8d690e26063c68a80c90cee0a1c6b28e4705e22eda0c7c1d903b606040198d8507b607641ea818f04e619dc5d186ad05c22e6a139c3db03b20f545f286ad05c22eca0c7c3db03be07641ea80a115161ab41708a7a828f00cc0ec81db0302077c4a98b191646297c0a38b25031a2ca438d8d8d0e7a19dc33a8272828f076c0ec80330302051c0c78b2884e72c540648b1d035f028468a418f8c4a0f543af86550ec2076c0ec81dd158a254c3168c8d162e2c7c0858d3a828f1a340ec81db16462c640c080331b0218ac1ed87450e3619846c68b130e7a1db432a87410d3a1c4c6c28b270d5a2c5c91d864c8067077c0ec81db0aca051c019815d02b6297c0c78b25054212b40d782730f9e0e2c1d74273835e076c0a3803302ba077c0ec815b14be063c59284ad0f06254c0e783d50c4a09cc71288cb115e16ac2d38b29163e1d7c3b08727191909ce0ed81d903ba2b144a985390a8a2c844058b26840b1c9c31c41af83b6051c019815b02ba07644a983d50c4a06bc1af835b16522c5c3168760835f00cc0a3815d02b607640ed85d70f9e175458e8681162a0e1c0ee8ac512a6174c590880b164e0c6c0ef8a5f031e2c940d6c4ad0542073c90a418f828e00cc0ad815d03b2076c0c785d70baa1f3c33a8b1c831f051c019815d02b606b40c781d903b6254c0c68b2906be16ac3bf81df14be07745628565039e22bc45388fb101a21843a681af163600dc20841af8d4e07640ed8953031a2ca40ef8a5f03ba2b141ed83d50c86191c5938b110d5a00d414e8453155a2c5a0d6c1d903ba076c56285430a8a2c6c3218b26831f00cc0ec814702ba056c0ed8953031a2ca41af877f03be297c0ee8ac50aca073c2ff84a109562c7458d86750cf2190c3e78b15164e0e2c149831b249900ce0a3856503be07640e781db07aa18942b78033163229f44bf83dd035a2d7418d818f0bfe12b42508bc7177e19d433c87870f9e2e74621839505260dac926418f828e15bc0d68b5d0a8a0c6c1ee81d903b600cc58c85ad03be29f42b281cf035e1f3c2eb88af0c26242440f92cb031e1da41d88b6b04e62eec01a864716f906be1ee81470ade06b45ae854503b2076c0198b190b5a073c10286132596207c45788e3063625fc0ef8a7d035e2efc2778677031a2e743818c43052602843558b6b01c22f041738bba89df076401983dd028e15bc0d68b5d0a8a076c58c85ad039e081445788cb178e2f243494273a596))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec640c933c974715748ed4ba181ce02425cec33f049d0f8e17483e2970b03fc7f64b7185d22dbe2ae91cc956b217c4468ab496d703fc82c4b6381fe3fe25afc79d261a22342664b5d8ae60c2a5adc2a705c92d5e13a8cae96ab024404a85cb25352d4e2f493b096a30abc15a8094969f112c22385e70b7a16725a6c091263a025a5a4c37504d52cfe0ed81df01212cee3a38720966f472c2654b3588560142599c3a90ddd2cbe1cc82e494db11645364b17991202520c9cb2f03262c5c0ad8bb0832705740c94b2f968631640ac8ba6965b0dc494d4b29867e0afa593c44b2662329a591c3a50d152c7e010821696370a9c07d4af995f23dfc1668fc0963316fc3ad4b078ec61bba57cc2cf05a63dda57ac573067e476a561c76d0ddd2afe2b98434957b08e4029441d805a107428b8406957716ec2e18448956f016c23c8459088d2ad61fe8c49099d2ace2b991ba955f14b4556c02d080d2a9628187a095370cfc97591be95170ba437a4a7185d21bc2537c3430aea4732536c45f06a929a62ce803294cf0d0c2ba91da94c333dc22548f385520a2a470c6170b39237e0c48253012d0c2e93c84cc84530c2c114408783aa021a1d6c1d507590ce60eb833885cf075c173477b8aa61dea46ec1d1169d067e02c819e8faf07543eb48d18bae237a464c05b27d522fe24e93c4917b0d6c62348b99b76111a2bfc0330afd22962a188dc90ab1e04468485386d62322336c4af0cd915be1b7856e909b0784980484b80224c4241bc65524791a461b4869090631dfc42544ef8a8a13ba408c5b917e5203632a922a8feb109496147cf80b64b523e6c659193d1e86350921e8f1716e4452465b8056196a047c37b011d1e1e01687a08f0b017c8e7474b87564b9a3a4c54b18e51c9e260878a8df717245e846f98aae4e9217bc02b05ed1b162e68c5c8d2b12d407c469386fa17143af467383c618e2336c4b107d9168e2088847101916862d186150b41196e18182188ca71504380462d85460a2a306c2950d2516ae15283a1041e0a2a17ac14905ea4b7c3e6456f8e6e0d3a277c31b0e010eb62a2831b10990d7e2dc875086730a8425686948503142c0d8c5732575064e0ab8b48828f016c22440d98a164caa064c48d256d021e2a28af8806707640ed818103be0f5431280331b020324043825b1ac20d7c0ec81db030200cc06c808704a6077c6c081930121021e04382810361021e043844d07aa0f7c19c826b006607640ed81811b020364948805b1aee0fc40f080c90c3a0f6c0ef8625079a10c427787150ae21d7c41883ad09f61de46c281470e8e18e433d8abc89df00cc0ec81db03023634140c03303b2076c0c080871b02036422692910327016c6bb800305021db41038d86810f03240ed81df010e2abc55b819314d1021e1ea83df067209ac064803303b2076c0c081df0c4a021c1afc75f1b1a06c41af83ad875a1c6c38b8ab4875b2acc38e8ac286bf06c401981d903b606046c6862507aa1d7c0648d810c3a0f343bc835f028f077c34d814686bf032401981d903b606046c081df06be051e6c28747028e2aca1afc1e107b60f541ef83cd0c72195c6bb8571106213ec363880b09b106c601981d903b606046c680c903be2ac40a3c3411ad1021e19c80d9010e0f541ef826b06be0a040a386590896196406481df03c200cc0ec81db03020f6c1ea862507be0f343b684851b0e35bc0d89219157e1d8428587410d4a20c20a3c35f050203240ef833901b2021c0ec81db030200cc6c081470c3a18bc6bb843510e61e7c12682750eda361c1d68d1501464cf455d8d65092e00bc10343ad83b2077c5b0435f86720f541ef826b019207640ed81810066051c1af828103be076c53381e107aa18941d6836b16de2aca1d6c1df03b6299c2d681dd14b617646b4824f102e46f415f88e9020e0e3c8cb435f81b200cc0ec81db0302077c1af92091aed0d7e1ea83df019200cc0ec81db03020f6c0ef8625079a064c1af85ab0b4e157c5388a6d106213ec3b0435f828e0e242ec871500661fd426281d903b606040198d810c5618741ed83cd03ba0a043b68d87040e0014015830523fd064e0a383890bb20364032803303250ce606c8065019200cc0ed814703be2a4c54f8a61071217640c9c5ad06ba39240cc40d9819200cc0ec81db030236040ef83d50c5e18941ef8cef04de097c06c846527da2a5a06cc1d903b6060401980c907be0f541378d8119de097c0ef8a93153e036438a8a6106ba16b40a385d903ba295c1ed842f0cb215ec45187e9032e041c0848a9115361b1417040d983be0f54312875f1b1a1c6c55240c9806607640ed8181028e36040ef81dd019203646bb83390006016c02f819319de3454667825f013a027c027824d08164ba440993bd1add0ce622681af8cae11220c9c05b00be33bc0688d1481b311340ef81db085e4fb404c82530126015c1f68d15013a09344098819233a21c402b8d15082e234c6b740c983b2076c0c080331b02051c0ef80c904a6096c12f8d6119de024402b805b1a2a35dc04e809f03f610cc43591910466086c19c40c9806607640ed8181028e36040ef862f0c4a03640c98d7708ca1f840328d1500ae0324667801d23ba20dc06140c98fc234540ef81d9019210d4439879f049a09d45b040c98ade1f842ec863b09de) (ReplayFast.packedGroup 6 0x9f46964aeb83aa075c0e88a5515d620961bd8089104a18840d34aeb83ae07440ea8a550c220f041de83b30c06073c0188adb286e2b841248add0b560e84153828b15b20804a0d82e506fe0ddc5778adf03ce089c40493331abe241446283450ed2318c578867715d5506e0e881d515b60c749e78adf1b27079c6af833f1b3134661b8834c9917079c68c827d1b2520960448c8a819707540e880cb0537092456e42638116506a065c26303ae07440ea8a55054e3774032808b01962b8a131c1d703a2075452a84b507a60dec1b8837f06ee03e456d8ae115de2b7c045824915c62b7433585ab15b207e46da40cb8c220f041dc81d5039e07442d583a1051619e456c82e50042032c5758adf0cc60a6c0f388cd104a098aa23c04d063e50d2a22c01f18d9510e56c8db583ce36d2a20c4bb0116172c232538da71a23da11ec31d0479505e2609416a87f0474007543d8252068c2e0811d09b550ee1bb82dca86b0dec17282ab28694eae15593aaa7ab4f54443543982d250de1b89230a86b0ab4026543386f6020c0d04aed83aa07445768adea8630ddc0d4542f89f2504a093c127001d22d646388b4a85b0e4c0db542b802e1e3a597c31d165d0d2e19f834b173950a619f881910662e7417ec1ef057d0a1614282fca84f108432754258b7617ac1aa54239f1e3f442bb8fdea8434924833905f0ae24172924d2490aee15d486d5111805604d26c6cd8d223e41bc2bb91109b1b36342ba857120d936366c69076a8172aeca05541f8b7a10e42cf48e18b762384280541da5021672a0cc35b2831506e2e581a6a8330c4442448299052242aa0bc2b501f1505634f800527d61372a09c69f09bd50461d082a905c9503e0a98134a81b1a7c27d84dca817151c59354098b76151c2f38354a7fb4ff436353eba7d60fba50fc4b30c952136510884d0cc2287aa03c4b9096e192aa02c14f28070544a00c65127ff192c159926ea7fb0de416e470f8e1e156409d813727f70e8c18253f9a6624ab422553f7834a0d3c1ce817ea7eb0db416e53f18d8619429f7ccf708b60f5c22553ed8be21d0a9f5c3f119ee137a9f2c325065219429f0c9dd13c20fd44f2538784c226d220dc41b270e192a9ebc17d0bda06129e3c1e327c14f161a08ea086731e0c19c48dd8efa2372923c1e310392af60108abc9b8f371c1f848538efe214a622c02718892fb60308bec976b01845da4ab78cae2ada112c2250446491a9dec333030d4e9619981ab030d473e0ff91cf03f54dd61b7834ca6570cfc90053259d62338c021531d83c64c4632c928a963f08e458f530d8ae645fa538c50314e11e1602f848700521e1291fc1e3247d4c1617892a0a603119c0c752fd90b6217c8de91c9270231948f44bed8cb22fb25dac65917692cde2858b37099622144469191106a31949c052f781fe41da974c0ff2121392607f907898cb0b0c15b8e48966f142c59b91e88497319416182bf105a20bc8c8881504960822632c1fd03fe086c1298c6504114b9e07f905aa5bf03fc84352d581fe422a961c5470de14a8e32b881ca4db31743ca51998d36466292fc4e318b948ee34d87050d8d48ae271869b18bb46f447682bf18ba1c8290fc57522b91fde3fb81f4a41715cc21b51ed856203ea8eec2750f4547469758d96a39f0b0c10d91c0a39b11343fe51bf863e0c128d8c00d26b9465e07f9056a1ab03fc8305049a48a47827fbcd0b254139268e881fc9c8f03fc83a4d378f32200c4198d369903166c0194abf868232023fec5730ffa2afa720d1d9236d37f628193249bef0d046174ddf8ae20d048fe4dbb912a14426d3c5731a9931061a08c4094d30f3431283d506a229a260dc00501fe306a6c6c573222d2d261568b489b0f4a8c37f4d81868a48026bbc1012091359612d92f69ac30ba409c4785880a1e142044d3784164e3c9c04d2f81fe4192677c5c319cb171c11b4b0785d22c1a639c7950f3231ca667c0ff20cd298634d8a60997f486c65cc1b9196f1ea44854ca781fe4212651c6592479298638286ca8f0b1e142438a611bf9327e8db8c6f910e31bc4464c998e0a1bb2644c27d1c7d320e2bb843499034c4c40c883325e51a4e38281ff0d961a4c3644c79868241da021d213046607f402181fa98e746f440c92f4988b124c1438df71b11306e60d865b188a1af42fb93a698df205441a92f498bb1d1462e4c618cb2482a62ec2c30d9931261bd81a0988f0b4486a4c458d7a306c060865a988714b496e483d907a2392620c79b2401306e181852d18362aba614c3330581306e10b86f90271306616882bc97f70dc40d04b4b8e022d2c207449184b6093223fc49108fe0d525dccbb905812fde12992fc97e715cc4468873260a30fa5f6c59708912ec63cc8bb097d70e841454471994211c25f4c25b17392f9e27484cc97cb040489c4be388de35325f0c0ff20f52f7e080902697bb11bc8d84bdb820203fc82f4bd9889a4b6a5ebc10f02c52f560809018907f09d441f4bd38ec21cea5e8c34104a12f3e36b84ee979b04048224bcb820243925e3c101178d01ee12f807a9793097c1274bc781fe3fda5e2c76d0e852f0e22d92969783172c0d14bbf85a645225dec0ff21012eee0268c4b00a52ee60b287dd10651eb62a785530f592ca61688b28976f0ba46c44bb58b2e112a5d9c819049d)) (q (ReplayFast.packedGroup 6 0x294c0e88ac5003a02a4636403f807e04ac041803f03aa075c065801f02de078c074837100fa059c0b680b918d9059e03e80e906e207e203ec0e906e20f4c065801f010601f401f83a303aa075c0d085ab02cd0686041807d177505be03e803f02de08f40dd81a0847b05bc00f80cb010600fc0ea81d706e207e4486816d0172003a0fcc01f0196020c0fc803e82df007c065808300fa00fc1d181d503ae03a41e9837117d6059e0b680f90c3207340b3816e81d300fc11e801f0196020c03e83a303aa073c14d81a105ca059c04780e9054e0a94026423d803e032c041807d007e0f641e8831f177608f414dc169034108f602681f9816602a40ea816f811e03a6074800e82db296452b824914b5032e041807d007e0e8c0e7837b0196007ca1a40cb87b208f41344083824600fa03ec03f0246007c01f81d503ae01f40738057121a31b203ec01f007e0754041808900fa03bca1c812b011e51149e3893717d6032a074c9370197092449c408f927e003a041c01f007e0e8c0ea81cf03ae511c0268a570b562964124943914b50106218857a807f07540e781d703a2020c01f8a55011e067404480e701de2b6c065802117d62b741248ae1165e01040e881d515be2b6c56c81f91915032e0ea803f03a2075c52a808f01162b8c0448adb01de039c041819d1266073c0b7816d15d22b8412480cb15ba2b943e283a1010a0a2c218831d279e353c6f38adf059a36a2047c1d703a2075401f8a55011e2b6c1bd8bf8811f075c0e881d5007e29544998083011e01040b68ae107720a6a047c25303f607440ea803f1266020c04780e915b62a04113837106ee2b8456f824915ba510c1dcd1ab0b55089e0d48d910b8e0fc2074c37b04d1023e0eb81d103aa00fc52a82ad054e2b6c56e824915c2020c0e881d5007e24cc00f816c810b0e845ad403f810a4c5c0478047007e021404180e9044e04a40e885c7035204741e9837b1b262e4c5cc8b8d00ba03e4a0b869509762e5c5c88403171e197c1fa8e08844f023c02383ee82e70ab413440e9811e011c04280e906ee089ca1840e984a6023c0238045007e021409481d103f20ee41b8817317522ebc5d38249173637745d5840301d10ee60478047010a06a4113cd9115d505ce1b8825303f22a040e881731b6a2df20b9c25303f22a041248db503a22dfc5bd8b831bba100c5c080e987ea33fc12c8da0811f021409483210106075c0e88031003e023c53c80e907a60dec1b8837f06ee29f454681d103ae29ec53b83a11222182c1e083bd077205bc8d58a870b560a2c38d8a7503f208040f38a81044e201c3a7416f82e605bc00740e983a2075c54281cf0352364420f94110b8e173453f8a8715122a0c6318a8d0cbe2092047c01f010a020c0e881d702522a1448881550c160ee4301816d14fa047412480e914ee01840b9837b011e2a1c0d48a7f0b8e173454184db151a131c38d8d051c3215e4227889d11e21d3a05ec55307dd021600f808303ae074404289111a4102160418321010a02f40ce81cf01de0d5c17283a103a2016408e91e31abe098e1248978817b07444bb91e2810b020c0eb81d1011224448f1408383ae0744041801d010a02f4131844501ce030c53b827505460dec5d244458106007404280bd04c607440d0837b1a59098e05e81d503ae074452a8adb0112312205ec08304a602f41bb929b0342172c96d40bd810a020c00e81d503ae074405e80e714aa047407440bd817a068a074c1d703a2098a05ec5cb0b8e02f40428083003a075c0e8811d01d2098e488800e81d3011c1f540bd810a020c0ea81d703a2295456f80e917f62b841248add0742377405e81a30b8e172c5738ae303a207541bf8aef0cd62c2447c8877034607440ea8ae50c22182c2e08ae90862114205ec1d103aa2b940eb8a55039e098c9e481a705ca2b8c2228ae90b8e173419184310d9e2bb47104085810607540eb81d100ae15fc0428a5501562b741248bfb15c102160418057010a02f2575c5c707d52a0612d825f19e502f6041805703ae074405e8bc114fd02f60e881d7010615fc02b81a106e229f41248a79017a2a0402f812903462a142e385c1150650f454384c70862386241cc8f710720b5a2bfc08300ae075c0e8857f189229da2bfd4330106015c0ea81d115b602160238bc107d9020e5758085007e020c19081d10afe01f40778357173e04746af82491b2725dc0074d5f92fe003a5cfc0850afe03bc03e8aeb007e020c0e88ba506ee2e7c696c977287d2e7e042857f15d600fc03e80ef173e2e9619081cf03a20b941d08979287d2e7e5758085008a15fc04580ef00fa019401f8611078207441e3837f1a5a2e7c5bd8b9b174a079c43c4d2d8516078ca1f4c638202136a2bfc1a103460f4c31080f8810b2bac19081d703a2021409481a103462a141e9837106fe0ddc2e385c114fa2a3453d8a83287a2a1c35a84c70e3638e42bf8e2e810b075c0e88c6314fe02142e5808314ee2bac5aa8b2d078e0f4c53e824914f20a2c08e93c698c7075c0e88c63286e29f2631c083089a02540048aeb03a2075c53b824914f216ac53a83210252318c1bb8a7b03f2364a631c1d103ae2a1453b81cf28224a6c54485c70b82198c54184db150e20962638e2881072bac0eb81d106f6209448881a10106007ca1f4af19baa) (q (ReplayFast.packedGroup 6 0xf541e6880f069e01840be489d83c64a2c32c8e2b040e386a43fc62b07b638c4389841719ba21ae31f8dae90b34a2c32c860a8f37141c0f180ff0f36202c94586591049202e30e8a688f3700b431583db07aa1894718850105c20b443cd812f23511e6e0ed81dd0f35141e1ed83cd24fe03fc6be8d53100e38d418284170a0d1e6e6298afb02122d02283cdd105e207740ef8e2d19b60fbc271879b0436082c28388008f37004c555879b057a20b441991910f96082c01d8116900f105c557479b85860b340fe8dae8adb077c0ee804d009e086c205856c8e6b10a402746cf9946209234ec7870a4a384233fc01319c6337c66d84fb189d183e0ec81dd02da04d40018b3f0f3a004c00b8cc086bb1bbc337864a82ef05dc0f0835c82ef078441b862507aa1d7c31780550c1e01740fd81ff0012000c30e81d907be0f340ee880f069e00cc119828b24fe125c09b83db07aa13440bb880b0c8a1a222e5c1df03b2172c33f869d00e629dc0518a8e8d3b077c0ec81db14c6028c52f467f83b2076c036809f00d62c4a2e5c5cb00d622722e5c1df03b62a640398a6a86bb20dc1ae4451805e07640ee8c1b0a5a04da02ac45107aa0f7c96380550afe11422b7c05d02fd1146669805503c2019c0158cbd00aa0d740ec81db079a1cd4305817d02fe15bc22842138466084a033ccd300aa000c909800919a601542e585ab03fa334c1ed83d505c2019c34e869f101d019e0f080668b9707640ee911080ab334c02a800903c20f541ef826f00b2183c367922080cf019c31c43fd889a327211ed33d03ef464c95040678c3a0f5431283df0caa09bc11e85ca80ab077c0ec805516c2180c33f846704ea019c0ed835d03ee1cd4305817d02fe0ccc2ae91fc86bb183c404880e84f305fc1a641f78d4a201a033c0550f3638046e6825303be07645b0860304ea119c90381d903ba46748c883fd041a140c6b0405580aa34a46e6827d04a6093402a8d291b9a09f440988192322082410d806719b24c4c6a8406783be077400f804c80ab0f541ef81f719a61e6c1e6862d0c3a18bc24b805504a6019c2ae8c9d066609e468a833f1a4509e60ec81db01fe05f2033c1d903b6019c0e7c0ff02fd019e01983d5079a0d3202ac25303be076c0ee805508de372413e81cf14c6019c52c41f7889a4a4413741cf84fa11bc0ec81db03ba230404f8b1500cf2ec40828d4880ab094c43f889d10b246d46d284330fc20d741c3827d04f221ac4368dc9233a0154033879280ab07640ee88c107f232ec0ef81d9039e07742058037095633440728055015e07dc1e283131755216644e81dd03b22304129844d252201ac67c8d01267a09f4409919d2322216244ec1d903b62cf404e8b1c90ff077c0ed81dd15522974535827d1b9221fc226929119f201c41f6840b274121fe1ed83d507be0f34219886d0f26041491a4867803e013a42cc2091b562c0a412c1010e69203e30e83d50c4a0f341a785990065182e30e83d50c4a0f34305480983b2076c1ea83cd0206216465646958012187431280590d29201e5878cd28f371e1c93f87358c3a0f5431283cd01fe182a367c60f0c3a189435286958b36136a308c2470c9d183e30e86250b3e172a305c34d1901180e0ef81d923ed172e01983d5079a0d3a2d1c79b0f5515fe0ef81d9004e0a1c06144db8c5618740ec83d50c5e0f34019819f069911d61a6803288a31cd43394445803a4eb220fc5c30a01100e02f80cc8783154426e43bd8a9a154c26e43b9856203f21d9c3450682416214dc5470b8a0d5211ec05900b6167a116c3c705b908ae1d1813a83f317843be82a1249d06860e68025027505e6378877882ef34e4170416f8e561d2a0b6c01f0269059e0b39087243e45520b3c0b922c615dc84440b98ae615c484840ad886216a4428807d913e15ea01fc07d024600fa041c3f5081d01fe1fa8474807f07440e9803f00fa01fc00e81d714be254c0418b1d015a50fa041c0b910fe00fc0e981d100fa01fc9ee809b0c22180c0418474817300fc018807d27ba2184308860f082101fe03e803f03a6075c0e88031017201fc52f93dd008a505c5888b2502ce2c7434a8ddd055a2c54589816d101223148c6416d87820ef4115822d04fa0964673416783a2074c308860f231a232c423840f01070fd404140ef8c220f041d98603075d03a64838768817301f409181d3007e074403e81d714be011458880ef27ba184430783c1077a00c405c820117d62c54578841110ce203c31e822c8197016c00740b983a6074458886110c1e0f041de85a30455020e0948b2080ff048c03ec03f00fa074c0ea81d1158a04c456a83a31262075c529801f0256003c0418ac7055a01fc07c86951896186425d8ad308062b3c0e68ad107ea01840bc8dff08622b5a041c01f03aa074c01f893103a22b14095807d001e075c5298083097e02e407c83d3054e2b241248acd02ee48c205cc1d303aa075c01f8a530106012400f893103a22b14095807d001e0e8c17491e30102016c0e68ad10bda17dc56b8ad30862349c6ba80b905da379a05cc27504fa4f8c6e54083803e07540e9803f12620744562812b00fa04c456a800f03ae294c5678053056216ac5648249159a4a9c30c85ed0bee03e456b8ad30806020402d83f515a210c46ff407d83a6075401f893103ae) (ReplayFast.packedGroup 6 0x35447118017260510f61ea83cd09a211d20bbc43d02ee077c1ea869500aa2d5234ac62f0c4a1f0a21ec105020207640ee86950a4a1a8c2708137000e1a8c1f6843d0c711a560bb8453020a0f6c0ec83d5079a077418281390b9711d426883ee8adb00446744507826a133e292830488a7041408081e318d10c2e68882cd1a3505de4048105820a05dc718862b07b60f54312850105c2354c168887f061605dc0828e311aa60b440ec81db01fe114466d801308a6000c0be83331139114e18580ff03c218940bb862b0a0218bc58283f1259a1192228c1df03ba007c229430b820a05dc4358e30820b04142678451118a0c2c31d8d5686170b44283410588a2041400680ff0f36202a082c695020a133c185845103b2077409a83030b9604dc174850302ee18ac3128d410ada14043678cc903be0f5400a80111a7e33a41f881e119c22d5234ac45103b2077409a830305d204dc28184cf061604140ef81db1a8215b43678cc9002233a490486948b9707640ee813505d204dc2818a5300b2018402e85cb0ada35022e5c3df079a0a2c2e58cf91b9a347c66880111c75172e1f9861d0c5e125c02a86cf0dd633646638cc10b9646ba375c3db07aa0f7c1e680150022473c67a46cfa5761e642ae8833185200ca267c4cf01fe203c26786cf106e1142367c0ff03b207740058007026e04d428182e914a5133e228880b099e07640ee860b0cb21b3c09b800724791b3e305817708a2202c6c284cf03b20f541e681dd0a06328c003834d026a00cc19f8b70899f003441b445182ee04141f9862b0c3a07640ee852f0d9e04e401582e914b203fc26784670dd6189431585010c3a114416083330066492c1f8445187aa0f3441991d908a2157423a46eb83be07747188d53183220b4419919d0f320fe4009840b009e336a267c62502ee18ac08283f303ba076430e852f0272140417484cf1c62354c60c88330f3249640098cda899f04141f981dd03b218ac30e852f0272296407f880b00120ba40bb86eb0cb2112c2ae8451099e223441a833f1b0a306469d46eb820a0fcc0ee81d90c5618742978139104a2962267c1df03b648241ed83d507be0f3416088330fba47642288d7d111247846a94451899e13342858e4509d235720bbc10507e618ac30e81d903ba05dc07f8a5702ee03fc0ec81db08a2000c003817d02fe1bac39b881c8dd705dc07f880e8cff0884104445182ee03fc40781d903ba05dc07f813505d247d42288dd127e6336c41b81e11b5e005411093be8c0701745b0445183b2077407f8135026e140c1748a5514a505de0ec81dd10161144301867f02ee04d233fc8c508a1180e22888c50c06002c460460383be077439a8a5b0c06114418186d110161a9c08283f303b20f541ef83cd03ba1c1442c81770c6a239c09b834d0516102c28186eb00661a2c2338c5107e2138c99493a10cfe354a301c1df03b2180c33c8b6094b7114440583db07be06b4937885888a3202c08283f30c5618740ec81dd0a5e1b3c09c845114b1295e52c91fe91cf0f6c0ef83df03ba013c9378650918b202c003879b9946182a367c62b0c3a0f6c0ec83cd03ba14bc182813888a34c744124177801a1b3a082c17701fe0034460810482ef0414228862b0c3a07640ed81dd11ce352452b81770f3604e409a91ff02da140c0038cd70026296c462817e94b7202c32c881c8f3705dc52b88e71a92041422883db03b20f540ee82e914b21a6c52d81370a061ba4529880b0cb2486416e8da3059a358c3cd4a5b800e4a8a52cc62b0c3a0f6c0ec83cd03ba14bc52e417794ae239c6a4845107b607641e681dd1c02296c1748a5902ee140c52ec305005604da0bbc45111ce352452b8e0114b60ba40bb4a5b83b2076c0ee813902da140c66b801303624aec6b7855d02fd05de4738a571a9211440ec81dd14b2140c09b801f19ae004c3ca91bd057a0b340bb8da294b3380430e862514a635bc2cd8573240a00ca52bc8e70c5618740ec81dd0006203c09b852f14ab002c41b4a5383b2076c0be817f06662dba499c061120f11941f848e7a4fe078c082935d101d230642c880a8f3707640ee8135026e08c6174850318cd041631586250a0204140968d48820b11440ec81dd020a03fc3cd82cd05a236e470792d9005a49fc6868135026e08c400b82e90a06337c46084cb111a20d41608333006623162ae92ba918307840ef81db03ba042c0888a5301a246ac699479b81fe1144315861d03be076431781dd0a0e383c0168135026e0ba428182bd10664764267855d033e38b468693bb19bd141e07f81d903b613a4185800302fa05fc1998ba2861707640ee813511ce04da082c3d507b60b84312862b0a0211440ed81dd0a0e361416884e9168e2bfc08283d5079a0d34019855d0615141e228850705a2383c312862b0a0204b2283c3d507b60b84312862b0a02077c0ed81dd0a0e13a47078e2d19be1e6c5658a65006e105c5a2489da5d60afa3cdc61d03be07640ed862503ba04240c58adf1a1a0564904859b1601141e0ec81db168e2eb40ac815723b5114631583db03b20f5431281dd1c0a00b428384511c6a1e6c174911101fe202c6a9889d1c62140417082d110ff35f40ed83d5079a07741a6833f15fa315c0848b428f37354c28384511c6a00b43cd887f113a203e40581d903b6)))) (q (q (ReplayFast.packedGroup 6 0x940dd813688a7009422948e782fe0dc41a748d585e20ae20e7c50b105a20cc8ce91d9039d23268f393db09c64c02462c5cd06fe4a6a460c8c11d4a3abc1688e7c9183230476682d31d01230616782cd1d1522e635086551789222621083ec90ff17bc1f684af082921ae26e8b5309c1219e34f885989f600ca412c3ed101f118420a480ba12a18f482e4809a1460d0483e480584fa4a123f0c9f5001d1f0e32c8784806700cc26e479b87e20fbc22693d88f0f381c1044737896212f4406403380664faa042c03301090a6e019829a8e6b00cca0846eb8066502a367c03327f11a760198b268d2b00cca0a467380665092317c033281118ae01993ee808700cc021447f806611fa312c03314d9187601993b88c3700cc464426580660992307c0331c4d182e0198cf68c0700cc6e345cb806632a22bfc0331b8115be01988b88adb00cc30d4415806610521f2c03307c90d26019834887c300cc1f043d780660f5a1e7c033079d141e01992ac86ab00cc1aa42e580660b9226bc03309b64ae4906800309ad136e209845707d9135ea04844a89a72c7c08e8abc8193017c064447588de4e82229c1bb198a114609b843d8642054a1efd1250c7644a21edc17113b50f562378432879b09d4678435195664a1c5ae430b8ae210d20fbc25925f1077e10d91ac83bb15c48dd41db80be37c20ecc70d1765073e9a2938a82db0964126407985a2227201ec221007a082a033c8050419015668582088067019c03c816d104a00cc26d8cfc80670f5403c8033079a05b44128055069a07640ed856e82ef00640e7405580aa01e4019833327e605dc6638d1b0022073e12c8fca82ef4fcc0bb805500f200cc19980671b36335412c824f10321ecc0ee884a82ef05b40338de880ab07840b6805503f608cc06d816d104a01e401980670c3a077c1ea862f07be0f341a68de909b6371493f8cd5235633f424b8de31a460a2c237827d01a22aa20b6c079006607640ed83d5079a0d3418581ce826707dc900407980ce04cc07f816d1bd201540ef81db0c5e01e40f091ab24ce33f40ee931f03be37bc12f8177152d01e609980ff02da019c6f4805500ce366c0ef81db24ce33f400c825900f207762278dee80f3157403381df03b210d443488730f5e1e7c03c824d04ea180c0bbc55d086a21cc3cf824d10d21ebc0ef81d903ba348c42587e119aa02845c78e2d18a22e420b6c5930b2e203a099c1df03b604cc305920900ce33f4099861d0c4a16740bb806702da366c1ea83df04de0f6c1ea81ff05c20784460416d80ce33f4305865907aa0f7c0f2826903ca019c6b483db03b60f546a282dd03162cc44ab82d3251637ca099c3cd00ce15741ed81d903ba04043c38de3026633f40b68de91a8a005c5f18d23004a04dc09a85030a4a0c142bf843d081632ca0bbc25f1bdd05b60338d690b2237ec1a28d690aba206c6a2413380ce1e1c6f1855d0266366c0b68d450026114466a413380ce1e1c6f1813319aa00542ae816d83be076c90480551bd22cfc5f180571a4504ce03387871bc604040ec81dd003e04dc229850308163514082c01b1965019e0b68177020a1e1c08081d903ba04cc015911105d211d41a88d6f00ce0ccc019859506823852033c2e906a235bc04d8cd70c3a077c317880900c2019c02c8e01092e340406884d31af6368c12c824f1532206421887b31095134e3f58e0a86a3335c1a884cf867e30ba23ac1e31a4a11d46b78e0b067e23a412f91a31a0111d602e880886a3004c6a4413389a6001c0018105020207640ed83d5079a07742678133027211d435284d7006605fc1a844758cae18e2099c177020a1e1c26980071b9211d408084c507b60f3409983051a561a8c70a84e10aba46841a182c1105e23ac32b881d1c162cec70744d3820a04041ed81d9079a07742838136899f04143c381771b9211d466b8d4900264c9c16182cd00aa07fc6d1447582ee04140ec81dd05d20bc434e813888a7077c0ee886688830b34993419f84fa470a0b6c10502020f6c0ef81d9079a077400f816d009a04dc11c84ce82ef05dc214819e86170f541e680610699067e082810107b607641e681dd033e0c2c2688139026e000c003802b060a134c31c861d101220dc32b93b08617041408083db03b20f541e681dd00660d341a788090d4a341c0018525026a4c3c182419f820a040418581050202313c3178177033e102c1ed81d903b618941ef83cd03ba110418283f1026a000c2298055169a1192229c1d903ba04e428181df03b60f541ef920904de0fec42f860f0f3a15b46644441820a18bc08081d90c4a0774015813709ae19cc23a84411012016449944418c3a189422984410b3d11d608281dd03b20404015813709ae4c3a0cfc10502020f6c0ec862f0c4a0f340ee8025026e04d4292830503c6468c0cf845300be241a185c3d5079a00cc26f86a5069d067e0ec83db020a07740808025026e14941e68135060a078c1ea84d1235611d20bbc10502020f6c0ef81d9079a07740bb8003026e04d402785030a4a0ba4182819f087a34d46888cc700261e6441988d5057a1b7418586f719b910f61ea83cd00ba172a0cfc105020205dc0ee81d9000604dc09a82e9033e11bc1f784d100660ccc2818d0f0581067e315861d03b218bc1f784fb09a210f40cf80611a06) (q (ReplayFast.packedGroup 6 0x1d443c58199112b0b4c1a289da90a7002c0068185045a16944f68971141a29141b182cd03a6056c6b5923703311d4e005800d030a18d431b8741045a1d4c4f68971141a29141b1815b1202363c1a08d6a8ea7002c0068185045a16943bf88bb12b6257c4b583650e361d3c47e92e51bf20cfc6c542b98c7e0ae2348c7e911350ae6275822d0d220ae44c989550222267a15cc22d043a087c3a982b913da044451a42b983a608b42d2877f06d61d4447e92e504f6214c16682ef066e0ae2429c6370d9a45223a9c22d0c6e1b344ad82cd22911a4611686370d9a41321b4c1e1135225541b4885302aa0cfc0328259132e26441b7834d079609a2275c63f09d518a612c8f468b9b08b44ef89ed06d6169438a86910f1626bc47d8a5d0fce01940cc44eb89d6188430a81e30b9a18a43a982cd0c3a44023a9c22d0b4a27b44ad836b0ea223ec3f3819900ca096452e89ae8c5308b431b81e30ea51736275822d0c6e078c0aa85cd059a0cfc4ad89db031618a43a9c6cd224118a60d2863703c6002c31a85c30b761ce41cf834d06de025c7a345cd83c643fa275c63f045a188430a863703c6407430e86cc845b18dc31a81e111ea29a452c86c7065229943a9822c86d326a44188954845b13ac116834514ca16f453c83690016003453f818514fa117e03288f6845b13ac53c8a650b7a29f453f8369045a173422f8065001600340c286370c52257c034891d112a23de12f8a62912b281c0068007001618d42bb8575031605646af8de1016a112c81e445f801600340c28973148e283c0ad871b08bd17361168a7914ca16f453f84eb0e321c5c50344eb94fa0da40f0825f04b243c222fc1e108bd08b61b4800b001a29e453285bd14fe061453e8a6903c225c45068a4502b608b4528871d08bf0964833422d94d223d451a8a650b7a2914005800d14f229fc0c286370c5228344b8815b1012131c51f8a590d8e0ca430a81e10dca08b43bc43698016003453c8a650b7a29fc0c28a7d0c6e18a453488f514b21b1c30a85a506d225c451a8a0d148a0d9c0ad8199101213ac3ef8569098e1c7464a8a3f14a21b943bc874b070606d44c6436994f229942de8a7f11ea117c1b48a031462056c38d84ea88bf002c0068a7914ca16f453f818514fa18dc31481e112be25ac38d84eb14f6117ca10833f04b64532275c00b001a29e453285bd14fe06145368a7c86d329f41b48a650b7a18dc53488f514b21b1c19486150b4a078427585cd05ba0f1c44a871b0e322624523838902ae1de40cc86e50fbe28e464a85df036922560f0863714d223d452c86c7065213ac2e682dd078e29f41b48a7914ca16f453f86150b4a281c4bf87170bb2056450781990ef21f7c36886e5112a281426385330a1d17362758a650b7a29a447a8a5911ee1c6c38c85cd148d23de53c8a650b7a29fc53488f514b2281c38b8a0f0b9b48ec3a544eb94fa0da4005800d14f229942de8a7f030a18dc53488f514b21b1c19486a70b9a187c30a85a503c2204447b88fb11221f9c0cc819b02120b741e384eb140e25240ab81531312073453d800b174113ae00680070016056c0ac808f1abe049450284c70a6613aa53eca650b7a18dc006862914f229643538a690b9a23d44e289bb150229f2541c823102129fe006800b14fd2a065348a650c6e23d452c86c7065218d40f08753a7ea1d4a53ec00d001629f44d98a7f86da4fda53ec9bf12ae0034005833302b61c6c0c28811210a428c47888fb066e131c64a87e7137a2cac0848937024a25dc2ec81b494f729ec7ac833f1e5929ee1a283411e4929e631b8a6911ea2964363832914ef0784a1d4a759ede0d047a94a6383c2298c8304a6d83c242a412d906694d7056c8568341210129a62e48a6591ea0fc2531c25904b63ca252fc04b24dd2956034806b136d17360f08a5914be17242e68a5494bf0dd447a863703c21b1c19482dc94bb07841364a5b8062052252aca5504d929660f0817094af175424d80ac94ab002c0f080931692025a47ac6210c2a078430e817090ab18fc7b547ff92e219ac4b145839ec63d947a98af5033115961ce85828a1b0c6438043bf81f60efc05a80b7170d0efe5c880b317fd052e298862703aa140c0a581070212303c6018c0b1822174c0ad85510f06184c60987e925960c6c0cc806510aa05220a5c5310c4e14340a58031077e30dc52c878301f603f40328ac10bbe176c5ca80b518590efe01885310c4e07542e983bf11ea184c03287e901fa2cac2b28a92877f00c43138783183e30ec612815b0aa200ec01b8c3517e22a8469e84c7077201646aa81030309052e29881d50ffe174c0a586130f060efc60f815b053d052e3f492cb1656052c1898c028fff14c430b81d5183a303c6118c3706261e0c14f814b02aa055c3e992cb0ffe1e9445f81cd185a026c05a8a9f0faf0a84071450d8a6207543c0831b14aa052c96487d111c6229c2e98c230ca614343eb4a558f021bdc28185310c4e00c442a8065158223d42ef85db172a296461680b501f5215601880fd14aa295c52c85ad0ba6296c42a8107180a00dc5484a5b984e00dc5514a59984600dc54f4a5794ae30942568a9494af00dc2548aa094ab308401b8a9c85c30f4c1ec82e094a717a41aa49338bd216ec279847f06aa0f3c94c443d826e04fc2a9843c920f) (ReplayFast.packedGroup 6 0x118a06ec22d0b8a170c1cf85830b8e047c06e81e112ae1ffc86384ff21da0b44805445f8b9e118c08f80dd03c2117c35990ec88bf0e7c2c18635001608b455d85c3023e03740f0825f136e113c22f45cf89fe08b2231c00b045a170c2e3839f0b06025c06e81e109fe173a1cfc22d0b760e7c3a7878b0b9a003411685bb285e18d40058abb08c51e2e006822d0b760e7ca1786370c6a17143a0811f01ba0784866901105a243d23a7c00d045a16ec1cf942f0016171c0c2811f01ba078482c868fa0c60b447f64583845a171c2e182ac873f18d4005822d1576171c2e285bb01ba18dc00681850e821d3c3a98a06845b4abc08f80dd045a18dc0f086cd24aa1a3c806878b073e160a3c5c68f045a18dc36680dd03c243b40f0822d0c6e1b3406e868f04be4c5479d468fa62a1a3a3a9c1e10f151a3e92a811f0d1e1acc51a474785a2431a347c11f01ba078435a8971022209b442989c48b9f3cec08f80dd03c23c341688f3088c7047c06e81e108bf430c86f82d1200d047e959868f24aa4a0434787530e8e1c54116800d12b6278c31b86cd13da037400581e113ce137c2e7846307de09b44d78853021224ec08f817f12f6056422f8f20823f037411681e303c2048c41889d9060e0cbc4f586ab0a7a047c85d82f12191214e805825f1e1920c606e822d0c3e07840a98125008e279448c84c700d23cda3a3c22d001a278c31b86cd13da03740f0928109be22ec1e88747202243d427490ea8e8f08b44ad89e301ba0784418893b021240343a3900a9063187c92c81528ea74a043a9478b87660784866833f20cd1d4e11689db12b627b406e8637001a002c31a81e113ce06143a0815b0e36419a347c0dd045a18dc006800b0c6a07842dd85c70ea6276c34781850e820cfc1a090668ea708b44f6822d0b8e256c2e189df01ba002c0f082ad135e025c33580731e711d3e31b800d001618d40f081850e825082347c9db12b627b431b800d001618d44f381850e82056c38d90848b9b15dc2c04583937604444ab4581868a281a27cc5810891037631e80dc89d73fec1669080843b20643ee816281bb495c0f0821d01ba0e7e98a826c81bb08b4275821d0c6e4acc36689ed01ba26bc12c839f262a3daa1cfc9e30d5627ac32483ee843b0874959822d09d627b400585c30b7617341cf89af012e096442a863500162aec271836b0b4a1a9c27c875111f61f9c2c145cd93ce27b431b800d001618d44ed8741030a056c38d90a8873f18dc31a836f11761ce41cf85cc89d708b495986210c2a13ac30e82b8843b037411685a512b6087495989710c8a191c4b789610a820c5445086ad27190876116895b2566037427585c3043a0f4c1e88ab924dd13ae31b86cd057108764b68963094a08b44ad92b312e20d9406e85a50c6e18d415c86a70d9a1b243a885bb065a23e410e87410e720e7c17282a5116a256210ec5bb0c6a002c55d800d11760614429821c81bb4acc06e436986fa0cee0f082af04d50ae615c82cd177d0ae681482cf2099087e81782cf20a908767fc903f20a215dc1718a0681bb08b42d2800d001618d427582b91576170c2dd833b06660da44f6895b1326277c4f3836b03a6087410f82210d1e069445d815502fe0dbc0d58097135e09647b1819908621f9440289e10f4a037478280b512311a3e11689ed0efe169431b86350e2a1ce43a788f911fa231c972827b139219dc34789e88b9b0d340aa85cc86d30cec15c85bb0b8618d40058abb09d616941b4821d043e079c15689c512ae26dc4df81d30ea626fc4e286370c6a271c39c8717034a45340aa82cd059e20c23a9c3650efe16943a989c10cee19d44d689b904fa09ec2ea849b08624b9444184728ea70d94252868f242a230c13d92d1135a1d4434082cf137210c489d42ad801607841b78a5d01260ab413543698c6e18d44d4895506ca0da43a9878b06de22ec38a87390e9e0e7c47d834d0fce05540cc48bb801a002c9fb478b8016025c7a9475380ca096452e899086770ae42dd84eb045a18dc006800b0c6a1d040c2833b132626a44aa89971346056c38d908506d30b3416783688677002c00685bb030a18d431b87410b8608b410e821f0676025c3a981e7138a255c4d989bf1176056c38d82cd21091d4e4ed89af04b229d219dc21f043a16ec11685a50ea607ac4f6895b13b60dac3c58337067522ee005800d0b76061431a86370e8216941ad833b067e0d047ff433b801600340c286350c6e1d0419d88bb0efe1e2c4b5871b0e9e37e499a478b8efe074c93e92d1242e1e2c1a28196917725c452281d302b62cac6b592368ea716ec10e821f0ea6002c00681850c6a18dc3a08abb045a22ec4f68971141a291416682d302b641ec8428a6b0ae213e483e48bb843e0874005800d0b7606142e1822d0b4a1dfc42981d306d622ec4ed89e702b61c6c3c5908511fa0cdc97248bb8efe087c10e81e3059a0b4c3a888f111f223f443d88c725ca09ec19d8a0713fe272c316809b0d1e282433c8a010baa0cf624d843108e50cee19d833d2109214e005800d0b76061431a8abb045a256c4af896b059a0b4c38d9141210a45442b984f9228d1d4e31a86370e8208b42d2838314ba01943a988530efe22ec4ad895f12d60d9416682d30e3637e499a875091771dfc11685a503a60dac93e92d1242e))) (q (ReplayFast.packedGroup 6 0x2b961be837306f2300c1c4837f1662055c57285b7180e12ec25c84af15223044604809f036e2dcc3f84ae589320df41b9837918060dfc59881570f02074c29e8add192a213c2a08c05096e2b94603453d8f02074c605853d0c261ea456e46a986fa0dcc1bc8c0307120dfc59881570f02074c1ac83d315de303457486a90fbe485c47f8c95036e026c04f8a9101f600c457a8c0b0a7a10ec4288af3093a011c6024af586fa0dcc1bc8c03071218bc14d8c0f0be23054576c71d0ed12ba61bc837d15de30341bf8b310b662bb42a38c0a8d530de41be837318060e241bf8b3102ae1e040e98359032e2ba4605853d15ba2b7c3548a9095d30de41be8aef181a0dcc601838906fe2cc40ab83d106b2151c5744aef86fa0dcc1bc8c0307120dfc59881570f02074c1ac83d30a6e06d43f68c950f52485c5778199117e213c0328c050942126c5488c0701fa2bc61f3925895df0de41be837f16620dcc6018157071206d43f788970a6e0f1c2d985ad1816303c57686170a9e30141fa85110da21b4c60a87290ef12bb61be837906fe2cc42d68c0f0b4a0d541be837306f2300c1c4837f1662055c2f385eb181a3054369921d12121fcc0da4aeb8ba217d42f485ef182a303c606871d0da61d9a574c1b50fda485c64a878103a60664574884f0a8215146028af307ce054c603804700d62a42574c49d093630141f38c0695cf1afc3894ae586fa0dcc1bc8c03071206d43f692170f52325431384990c420dfc59881d306b216dc0cc806b1522130425f84b5182230146048783117e213c60685410a86304c57986bf065e2b8e292850095c3055c0ad8b89181e17b40e64adf86b21fb490b819900ca1ea464a837d06f204442718ad907a20f4c56f8153008e4d0c6024adf8c4e15642ab854d01fa304c6028c0d008a1e045f788bf063230244248ddd05222ff256ecc030712055c0da4adb8946214490b819900ca01ac07c8a9095b32b64579810918152b66088810715ed2b5e04e829301c51abe29e86ae8d530744250809f15ad174e26385d30d512b5e2f18b38824f04740934ad58b862b4e25b8354865f1564197871295a31b643b3407f8bb601fa567c6e5269d1efe372854b0be21efa3ebc4ad0fad2b3656690d304be3cca566c25b04b23d7a565c861081d2b262579272958f1a8c28e84e0958b0db41cd82e4957b46f48ea88ed057e133435a8720955f13cc1aa4aaba3ce18bc3e74aa98cae2a8e22e856e8d2b13ec34a4aa1896a0ee254fc555151f12c41aa4a7d951e0d5201cca7d00722432196c6350ee61a0a191c32d06452a7648487f31c850cb6210832d15331a5c3274a978c6a1a5c3434a958c6a1a5c3414a8d86aa1c460068007151a1c42549c4b1151f12cc3274711801a001c09d4323865e0c8c006800702761c44197832301ba0d540068007151b17cc09a4a89896a12c44898a87806e26624d2c99b134a244c0058095132201b43318e5c807300e44a04a8583c22a141788a811d612a160f181e11d460b3473f4a81859a0bc47464a7f933a26641fa89a094fb00d401d891e94f317c439c419586c60652508c53f0a862842536c5f30a5d29ae4dc83f5137929a64b0896907ea25924b3c10b020e259a478c1e3063e23c2532c1e3237d298e0da8cb70ecd29662ef85e514811abe35783150dfd19fe0f082dc829b053424a814d0bd2186406e86170a0e17dc2f7867f0c6e003400381e3001618d409f813714c60c8413e83050732061c3a18a5894c718dc006800703c6002c31a813710620c8418283991396061c3a18a35867e0d04857467f801a001c0f1867f027e04dc3b7c399273505363b781c7000e05343b7800b106203324d4c63d229519fe31b800d001618d43a1818714c50536003800b0ede17cc0668275018a0a9c2f885e70c6e003431a89a90e861ce4199839b06e609441a691d710262064341817f2322476465785f30a06003400381e10a3e04d40a68727011647ec874867f1dd526a62f985e7001a002c47381871352298c857851f067e461c2b98a0691cf003400581a50736239a4d4c5f30bce003400581870b9a298c1a0851f140e15c4850476f8c6e00340f1800b0c6a26a43b785e70be617c451a868305520a2c1cd8743030e29942e68529211d2996294916c94c7454c2e69082946b18d43b788538be21a2a3b7c9a90c6e0034003863508123f3413e88530d161dbc2f5916d09c227442b89160935326a451a81e30c6e003400586350a06179c2f985f10d060aa4145839b0e86061c52c846f17ba26145178a010e3a05748574a599fd617347c94a359352214e0f1863510a617e40e489f791e61a0a4f4c63f1fcd26a631a868b19da17c4429497188420d5247ec3431139220e31b800d110523de16691c091eb037400384070a2e11fa478c3a5060922ee0b893e0916b27dc1fa89f291430a9414548838a9e152426e485581ba001c20384050bde11f41aa4853801a001c0f18635026e04fc418832116460c12418c00d000e078c09b939d027d1e2e21283548e9f18dc00680070a3610242f484e08b9f096400c8fdc8b8f044408589308b0712d40494463949a28d435789ec88bf18dc0f08171064e4ff21cfc00d000e002c50381591abd08b6155926e845708ac0e6411f86e60d3a06ec22d0b8617141cf858301ba117c51089c500e6) (q (ReplayFast.packedGroup 6 0x302402081930eb20a7e3858354808317841be837306f2300c1c580ad06fe2cc436887090e0a48741aa8b1912061724607889f180e056c38e8040840b0df41bc89af015a038c60a864517de06040258c0506fe2cc40e9837318061ae40c986d10e121b8c1aa8c0d0b9217142df8535180e302c60784a311a1064e1be837306f2300c1c5837f16620f441ac8713065e14c42a88af315b2302c01d831705ce0ffc548806524b21c9a071c3c701c506061bc837d135e0f1c3c1877d0f02304460a8c1301c7038c38487790e4a0812071c3c706aa1d5c3bc866f0dc218e2056c37d06f2012c602837f16620dcc601835907a6185430b8adf01c6301c0c980ad0efa30542fc85070bd630246078181086235e432b84428327185c1be837907a214ec2a085351816304c606852b15cd02b62518adf0ba2074c56d861301361ea42538b890bda17e42fb8c0f182a302438e80ac81c70de41be837318060dfc5988adf0c2e174430a804b180a074c1ac844d01c62a440c98b8907120a7c48583c30ad6184c24e8c090a0e17a460a8aed181d15ae1bc837d06e6300c1bf8b3115be185c30a8c050efa305428385eb0be230240c08c0d07ea10046b843c38c2e17441be837306f2300c1e8853b0a8214d46058c13181a2b9c2f385f10da2303c60a871d0ecd0a7e1ac83d30fd21ea40cc84a700ca026c07c419395be17440e985ed0bf217dc2f98c0f182a3024606871d0efa0e2c24e88bf0a6a22bc42287e912120d1c0cb819915a20af464d87af1055038e1bc837d06e6300c1bf8b3115be17440258c0503a60f442558193053e2bcc2a180e3171217e42fb85f3182a3024606877d07ea2b2c45340e38c2e174430a838901c6027c6048507182a1df465540e3836e1fc464a87a5109e0f0c071429f86fe0df41bc8b3106e6300c0258c0507a2064c25585d103a615ac5c48add053e1fc430287a518261f5c0718c11053a19145f7456b8ba217b42fc85f30246303c60a8c0d18021c743be838b0a6a4bb4568429f8956185c2e8861503a6027c56e8c09192a141c2f78c15181a1df429a884e8327185c04cc031006e054c579404b86fe0df41bc8b3106e6300c1e8835900960264548842506aa2b7c0c98197033201ac603829f0062054c1f38ad8853f0d641bc837d06e6300c1bf8b3100960264548842506aa2b7c0c98197033201ac603829f0ba215ac60a85f90a0e2e246048389036e12843f887a50fae2b5c608867717f915ae1ac837906fa0dcc601837f1662012c04c8a91084a0d5456f8193032e06640358c07053e17442b585ed0bd22e246048e430d521fc460987a50fae190c608456b86b20de41be837318060dfc598804b01322a44212835515be064c0cc806b180e01942e88c0f0e3a15ac2bd842f16f115ae1be837306f2300c1c588650ad324243b4429f802e0d542e88569171217b42fc85f3181e3054606838b0e3a0a7c4518865108a24241a38ad1264d15a61aa85d10712027c60483d70a0e17a46068c15181e1c7414f83ad91461ea40da429f8af2131c1f38c0a8327300c598835515be17443ef88ff192a064c2b58b88832717442f685f9181e30541c58aec81fb0554570409986fe0df41bc8b3106e6300c1ac83d3078e026457981930a6215542a4872d1826303418d829f006203f4032819b0fc61f44459429f86361e0414f8c9302aa055c0328ae1171203f4059804917fa2fbc1c382910759064e1bc837d01322bcc025837f16620dcc1ac83d306aa15a462580fd013600c40248bef062e064c43a8ad88327300c5988adf053e065c29c87df181a32540c94adf82ae056c5c485ed181d21d61e9856901fa0f9c55c456980960d541bc837d01322bcc1bf8b3106b201942b480310092039c5f7831707fe302c43a805907ce025a43ac37d06f20d641bf8b3106e6300c1e38ae103321f7c3f18c950fa221d45c485f3181a14e40a448758ba20df41b98379180615ae1c481b48ad302641e980fb00960d5402b809b00ca17441bc837d15e60dfc598837318060d6404b83e718162b6429f819b0fbe1f8c64a88910326303427884ed0d4e131c3ad8c0f0e5217b460a8b890716055c0db41938ba2300c2f985e71712064c253c389036d02661e8855715bd012e1bf837d06f22cc41b98c0307a20d641e9861f0b921d5c2e285bf180e303c0ad8ae90fc61f9490b87d10f4a012c56f8b3118162bcc04c80fd01f6015c04b40998062012443a8bee80972cc46038aeb1806303c0ad8c0b03a60264548806b094e012c5798f0b1e3e33ac29f88510ad215ac78b8f150cae4f7a025c1530062012c072829d17dd2bae56c81530df200c40238bef152201ac253829d01c92ba60cc819700d62b645488adf808e054a302c4d506fa0de457286a918120dcc601838906fe2cc40ab81d306b21fb43f99217121206640cb8aeb0c0a301439683550b9217146038c0b00d62b7c548472d8a9e155c56c460586b213541be837306f2300c1bf8b3102ae1fb490b819900ca1ea457286a918121e040e983d30a82184c25584a31522301c07c85c9091a119226ac37d06f22b943548c0906e6300c1c4837f1662055c4d783d30b4a18142d985b70b5a302c6038c0f0bd210e41aa85530a9e2bcc602831b036a1fbc3e88149006200dc54880fd01f60204058800f09aa1664397872d0c71) (ReplayFast.packedGroup 6 0x184c03587e9180e065c25b80fd180a026c04c83ba810f2cc460585b30932074c01880e318221e0c45486130f4a1fa43eb8087032d020e59880831822038e25e84b907d5020e56c83d10c4e054c01883c706b2300c0a58c0b0b6612640e9878301c601ac60384b7095e3014604811b109e22a464a886315ba2e2409280831819046e2ed85e303023032071c2a10f06302c2d98619093218840e980e301ca184c3de9217033205540ab815b01fa2e2460781250236303494785db08f630220a5cc0b0b66189c29d853f0a6630145798c0d096e12fc25e8c07152230440a58ae902ae06060928b8882972dcc3f2404b86fa0de4020804b1822049e25c8121897a0fb2071c7e9103e066406f8087813603f2025c0410c4e12641bf837d06f22cc40e983d10f06012c60785ad010e12ec25b84af1522301460485d501c6303429a83f5114e218404c840e81c70df41bc804b181e010404384af1812175425b8c0509762a441bf8b310b5a1e0c24c81d301c6304c2a088af11963892071c0410c4e18841e886bf15c62b9a043c8890081012e02086270c420dfc1be837916620dcc60180e31826021c38a87550e5230541c58121180e16dc0258c0d09a21402090c499097612bc5488c09054217841d74087808218843ad80410c32188404384fb0b31021e1be837901c6304c020808709762a4415084af1812186424c837f1662074c4d7837318060d641e38181182a0e2c2f08ae5242a2e24187831b02963002043c37d06f2038c60980410c3218844d7837f16620f1c60385b7024e1aec04384d10b3216740308181182a064c2fe854515ca2bcc5c481210236003a0c9c42f09a20dfc1be83791662301c2db87830082189c30c849903a6064c29783f308ee30242f0847083270df41b9837918060e2c1bf8b31180e16dc3c180410932074c3688193087e30242f0929483270df41bc89af103906069518778810f0df41bc8c130f06010430c8499135e0dcc6018359078e30340258c1502f21de440e867b0cfa30245fe85db070e0a5457280871712052e0918af2809714dc3c18041093218841bf837d06f22cc40e9837318060e2c0254127808218843ad40e38082188435f875b07a201043138ae706fa0de44d7812680830de41be89af06fe2cc41e880410b6616b46058c0f01c6304c2a886bf15ce2c64093c72f2479038e1be837306f2300c0718c1507160dfc59880410b5a303c2d98c0b0c5e30342fd85a509aa1b4c5c485ed06aa154c57981270e2a4f0427741278c3a2c62071c37d06f20dfc59880410b5a303c2d98c0b135e0f1c2f586730aa2154c6098af301c63044337819a81c70f1c1be837906fe2cc42d68c0f0bd61ca43bc86d10b66302c30389af06a60a545fe867d191a2c62056c70906a9012e2ee86d3115e242447187670dfa1c54353875a80830de41be804b015a060402080e30b7e0d542988c05182212a41bf8b3103a60dcc60183c7024e30541c5864b0e16152c3ad8c0d0e2a177499d40e381c60df41bc8c0f02960df41bc804b180a010460884a9015a06041bf8b3106e6300c1e8835907a60d542e485c5180e302c29d8205182a1a045fe860d11961f9c4238b2b08222b64018815282970df41b9837906fe038c233804b008202b40c0835907a60f1c0c9814b0ab2192a0a5cc0b0a62300c5988c0f02b6301460884a903a62bcc56c814b165630343f292170a96231c4288c131c4a18342ec843b152200c41df419386fa0de40258c050082304425480ad06fe2cc41b9835907a60f1c14d82e681c70df41bc804b180a010460884a9015a06041bf8b3106e6300c1ac83d3078e30240c98c0f01c6171414d835505cf30342a9814b15e5064e2df83550b7e049c34186550c961c2c3ad41278b7e1ca43bc82730eb5038e605853b0952074c0ad85d5115e184c46587e9231a3894595819917de2a4456c8065008a0ee2020c0ad03020df41bc804b180a0dfc59881d3135e0dcc60183c70082304c2a080e3182a19bc33b867517fa302424e8127032630340cd8c0f0baa14f43098b890fd22cac0928ad8833716fc3948779103a1d6a0c9c49d07ea176c453884f10c221ec207807f0062026c05082e6824f0df41bc80e3182a17141be8379135e19bc64693190eb5038e1be83790082304c056837318060e2c0c9835501c60a6c2a98c0d15e61774369921b25a613ba071c3d306fa0de40718c07015a064c1aa837318060e2c0258c050082304c2a0818106fe2cc40e989af033630342ad85dd0da64a5490d849d095624146048a9124ba1c04187831918022fbc0228aa101f6015c093419b86fa0de4605837318060e2c1bf8b3106b215345798ad903361b5460081311712055c2f28605087606dc018803701360b9e62f8a9083370e2c27788d911b623fc90b921d1656066c6048c0f00ca2b22071c0ad06fa0de4025844d05ce177407142e786fe0df41bc8b3103a602b40c0804b180a010460985410946213c47f844d06e6300c1c5921b0da6038a102c4a303a6056c38e8a570bae2b6c604861301361fa43d484a703322e2403580b51521064e1be837306f2300c1c5804b180a01046098541015a06041bf8b3103a617242df8c07181e128c38e85d72675038e606829b07d10106056818106fa0de40258c05135e19145f780e3182a081431c86710caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27bc4b985b911ba287452f89ab0622079c47b85a507ce28da47bc6610c86292a46ec53507ea127446d458f8efe03742df8a2f0b1e05d41f0835512e6287424c85b90a6a0fd446dcdbb109d234652c839714c519ae331866b14911d1e0f082b920161d1c876477b944a2614517853511b90e7e9328323000e003409b839f0ef6313a45ec69711790e7e9328007001a04dc2ac80dd07e20e7c28048bf88562dda45ec0dd03c60fa4406828b0bd222c62408354873f18dc64c415b873e056c0ab898891531da40c885dd130d229e2f6839d02f60732451c399060916d62ed92d10b691d962f28cb90ec916d60eb85350b69227e2de85e706a922465bb85591c2e17b41aa47a789de15143d342ff84be212a17cc2ff05f20b92221c6590b22110a43acefb04be3e82434c6e71b9d21962ba9049236d08763d583450439218e7098011089e034443487af26a900a6014840490a300bc10a48478b1a1f3a422c2f1041520ee20b864b0aa204b2393c4170e4d0ca691d8a6107e20de419448398012219a415d0e705a24312414c905112e14423b5c6d90ed516d625588508b6316d441485b10b662d9a414c5b516ca16e464845b58b5e16d42db8b6c815300dc05442df86f20b7a40fc1070212278a407c291006a37623f4c77d072a20ea3f2c77d24991f8e8049047059e409a3b5c3910ed51b063be85dd0db24a52194c5c90ebd0b7e19486c105bd1f7e1cb87668faf2a0c1b5460b8c16179c40747bf88ae0d52055c65927b638348f384b101551ef62f485ed019909ce38282730ca20acc123453f81f614fc15893e28f5313eca09451b8a361d6627b83548eaf024c9f380948e7f4e8c081857917d91cbe25884bf018918863108cee8e5b11ec2234727880e21fc202472586e206a2385c4bb07d91bae01580428dc7154c1aa46e180b62aa201ec01500791aee01291a28d73074c0e8857327aa30fa354c22111ed19f6271812c8a7f12d429f467b8a16132a339c655101a1a2c1548bea8ce315745ee465d8bce167a318c0270085188e1a085128c273b5c31d8ed88c1b0b94132823b03f508e642e887111a5020611c80808c0f102439f8aaa8c0b17b42fe859d0b42017c06085bd088d1806151826a8bfb17b49d345bb88124d642f485bb1c060d522e2c35b056e22f442083468b830a5c1b083c4817b155c05e443b808e10ea2dfc5e9095e0d522d2c6b51612044441c459b8bde1052138c41924b229cc13885470b8614862f7866d06a9100620b85210d46101c2008005025a24cc27044d38aa24b0a197c4e3239902ae32c861d07ce162c2244081a76e00842148ab909a6014425d93c701560204197457b878e0f4c14545798b26117422b845b00c213cc1aa856b0be617dc971456b830e05fc1b88d908a7f02dc58d453d86460bec37844f9a74e04fa276c34122fd13562cb8bed0eda2f0a264c6eb09bd128e07580c488ef164426f447198a20fc221dc2a71bc9103e462929b0b821cf21ffc2b3063e0b921f5c1090b6618c40cb43e98eda195434243c38cb213e203fc49d00fd0efe90d882904fd0eee1958246875f175c1c886d50ece4b4c380436b8b720dac0cc435f871e178c0dc432f854e03e218cc02d082e4ae48d4841d0bde11dc30e835508b60fa2173c3a90ef10b5616682d120c5081682d819b8c7a422a0c9c63d2149060631e8f28829718fc899411b85e223da07ec2f1264d038e2558543006e0c4c08392d6815301ac0838e4c8133476426440879c4a0b543eb408386d60d7a025c42507dd01061be837906e60dfc1e8835918062cc40e980410932189c0258c0b0b66052c0418a91098212fc25a8c11180a30243c1808715b2054c08d803126dd021e1be83790082020c548804b181612ec2608c110f0612d41e3835907a20dcc601837f1662052c2d98619093218840e980870c26229c3f48891032e2cac276815502ae03f460784c5171202a42cd859d0e5e111a043c37d06f201040418a91096a302425f8c05098230441bf8b310096302c2d986190932074c4d7837318060f441ac83c70bc2176c2ea85e3182a30346078b890e521efc61c877918263004368830f070a194c90a88db052a485c5fe8197016603f2041c04b00820de41be89af06fe2cc41b98c0307a20d641e38083010e180404c8c05096e12c425e8c07181230440358b0d0bc2176c2ea82a10fca30546068c0f0f4a1ca43df87d51872304c04d8c01061e03f41c2890081330f1c1ac83d106fe0de41be8373180601040258083010e2cc460585b3013203f40cb87e30fca497443b80e31822060460484af180e01ac32e88b08303010430c837906fa26bc1e883c70bc2176c2ea85e3182a30346078b890e521efc098877918263004368830f0ca5038e1ac837f06fa0de4598804b181616cc1b9804101060f1c601809901fa065c3f1889107a2021c0a584b3181217842ea8c15181e13c439486a7163102661e3835907a20dfc1bc837d06e6300c020804b0106021c30086190932188459881d3135e026c04c8c090bc2176c2ea8c15181a303c39487bf1872304c600830f070a038c60884b90cee301c0ed8bfd00d6167c14981551201038e1509214813312bc2598c07182201ac3118b0c810f2cc40a58c0b0b66189c043815315e602643c18ccb182200dc25e8c048133189c24c81d31582) (ReplayFast.packedGroup 6 0x384239844f25551e36177878c8ef70cf42d48ca08edf00c404347678902001c0058635018e130434347318902001c005828301da031a369ca3b124e28fc712896911864b44408467f8d2e078c0f0864d0c9610ac12344a3800e078c00581e1054a091c251828a8147028c4bc80a11221028e051809f122d19ce260800716e917fe00384c1097a01422c7c0070016030c25a80cc8ad30a9c145443d8aae5012077c0ef001a001c09f81e3074a04dc19081578eda0c12078c651097a1932077c5ff02ae29041cb80f114b203bc00680070e2a04fc09b83210b4a10f450243e793ae1b4c4e9438b941e1b4c5054383840e44620abc0f102ae17fc52c80ef0c6e003400381e30c6a078438a8831027e04dc19085a5060a1cec1c183c7079609ac1c583e70ad20b7c21e89da8ad30f9c0e8843d139626cc147836103221f9448483110fe6265c70e926f008a247221ec33f036a1fcc2b443e787ce283a1c5c67f087a1b4c1c58a0e887b282c12489d287cb0f9416682cf206d0f966239004873f07843f1882b03c20b343f140f181de055c1cf858f000e003409b813f064216940f18305078e0f2c33986350c6e1d0c28581e104d619fc003800d026e18dc00581e1087a431c8a182591a0e13741de83e501e23d4a21ec007001a04dc31b800b03c2096c12f90c51e62341c26e83bd07ca03c65aa80f1087919fe4e386d3138519ce31a86370e76142c00681e10ab22b9c26e91430c7a43122c7c0ef0c6e003400381e30c6a0784418813f026e0c842d283050e860f1c1e5855d0b1e4304339913104d6096c4d6467383c643e406e863504fa3ee434584950902119c2468355225a053c21b902311163b121cfc0ef001a001c0f181e1106204fc09b89cf064216941828a05078e0f2c124826b13790d1e2aa83ee82af00340038157027d0936260868282af03bc12681e3220617fc31b800d000e18d438a8831026e0c842d283050e760e0c1a381550ef6055c41881e3220629641cf87df12121fcc0dc827d118a25621a3c1e3000e003409b8321060a0f1c1c185a514b223440da8a0f0fda19fc42089ef06b60d1a126c0ef001a001c1b6824c8b1f001c33943158f3250a2126c00d0e6203bc2c7824d062a45e21f0c63f22f90c560f0863d21c1093607783150c6a18dc3a185ff14b207841f084cf0ece1e64401881910660af4160835b071220a46de900f058e0934124820c8ce7101c2ab8672849b07445d8876f049920a63cc8833057a0b3431e904e8edf09dc421942c8ecf03bc0f181e1217a18f489143e183c607841f0814d0edd0f860f08767201e078400983e11d611d9e00a801b1d1a0f861f883ef084e0f822c7c6350c6e1d0c18a85ff01de1c542cb858f03c607843b3833f141e0e5c41888290edf42f400d901e8ecf0784832801923ce3caa2c7c6350c6e1d0c2cb85ff01de078c38a84cf20ea163c13e88d11062275a2c7c6350c6e1d0c2cb80ef000e002c7c98831091a033218ac00d000e04fc31a86370b1e1d0c2ae873b0ece138c2ff80ef001a001c0f18715106204dc1908553060a2b9c1c183c707960c543b78829867e1dee50789cb04fa1d923b7c1e303c242f419f912304d6096c4d9431594b207440f181e111a206d452089d7141e293c3f78c950f0214dc92e88970a1e13344468835057a0d6c18a88490dfe09dc16790bc8b1f03bc2c74767801a1cc600382e9027d19ce06e800726b2294c20445ff81de18dc0068007001618d4418813f026e25e419085a50e76357c124897706d21a122fdc00d000e04fa2d2c1e31145163e006800706db078c131876f027d098e0068007026d03be077926506da18dc06e800d000e18d413183730e8604dc2f48559153e16fc1f64263a4ca0db406e826281df49941b683230c6e1bd431a80ef0e860dcc3458735101903be31b86f50c6a03bc1d0868a873f23144b940ef86da1cc493283230c6e1bd436881e30e2a0e7c0778a590b4a283c4b9837f101a0da439a83e7938e0e2e12489d684c71c143b040ef83c249941b682df06461b44006800700161c546af8987131e254c4bd838b0bba0dfc3b382e511fe03bc4ba82ab054a098c4bb40ef851a1df41c5941903ae03bc48882b513150e7e1b687310e2a1b441cf8007001a04dc93286370dea001c0f1800b16ee011c0628672873f0e7c520898f141e28bc50e85df0712055c1fa8535036a144444b87ee873f17ec2c7839f13fa0f9c4c0458f930e28141f3c15711a10e7e0068007001614d41cf8d5f130a0e2c1fa88290ecd0e7e29a88d10fbe055c4828a01112e0fd4288436da4ca18dc37a86d101ba003400386350e2a1cec39c8399026e15641cf85bf06da05d41f385fb0bfe163c50d8a3f131a28b429a83f510521f7a2ffc95312d217ec53489610fbe14d4414417582ea34622fdc5fb0bfd163e1b6800701ba18d431b873924ca003409b8559073e16fc36887150b720f9c2c785ff8bfe17742f0877b1425163e93286350c6e1ce437a8007001a04dc2ac839f01ba16fc1f385b903a60db43be86d103c61c542c785a5872e1f7c48487f30372026c339458f930e261446e898087cf03742df864310190db600380dd0c6a18dc39c9265001a1bd4191873b073204dc2ac839f0b7e1b44520898f14a228bc2ef81d10efe163c1a6937507a60d641b68371138e)) (q (ReplayFast.packedGroup 6 0x7845738a1104da26c44d7895713760c341b183ea81cb037c2a58323103e18dc3728acf0e56215436684fb14d900ee06f854b0be607840b882df0d861f049d186e510aa14ba01bc5f301ba152c1aa84990646001c02788bf006e27744ec895b12321bf418680691986039201bc32302aa001c027803b006e2584034891e806f17cc06e854b06aa094c03684af09720d841898499117e1f942a1817b006e01a44478955150a25944b682ef05e21b940fc897282f70d840aa890f1256248c0838783114a1f8c0bd89290b5a175492d819680770d841898007009e078c0f083af0fca12ac01d80371226243c1238107051a0d9a255c1e1111e39441668e4c875f0d8418981e313e6258448f810705320d9e67588a51e1e0bbc48040e3800e207c027894503c625644b3836727fe0acc1e8832504de1e340718a19128227cc4b0891f13ba01a408388a50f4e3c3a071c945103e25644b38367000e013c9ff832505660f44137878d075e2534496896f12c627ac14c80e2875f2514003881f009e1c540aa895912ce0d9c9ff8307064a0acc1e8826f0f1a1f9445f87810a8212ac48d890d124a24ec14c85c5127e05ec4a483af12a21cac3eb86ad129d246e0f181e1006e243c48c8107114a1e9c7878259200122960f08f1104b2400a3d3c2f10f4d1f9649e891b12ba276408388a48957255444785410f0222fc3f2890d126212ac072495583c6078475182591ca5223e0f08ea504b239523f2c2f1179d1e36003804f03c2270c4da87e5135e24dc2b68e7d1d020b3c4474367800e013c45f81e1134e26544cc8935122625543c0831b006e12ac072826d132103960f18367053201a40728e530f1a39524b3c81f23dd258e0f0892d12de01a413689c292b3192c40fc0df01ba17cc2a489708b8f171c40f895a92a710ac1aa47d7929e1f5c49849458262037a48bc91706a90f961f29133154e4302499c1e102e2251c4a6893b1282253c4a186ad07ea0f9489946fd806200ec01b899312320ac493746d78dfa0c6c36b492f8756156437381a0924f08b43284925926224dc034890c92431b2c3b048bf83ae075448645d391f204ea2d3c37f04a905462ab864a81df001c005863505064e0a06fc0df01ba22fc1aa80ef02a2048c48b41578b4e174a0a8c00d000e03bc490813b03c605441d581569243037c06e88bf06aa24843849264903f171c40f893a924303bc06f80dd117e0d540a888f9122f001c006813b0f121564a0248f983c64fea468cdd706a922fe07786370c6a17b42fc88f90e720e741b981bf0699054606f80ef01ba078c31a83c907b222fc0a889170aae23441aa4917917e0cac4634151917e0f4406f80ef01ba342447c815106a9244601c8913150e24d2481c945133e00d449248fb891a2ed2330c94b126e19844a748f98c6e18d42f685f90e8523de09e83548b8f171c4b38944917f0f441ec83c901de18dc0f18635117e17b42fc8743069a23460e1828b19d9231e19186509187153c32848bf917e037c06e8355064604f245fc00d000e0c7c09d48a38c3a1b2a06fc12701bd1c2e25f870a8cc7078491c40df81de037c420406d80da198c4db4897845a193a445c6370c6a05ac0b487429083078c31a86850d0612041d384b105160a943274811800e12c425a8051102224d2415c1e307464e6a414c3a314c91e9e18d87a6902312bc54489a48e570034005872a8fff29ac4da472b8e521cac0c247e7806a387a3f2c957135e041c49b466380da198c4ab46d384b63cda036c06d00d21b4a036c90f00da258a3f1c91b056e24723ddc0dd0d7e1d823a6c3d32535095631b863502d60952369c663124119ae10d864e83a719ac0e9466394aa01cc48a45b5896e193a155c2ab0c9d15b648a8037126d01160f181e105620114123453d86460f4c937864e81bf1db406f44c38c6e14f212ac1690e81074e4e0865f1389037e09380de82df078449389151246247c1fa8acc81bf037c19184210c95037e30c80ef075600340f18715060a1a5c3f283b70d4e05bc6f081a10136120439882e50cfe1d5412a800726b2126406e81e303c212dc32782470062074c92981a306ee0dc403284c3010e037c51d8a29142e1eec43d807e8987249c48d892b125e248c48e891f122a24641fa8661056e44c20e9c6d3098624ac487892f1246247c3c181d30b7220442ed85352785130e043896d149228a450b85b910221dfc2da416f81de0eac34b81e30c6a05bc25784b70d0e193c15281bb051505be07783ab0d2e1f9400581e102de0a8c172837b012609b2151c2a305562a4c54b416f81de0edc1d586970fca4a7c0b7816b0ada03741e981a884ab22fc261416f81de0edc35383ab02de09522d8c6970c9a192c15284b1152d0ede34b86270c6a1c4c9b9864d0cfe12c4152868684ab002c04b86971a0e055407787e5000e4d6424c81e10e2a1b4c3318255076e258c48789570ffe1f8a1dbc7d71022295447c931b125509560aa86970c4e1c5414683b705ca0d2433f83810e261b0c2d8874d11f223ec46387e710520dac52a8255122920a64b68e25121d1f9631a84b50fbe02cc343416f801a002c0b787290309198e0f08a49125e288433189c48fc72b3403687e28b8b0e142e2466380da198c56687e39eda142c7b247df83c618d425a85690d0d03863d28881118e) (q (ReplayFast.packedGroup 6 0x96412d8f0486931afc328433980fa037c06e833187ae17bc53e42458c6a1a1c26080a2832317bc429407d81be0374290807c82eb0cfc678407d82ea00dc06f80dd000e002c31a87150d161a0c1528645152a0d542e885e7045a0d8413c833107360d34172809b056a0554122807d0772022c0c84175806e037c06e800d000e17c43b8876d11e20d540ba86811ace128a0bac0dd01be17c41aa8a9701ba037c2f8835507ae4a62072c34902ea0e74072803701be18d419c868b0bde0eaa0bac39d01ca00dc0ba8349067209e41d54349873a039401b80df01ba17c43b8876d06d105d607282a5073a00dc06f80dd02ea4a6c1a483670be21dc41b4c36906a90d9e07280dd02ea0e7401b836686930e74072876d06720d24191831f06f905d61ce83d106c205d43b683b686cf0ce41b383aa82eb0f1c0ba417b82f6118c35589ea876f03741db835487d74a641aa43ab81ba001c005863506aa09341d5833183c60cc2126c481049a0ad2198c39b114109e606f86350bde0d841988278867318d431b8743045a039401b80dd06aa0ce41e383d3117a0da21dac00d0c6e00ca1b4ca65001a001c6b383b681cb07840b880e4867b1dfc3c08a4c854701f40c8c98314462a740c840e581ba0a8c072407d80fa0da40db87f10fe622044848769145e0cf4523407d930a26242d4833d086201f443e436983a20ed41cb838f145e293c52389fb09361dec190854512a1039606e80df01ca15241aa863500160f5c25e80070e6e00dc3978687231e0eda0bdc6b508c5039606e80e507a62a643b080f302f60d5219dc5ef0be21a0a0bdc17b01bd039606f80e50a9a0cec1b0836881d7001c02885ff01d61f7a19dc0df01ca153406e8635118e0b943b883eb06aa17bc19d43eb8ee218d419c839b07571a14259868a8673037419c437d8c6e2b0a13cc03701be003400585e704f10cee116833187361a2a072c0e506760cc417280df06c205ec1b4c0dd15320d521b0c0f306e608b20bac37f02e90cc6191833081cb0d84003805301ca19321b0c771078e0cec06f80dd0c6e0d84377854b0d2e0d541b3c76101e50d861e480df269e194219dc0df0e92194213cc27904590ce631b863517a50ab62f281b8854703cc93d822c84d7152425f8354845b037c31b86350bce4fb20e6c0df01ba18dc31a8a5d039a0234044822d0a9212fc1aa85e70be20ab43a1422d94ba073404683ec839b037c0e685490a96001c2a6804f0ca215242a5822d0c960f4419d41cd83c207341b4837d0c02037431a81e10d0e1a1428382a304d50ad606284951161073652e80dd001607840798355039a12e45a88dec839b03740798355006e001c0f1800b0c6a198c0e684af018a18b434341758c6e18d439c81750e75073600581e114ba03cc049837b04d60374151835481e7037c31b86350bce29e2076c3390c95028e0518985124602744e6403b92fe247404e89ca806f00dc07680df0076001c06e85f30e160ad201dc0ed0076229c01b80df0be60374005839d06aa12ec079809702d607346f083c7081d03ce06f85f301da03cc33181cc81e700dc1b3800701be17cc06e839d06aa12fc20280f30076251431b85950a5e06f41b0872906fa1bbc19182e486c3037c1ce85f3006e03741aa84bf0076165426087c106c2192a1cecdc301bd0d9e06e80df06ce00da01dc0dd01be00dc01d8367896a15fa15ac3550a9a0faa01dc0ed073a00dc1d580df024a0d9c2f980dd000e159462f82b50c1e091401d4565873a03b401b83ab075e12ae31a8686873b18d41b380df0be6037431b8743073a0d5401b84c1097e12ac1a483230c9512ae26084bf0562193a1f5c0f901ee0ac430743af83c615a21cec0df0a9217cc0cb436781da037c2f986370c6a07346f0839d0e8503b606f85f301da07e62a481978c4e1052076c03701be17cc06e8355097e130407680eb03f100ee006800b05ca0d242d38184806f037c092881f01be17cc06e86370c6a078401b819706ee0d9c191854b00760b7c1aa85650e760eac6f0873105c90d9e40f8007009e065c155d3e5280109560f18efd1dfe0bc47834197806e207c06f80dd0c6e065c1bf825511160aac9d1892106c3152c372885514d90aae01b819706fe03743b080df006e17cc0cb829b06fe207c06e86bf0352002c155940701290aae1b4864a84ab00dc4628197806e207c12a80df01ba18dc31a81a3165a1d0430583ec806f001c40f804f01be17cc06e800b03c200dc0498091032e0abc25c826b06aa0f442a58926832f0aac0cb43398646225a14cc63703c21b1c0b84197800e0a62072c1e303c2065a01bc0e5006e001c40f8299809e07e60f181e10c96065e191861081cb207c06f85f301ba03942a3835509720fb2072c81f07dd00de01b8007103e037c2f980dd00160f2c0e680e505660aa406384b306aa05ee2a5865081cb00dc06f85f30796073440f80dd0c96152c398835481c718f47444037800e207c027894503c607840aa80e3064600ec01b893d121a24c449d830906c60394129829900d212ac01c89350c8a091c152894b07a624e43c1838d12020ce42e387bb0cc1039601b81e104da24da01bc81f01c600ec06f8945006e03943e0817b0e0a0c8c003804f032e0da444b4197800e013c0f089b5135e15b4460417b81be152c1918155128a) (ReplayFast.packedGroup 6 0xd1444a82e2883300dc3a943db911e00dc0d280dd001a07847498ec70b9a0d142d0859f0bce503446083da879b223c01b81a50ada0f343a788a70a2a106450345158ae215dc83e44198a2a15b41e6874f114e223c01b81a5114a173451388a720fa4aec281841920f20fd42148a14914b00dc45842d38b02223c01b81e102e20b4c45289e7116315c42bb8808914f223c01b80dd001a07843d4858102e213ae45282d313ce1c6c3ad89ec85a716044478037034a0b4c2e684ea914b223c01b81a5140e276c2bb889585a642023a7c88f006e069400681e120f60d1450385690f5240940b888a522790f3628a856d111e00dc0d280dd001a07842d0859f0bda179c3a7940d02e222841e6907b204a225489e48a585a6276a450c1e102e200dc0d2837507ca276a1e6c88f006e06941e683450e8f18fc84043cd83c205c4003800b1402276c2378af9079a03322b6c037034a037400681e10ea6225c2d0859f0bce50340b887468a2b00dc0d2800d03c214542b685a10bce50340b888a10ea61d1e86489db0c761d1a450c01b113f18fc8154897911e00dc0d281e120b21734861456d911e00dc0d281e10ada160400d85cd20b116064478037034a17347f8456d83c215b48614515806e037431b800d0b3e145401987a909c213cc3ac842307da12e429293728a2b037401b859f111e069428a907b0ad2160228ac1e10a2a416400d8ff08a2b223c01b81a50b9908ae31b800d000e0ef428a822b026d223e01b914d006e078431e90cc8d6f1adc445c341067e42a235bd14d068a41fa359c6b30d6e483a43ec12d10eb11342718435244a4ac242ad2692572140c2338d5a80e301c40b14853837e0d5240fc4fd23cd14b6296813e902312f41aa480f80b61d5a406c10325c24f7a2d6c343057d11ee23d85ac8fcb16d48d144c18982031a3f1c657088e112423c84768fbf00dc9bc445188a204fa3ebc5c3155d1f160128dea8f830d542a5855124e91efe27984768f771bec3af837903fd0dd61ba833f068a44da1bad07906824242170c2e104df0dd413747a7831608723c6c4fb0d3e136205fc0b5017e013a1c0cd8304da05c41c04771803e014a3acc5470eb11b4e3698f6504b24392369c25f0da51db61eb8e0c8ecb0d543b0c4f72629110e3a084f708862a3c1f6475590724d8c31593768e8700dc945474188b61efa396c05f0e591cee21183ec8e73005c00c80111cf91cde2ba83451c6e33344438763102a477434547318c7a3d92395c77905161a2a2c2c25f173911de2c284768e53097c12c90ec89af367c906852915a5121620b83ef0cae121426b471585b60b92385c41700511bf679d825b1ed51b0618d81488d6b0fbc20f83ec8d5715a4653907d0ae22f8234ec1fb03fa094c16186228d33017c0ed80c9091a16f465285c1038e167233fc50b16d119c655d854f06a9198e2818aac8cc3004c316c50b09d24a0a30dc46f248518461788c888c1f142c55a460ba81a1ea428186708c0f00dc41b45ff8af64a222eac54d113d171629a86c08b830094066408d811a4dea2dfc5e30369121e02e80cc887f0d047df420f863e083a1fec27d00a90246048809304a60ff203dc18b002e01ea209c005001211748f38e0d087e1f145398e030826121c2418ce506a910fe002861b087e181a2dac00923ce38349ed85b19576153c2d6c48b06a9169e47787208b2b004c5af457f88ba076a2bec015003239522bcc32b1c7915b600d90248ad315948a38577227115962b98575228114869548be689ab15cc5f344778afa0d52229c5f7045510ae34c864c881f08ec17243bf8006002409d40e981d24aaa107c2a5041e091a1dcc395077d0ede35084d482af14cc0ab42f5861a0bd21d5c4b310210e9e1cb87648157016c055439d862217021bec0ff08a505ee271817a86d316c433f43618942203a1a6c1030af10ab61cb82ac86931a6c64c433b8d4a11da19cc55115cd0cc607f8906855317a4a0f4029892600a2151c5bd0b7d09e62a78ad4844b088411242558e0a1a6c363837914c1091637885f10ddd08b607f8136809312fc02491ec83bb001439341cd8a960d520c8c63d207d048631e8f7c81e70014004828701990396002804281c3113c0ee40df874e0e8409a403781be00dc072854b0c6e151c36586c70eaa15240f093e505b900de122803702420914070809b01be037431a8355045a064403ec1e3039900de122833901c2026c03e80e5006e03740f184b906aa03cc116825518be07340514255a4b210a41a4424581be037431a824506760d52122c25508560ce4070809b0c6a1a0c3b881e3101a00dc122918f060a0034003940e84ab01f432740e180fa037c06e8331006e037c06e800703c6002c31a80e104aa12e41aa889f0be208b413c81910d3a0e6ca2082a9056a0a2a12ac0e100fa037c06e8635067616d41aa40e180fa00dc06f80dd000e002c31a80e1056a095419d826b0c9d09560058037000e0384066828901ba0ad407780df0e2a130433b83550ba2179c1168361069a0b940aa83230545038606f80dd03c618d40708355045a0cec0c881cd873623ca070c1cd0c6a002c01b80dd03c6078424c8697101a1a0c3438771231e15ec1d7828b060a0254146836712ee26e448a89c1136e26c42f180e104aa0e3c3f8806d036e05540d3436790ea)))) (q (q (ReplayFast.packedGroup 6 0x694503806b0c6e00340f1876924361c5c36882f10daa28346c68a0b0672137a084c1e30af60e5c01b81a501ba16fc0ac8108879b003400383c1027e0f340a28142879b0f340068007078204fc0f186e707b62fac2d5842a87b70f3413c8037034a2804502800d0c6e138450380070812059c1fa89fd0aae037431a86870ee620421e6c279001a0f04003813f0642078c4188305074a050a1e0c037034a0e145038279078237845078a010c6e001c09281230812281437a89f102ce1b641ed83cd261a461a1edcf9308de42621e6c5cd0aea45ca1e0c637001a049427042798c6a09e41dac0df0d150e1601b80dd0bda167a06fc00d000e078c31a80df13ed09e601b800d000e378409b8261987204d2115c68b028b078c31a857b231e1cd434141438c6a1a2a084d29b12bd031e01b80dd0cb902fe01b85a100d606940f18d8d140e0cfc63c40a9916a27d2035c03701ba002c31a8109070a050c13a806b0152111c343868b097217ac1aa822b0b3902a60358385021200dc06e800b0bd20aa42ce822b0fc501ae0a18275070a042401b80dd0c6e00340a2859d018e11ec1de81e108720e1406e8037028609d40a2859d0212031c23d800d0c6e137427a8171079a0aa40d280070016098405f80b5101e068c03589ff13fa023c48e89db0152257a035c0dd08720e1401b814304ea05142ce8109018e11ec154880f03460784006863709ba13d40b8856d14f6277c4ad806b1231098621c8262818f10e40068637070a037401b814304ea05142ce84dd021218d43c281a5000e002c22380c704c209e425d89fd140228141aa83f509ea22820a2c00700161ef2085ca030216276a0a1c037070a050c06e85e70b3a13441da4143806e0e1408480dd0c6e00340a281430bd211e42ce83c106a9050e01b81a5028604240058635088e078422e826d13660b8c9a390c685c7096c12c8f5285bf09b44d94145806e06940a189cb070a042406e8637001a002c31a81450bd61a0433b859d088e137413c864a828b00dc0d28143140a272c1c28109111e037431b86ed0716420c3d18813232205142f484790b3a0d5444184c8828b078c88181e121962814003800b0c6a111c2048a01226a0fd410489fd04422bc47674143870a042431b800b0c6a0f6c21c84eb088e09842f683e702861bb441841438016042431a844704c218641c2888f006e03740f1832305c6190c0a18b190ebe1b1438283c7060a0b7a0a1c007081200dc0d28143006e0dd427e8719028a28fa27eca4107ea2872171c6350d050b7e1918385111e037400681e105be0ce444885c705c50f9e01b84eb0016042431a844707b6106444781e113ae0f9c38c89d50df60b7c4d681ef139113ae21c83db070a223c01b80dd0c6e00342f4859d09ba13ac4eb871913aa0f9c35f8b1887cf10e44e783db111e18dc37683e7068a420a275c037070a04242f4800d0c6e03742ce84dd079a11e41aa8551099319e4325443981ba0e142f38637006e167400683ea87b70e1401b80dd0c6e00342f5859d07b60fae268803287b70e1406e80370bd616740848637001a002c31a84dd04c2111c1f683cd801618d4258867084c300dc003838501ba1674006863709ba16ec1ba84190212078421c827907b618941e686b714f609b41308a6a87b700dc0038385001a18dc26e85bb06ea078427a81710ada4f821e6c03703c2189435b8a7b04da4e1a1c2c88f006e06941c28a07068a0f320a8c55902a10f3601b81a5070a281c20c81090c6a002c224844b111e078c83482f3137e1bec5228719148e1a044e8848d04fa3e221c2c037034a223c08482d30c6a002c224844b03c20e141e682750d02283c38b8a0d0df626cc1ed905904b641fa1edc1e303c215d43d190c521fa204c8c881e904110f361c2810905a618d4005844b111e00dc0d281e313960f342ba90fd04fa12347de43cd870a00dc0d289cb02120b4c0f1906904fa1a647c44385821218d400584490896223c01b81e308321c7438d834520d20bcc1c28681091a3e2413e89d50df626b21c2c03714a21bec4e342f3806e096c35b42d38c6e00340058635099213820f3c03701ba17a42cf4109821200dc06e8637001a079c43585ef07ae167c26f854707d5079e01b81a50b42223c0f38515140e225c31e86b683cf00dc2d081a520f6079c2b48a0683cf223c1a2907a828b00dc0d28a0d14360fd41ba4143940228bc38c8a2c821300dc06e81e1079a0424861874f0b3e185c44a4109879a0f6c4478037034a037400384eb0b42145444b8a07144e042451c840906ea11bc1fa8a15084210941aa81431312071c2e68f888287003400381ab08a1044606e83ef07e215245694109911e145406e82d30b0204244f38111028625ac94d83d307a20dec93789bf03ce268a0a1c037034a078c0838949024a4f2c0ad832b20d208844d1411193ce18dc51886cb0d9a042c0888b77118a24c2084c037034a281c44780dd03c2050c1f783f11462152425b83550be2291c38c8a45118a0b7c4b5845f021225220a1c6a7006e037400384fd27a21b0c61e8949148629140a281430e32291c61c85f113f20d541c28db118d61b4437f883d05e513ae1e6888f006e037431b800d03c200cc27984fb02e2225444b84eb0b01225601b80dd001a001c2cf85ed0bce11422b6c419111e) (q (ReplayFast.packedGroup 6 0xd43a58a0f072200ec0608a010166247425081d70bc218d4341877d0136002c25e84b913fa111c4ff8385140e16a43bd85c50a862814092893e82b300d40a8c1c7007500d601b81a5006a283c0a882e70be220c20a8c037034a00d4507800d0016001c6af803b01ba272c06680c30b1e123424a86750a0e079c6e78779141214c450383c907960a542ec8129806e06944f889cb072600ec04d806b001a001c00581e103721fbc3f887d1104e09fc1758203132e01149388a5b011d00d6006800b006e0694003803b01ba1d8c0a88035019a163c24a83550252281409b8559071504a606e803b092a027e1eb8414806b00340058037034a001c6af803b0136078c0a8809f13e20ab43f787d10fe60e5c3be81d103c20e844188283060a299409483d106460c744cb808f1416276c2a286c1073a1bcc01a89b312be24740448268813f00340058037034a001c6af83970bca1d8c01d809b01ba18d436c86d5055a281450587f30a960c8c484809f056a093405b83550bce4adc0ac4151801a002c01b81a5000e357c1cb85e50076026c65f414583e207cc31141338aa6117a084c781059e0b246c340e9828204ea050c00d000e078c9a4409f81ba001c00580cd0b1e17bc1aa408780d600dc19f880880d312a41a9403b807601a40068007010e01a406e83d710fd021e2298136807700ec03485f701ba19b405e403b8076021c03480dd08f219e4244815106a900ee043815b00d201ac01b80dd0c6e0034099803b02de0a344bc80a1077a027c0d340a180d60cdc01b8753085e002c31a80a10212112417989d1135a176437d89d5075a0f7201dc037034a03740f189cb007609f425a810909120b4c503835520de15342a980e88267056c034806b006e069406e8f950682122423c810906aa0b4c503854d0aa63e3c074ca05098e280a043c15b00d200dc0d280dd0c6e0034003800b03ce03a413c8d5f140e272c0e885d907260aa47c68f95036e345c2b88561192a508c04f886b026605141eb8f8b093212d425989fd109e2474504840d010d0aa60748037034a09e44e58069007609f425a80bf013e051213cc06902b609e401b806902de01ac2f7800d000e0d043a98f95027e0ba47fb81f104790a361a0827d1f2903a60ad806908ce00dc13a867901d204cc1ba816f051a05142f785fb05d216ac9cf8c7c851b19b4034416f80d600dc0f18c788267123c23e814481d3078c0348679006e1a042bd81e7034a037400680070016357c5038a0f141207442ec8397026616a4252828d05522474074871702dd04ce01b81a500d209d40ad8467001a001c4ff84af028a17bc04f80bf027e47e417481331f190aa63408a0f03c6463c2bd84b5087602140a289fd13e217bc2e28a04851b00dc06e865f02df1d7c506415b82de01a40ad82798cda05120b7c03700d203740ad8637001a05bc1de81a786aa12c416982a907d905be0ad80dd014202f20adc06b067e01a401b81a501ba002c31a85e90bee056c4af816f089211740d1416f806e0694035833f00d217a4503809f0bea17bc31b80bf02de17342ba8fd1033e3654545917282df01a404f80bf001a00dc0d2806b067e001c2fb85e9140e17bc09f82e91b2a3f642b99422828b03740038355092e15342ab8406817b02f41aa41098bd20ce2050c03701ba002c31a86190b3a4cc204fc637001a34c2034c06b013e0cfc034809f006e01ac0f183410ea63e5483b827d139a15ec8c7806b006e078416e8fff059a2782034c09f006e02841ba806900d60cfc1a08f9508de426a050c0a1000e14a420440a1813e01ac19f806b013e00dc03480a101ba001c1a08f95213611bc1ba84090a2e36c41aa40a181ba00dc034859f013e01ac0f181e1144e028408480bf2842202419b83350682362c7ca909b1b1e09f42b3855f139a173c9d38985036a1fb43f99217121206643b48965145e4a741d489e105160b1414683c48213037401b80690b3e0284513809f04f201ac31b800d03c6137c27083bd06aa04247ca907704fa273454a80dd006e01a42cf800d0c6e138429282e6821300dc006800700161c7438d8a2f145a30e461e87e1056e2782050c09f067e01aa034c6350016112c223827900d2175419c85eb0bda08ac2fd40698c6a002c2258447013e00dc06e800703c6078430c8459097212ec25b859d04da29ec2028375095615ec34181a705ce14940b78a6900d21ffa04fc279006e0694005863503c2280408484470896027c4e5814507820ce422c80a105bd0f06084800b0c6a112c04f85eb0d150ce601b80dd0c6e00342ce83bd06a9028612980070812002c31a844703c2116425d84b7014205ba0a2c1e10baa116425d826d123a26cc050c0a106cd027e31a800b0212112c2238037034a280413c81e303c215ec30089b3013e1a0c0a284b90ba9027e006800b006e069400385fd1abe037431b81e10bd60ea42ce83af077a2474312809f06cd0516006800b000e18d4084844b0bfa0512084c03701ba003400383c10212167c06385eb067205160a2813e8673042406e80370b3e17ac0a14109878209e406e83cd0a9a04242f88355067203742a68a9706a90ce62f88037231e0b9c1d486e5094603c2084c037034a281c500800d0016001c1e08d5f0bc6283c0a18397231e05144f8815912121fcc0844159806e) (ReplayFast.packedGroup 6 0x374047878a816b002c01d8007009a033406e808f015e0d5401b86350a321d2c345409f86f20a62026c09f01ba00ec04780af06aa01a433a848d092603bc01a803706ea00ec05a84670c6e0034376886b010e10f405f803500d600dc06e8637001a001c45f813b05d223e441483d1063a013409489110816153c63e83f90d96240c1c3885b10be4a6c3ae91bd2392171c19e817b057a082c1ad8224825300d40358037067e3a5c75092431d3d0426414865081df15242cd40bf806a01ac19f816e813f00ec0478069015e001c00580cd018602fc06e809e817f19d431b86ed01ba0d5400680070bf602841e481370aae02ce0228650815f00ec003800b02a21254066408f800e002c25984c080ff1c242e9406980760374006800700161d9c03480cd092a0d542a58559026d01a601d876701ba18d467688d0806b00ec01b81a501ba18dc0068007001600d403481090ee61dd403f876706aa023c5048675019a14644978178811f00dc0d280350c6e01a406e81090ee600ec03f876706aa134c501853113e2272c1c686d101360034003800b0c6a1a3414a8687091a079c50384df017e080c4cb808f123a02d41588d5f0bb206e409487ef06460c9492e8a0b0d5e276a047c037034a01a401d807f0c6a1a34343848d0c6e00d406e81090ee61d9c1aa84d303ce281c3c18a030da2075c25681570a32281203fc06b006e069403489f100760a0c01a81090eea1dcc31b808f02f20c8c17283590cee28243c1807f01de02cc48e81d7013605644cb81e11c4a232c46680af04521f54032825905bd05663b7926e80ff00dc0d281090d0228040478a050bb600d43b9863700d21dd40bc89f10076026c06e800d000e002c6af838f03721fc4440807f13fa15543978354811f00dc0d281090d02280433b8a09093e1e0c01a877300d227c4368803b01360374006800700161b94505830f011e357c06281d10bc60e3c13589fd0ca6150446c88e310f632544578473036e10bc2b1859f140d023e01b81a5006a04243728a0b0d02280433b8a09093e1b440068007001603bc0928353011d042601b81a500d227c401a86d1007618dc0068007001618d450786f50dde1df408483910646272c141828905ca0d640ac80b3024a030448e808f14021a0c90e8645132e22fc186890b053a4b920acc037034a283c08489cb00d218dc01a86ef0dea152c4f883910da200ec04d80dd001a001c0058d5f056a179405b921b140224243f9835e80d300d4368803b013600dc0d2800d000e002c03483b102b2282c0ad8c390262283c6af85e5197d056601a8037034a1b9c0ac8a0e82b701a401a8037034a18dc37b86ed02b61a0433a89cb052a28220adc037034a280401a86370dee1bb43b98a050a6e01a4368803b013603740068007001608444fe815b01de04dc397855706a9056e31a89cb0d0e0a44323899681df00ec01b81a50cee02cc50482a1123901a601a86d1006e069400680070016056c5078c390dce281450581a70246023c17d81f9063607543c08537006a1dd43b986d10076026c01b81a501ba272c3b3835500d2280407785db05ca0d6410889fd1106153c2ce86991406281c05f84c70a1e09ec972889a8423176c1fa807f11321442034c1d50f0200d4368803b006e06942468675016a079c504891d140e12b4034815713fa153c50141a7806e069401a815b141e1b9c5058c39140a14dc01d800d000e002c0d38137042203340618675008a1932108c0350da200ec01b81a5000e002c3408677140203145048045093e265c108850c834f00340058037034a001c6af803502b6283c3738a0b0f0230e450286d10076026c035830706420c7404789db034e0e4c4e581f98d0219dc5008a09093e0d4a0d3c5df03a206e43f78c950fa2212416588b282b700d4368803b013600dc0d28637001a001c005876302b21bb40988d5f0bca056a0acc03b006e069417480350da2026c006800700161ba450285dd02b2071c6af815b872e32fa0acc763007600dc06e8637001a002c31a815909c213742cf855108f6111c23b84b90d05056601d92dd006e069450281090ec6037400381e3001618d42ce8a070192059c6c6820d100246f40ac8355090209344208a01097a0fd44fe4159806a01ac01b81a50aa21c1c50184c7073e0aea084c763006a1b4401d8037034a037431a8275072a1d9c345848d092a079c1aa8a070bae486c482925d0e1200dc0d2803b01ba12541aa80350da218dc00680070016282c376854d09de023a01ac03b00d600dc0d280dd0c6e003431a81e1006a1d2c5078159139633b43b3868b072a0d5424680b50a62079c48e8a0703ae0a4c0ad89f1026223e4502886b060e0c8c18e942114160e2c08489da82b700dc0d280350e96283c31a81590d1600ec24681e7140e175c4e580dd19da1d9c1aa8531072a1a14035815b05e20bac101921b132e2414322925d0e02282a0adc037034a00d43a58a0f0c6a0564345803b091a079c50385d7139602d448e82930ece33b404d80dd001a0ee405f86d50f82282a0acc037034a00d401d80c1140202cc48e84a101360034003800b02b220ac47c8829011e0c8c4cb8a0b053a1f9a0acc037034a00d401d80c114021d2c507809b01ba003400389f102b2056c1aa878913fa07e4502876b276a01fa0adc037034a))) (q (ReplayFast.packedGroup 6 0xe6409a40ed84c618bc30140c783c603061a09100817f042c49f40b7859a227205ac1e102e200ec0038409132629fc1f240a9807600d400380f7272e121a047c035001a002c9eb407f83c2023a033c07f06f200dc05480b7016a019c06e863711461d6a05ac5f90bd602d205bc0b7018202fc2f98110817f02fc05b803501ba06fc48b40c1817e02dc01a80dd001a001c06381bf0dc604ea05fc0b70152019c01a80dd01820c7c05f81bf11860d52063c5f30535030631b81e3060a04c437640bf806e037431b83d1063a1b2c3ae40b7806e002c0068035015202dc362817c816f00dc08f40b5806a00dc006800b02fe061c1bf834e8153037401b83c70ebd01b601a81bf006e003400381e3001601b203fc0dd006e1d7a036c34f060a061c2f3813e80cf037401b80670ebd01a601d8035000e002c0e180c480cf019c01a80dd001a002c1bf837302fa06142f6829e80cf00dc06e875a807700dc06e80bf016e019c33683550eb600ec006800703c6152c383870e80cf019c05f80b700d202a401d8323006a0374006800703c209b403680bf001612bc2c1406780ce02fc05b8069015200ec191803501ba0034003806d86aa152c03f822c80cf02fc03480a900760c8c2338035006e003400381e3096612bc25a929f009e01b4033866b14ea3d1c1d580b524de08b409a83cb0dd2299205fc0c1000e01a405480dd017e17bc01d854b06aa12d402784b30a79030600380690152037405f85ef0076152c1aa84b5009e12bc259800b035203b404a40bf80d202a401d8323006a03740068007001618d4116813b037e05ac47c80bf266202b205fc03b064601a40548035000e08b4006813b11f21b9c0df8331080e125c259884080d300ec06e83d700d22a7a054c87f0076156406e929906aa01a603480a906e202de01a800d001606fc2f4817e816b06ac0dd88051e0902a601a8037001a001c0df8069027e0e641a7408782f6021c4f1409f863e4ffa01dc09f10fe02a404f80350c6e0034003803b045a04ec33a86ed021100ee01d809f280902a604f864a8077027c06e8035015206fc01d40a9813e0374054803d016902a604f80dd015202d6034803a8153027c06e80a90bde00ea057c3cb07a60d3a054c0dd0c6e0034003813f0b4a1bb41b48506813f00d406e8637001a001c1eb84b1084a141c1aa86ed037e0db4034408f813e0b72043c17b08c61ab4519406b84361932034c035001a002c2f485f7030d019e0e9884c809b09649d9403d806e0f241e8834e8077287c1aa4035809a00ec01e80c108ce09d405f8035006e0374006800700ce102c1eb813f026e0ba42ab8c7d08fe0dd2033c03b009a00f405b8467015209d405f8035006e001c47a837500ce140c3c3821b0442014404740678076013401e80b701821a0406e8637001a001c005813710621bb42ac82b4807b01340f18069007a019c1d0806b0a562994463830480d70134003800b007601a40e380c5054e019c1d08035006e00f42028375015202fc0d280dd001a04dc41883210ee601141728a7f0442023c1a480e70eb6068c1c04067806a00dc003803d00d21744054804d04ea02fc01d809b00d600340058635038e04fc281852b0be2147c2f38087169e019c05782f1041a25f44fd89f9100620041c481b90e3a05748ec91bd0fda426c26582bd24a2157c29d82cf059a13c2057c0bf006a01ac01b814d09d9019e05f803500d600dc4c08a1d142a27cc38e815d05e242ba01ec0a9017e00f41108429011d00f6034804d0076001c00581e1007a019c10781c71961019e01e804d054a019c388806880cf0cac52f403d80d202fc01a803b013601ac0068007133a05444ba8389007a0ba4178835f0fe604fc48485f1243a26aa01ec007001600ec0348151018a033c057840b0c2e02a40268275017e00d401b80dd001a135c1ba8067007a140c0478047026d02be4cd800b0c6a111c4ce80690ba200d401d809b00d600dc19b833f0682426c21889a3018e0e142f589751356129c65b88a88153106401a408f806a01ac01b833f278901a6026803b051209d405f803500d600dc06e800703c201a410d808f06aa2a546d8877906ea0824401885d015e1b9c32487050dca02a415b88ba815f1a5c01b863706d2192c18f840b27a605e2047c069009a00ec144803500d600dc0068007011e10141ba80af0cee191405a8a65032e02a415b93e1026604ea05ac6370a321bb2057c0370c6a1a0c32587090ef1023e01b86370c6a07842aa8647085a1524341820f02f101a606e8069064603c447b406981ba01a404783550d2e509a047c04d00760a2400681e3011e19442a587090ab20c140d0408f8c6e003400385550f12152432688f90cee1bb2034c04d00760a2406e800d000e078c00580c5011e0d5403483050a321c2409b85570ca1023e25f8a9880d30134034854b0e1220c2034c0dd0ca209ac2fd404d8c6a01343438035007600dc249837500d6013401a803b006e037431a833f06821d4c3b386870d0a119c2468507213601a4205842727420054750406988ce00dc01a875300d60d0419f83ed089a3ffc00d9322809b00d401d806b006e037431b8007001618d40f0808f00d202bc1aa804d019a071405a840906ea1a2c0bc812301de156c30e817127c20cfc1a0875305aa087a077c03b015e) (q (ReplayFast.packedGroup 6 0x1b6003863880d3001c3518101189e0c0c90886f50bd64ec4399863880cf095416e8a60807f00fc023d0970c764252022d19d23220fec8f9820a807f001c8498695107232f201ec02d0e4d00ee237937f1f0900e600380ca806f109c4a940358d4a119427d84f30cb21b3c94b400d86d6208c041400b8682471a003c039024e002c01c8619007600d401b800d000e078c31a86830d0e0b9c1d4803d03760a2c152803f02761b94078403f8072186401b886901e100f60058035006e003400382610459002e0038039008a12dc01e84bb00a200ec005803f018a037425c8619006a00dc006863507de115c230856b0b32134409f85ab0d0d011601e873b007100f601f8039006a0034005803d08ae1184022856a807b00fc01c8627007600d4006800b0c6a111c0228187007a054a022c039008a186401b80dd0c6e00341f58598808b003401f80070072189c228403f8072189c01f804507b2054a022c03b006a06f40dd803903c60a2c54b403f824a00d40de8123037618dc01f86f5008a011a029c01b059a013e1a0889c808b00e407a800704862cd201fc03b0072186401b863703c618d40bc86730d0e0a2c152842301d500e601a80dd001a00e4022804f007e385c0a78852807f00ec31a8053007e08aa029c0390642013c01a80dd001a002c0a7812306aa17ac0c3817f00fa0d5a027c04f008a00e42618153007215642ab9402809f01140068039006a0374003804f0aae0d540df8450809f00e406e804f07960f4c1ec806d06aa1564a01404f8072078c0f083bb16ee1942023c03b006a00dc0f18635037e06f4395404581ba00e42a68355007618d42f885e70be600dc00680350016061c473868a807f00e401d8035006e03740068007001600fc2a683550be6179c24388e7030d00fe01c803501ba0034003803f0aae0d540e18069008e114201fc03900ce00ec01a80dd001a001c005803f00fe0c8c2ac83550ba2023c0e18069030e121c02285eb1062001c01d8035090e022404d86370da21bd4042835906ee014c3bf80870116013c4c08a1d13fa1c641d3407f807e00e401d803501ba18dc006800b00fe1bc43768321257a06ec65287c50bd605f40428355033a053c054407f807600d4003800b013e01fc0e080cc80ff027c1d0807e813f00e403f832111f2028203fccc5006900fe01c803501ba00fc0e180bc807f00ec01f803d000e00e400580b3018900fe03e803d013600e4033803b006a055401b80dd000e15641aa85d1018e070c32284870736239c33b8ac5069e0d641b7803f0b4a1b44029877f010e022c02789dd130228744cc807f1369022e01d803502aa28bc4c289e1133a01fc4dc4087806a05544c38a4113ca26f44d0807f83a206cc1cb8311052e210a029c03b145a286c51f804f8a6a084201fc0dd00720034448403981ba00e405680530c8a00fc06388d0807f001c0f081e300720c8c02980ad00fa091c324804f006a0374006800b007e152c04f80f906aa17cc0bf808b157100fe02980390c9200e401a826307de00fc0df861c80fb00dc05740538072037402983550e12001c006803901ba014c1aa854b015a0c8c2d2813a80a702b401c8323016a02b401c803b006a00dc06e8007010e014c24388e7013e08b2029c039010e001c05f8053015a01fc01d80df00fa317c48880a30e0a39d206fc64f017f00e401d80dd0aaa0d54321832d017d031e01d8035006e001c00586350386031424388e70bd6321a05fc0dd007215541aa80ad064602d62d28710815b003401a800b015a061c06e88531bae00e2056c03901ba03b42f688d0813f179c0e64087837e00d203fc0390d4e00fc03f803901ba0d1c546407f8d4e00e4191803501ba001c3a4822d11f206fc056403f864603740068551007e0d542808ac70e2500fe01a80dd0aa20d542c48500807303dc17480ef00ce00ec01a80dd0c6e001c005863503c206fc0dd813106aa102406f82fb00721b1c2ad807f0816021c04f803f0b8e05ac0b4844b017e031c05a801b26bd031e01b81e3018e44a205ac03f007602d408382cd0d52278473a8ed908de3b82083c03703c23e8c62090f4816b44cc89e84751f8100fe01b81e303c240ac745901d201a005401f409f807203dc06e803501de06fc1aa8131085a156a01fd05518823dfa01cc0ef01ee00d40df813101be0bec36880dd06aa14c401d8067067a07842a7803902e229dc35382ab006200fc05a86d7128e250c4a0894f013e24c205ac33d007628ac4b78a3d1432293404fc5db0b72237201cc0f701be1b4406e803501de06fc1aa85310076001c098840903760e8c033863703c21b244998039075e16ac02789111182042201cc03b000e03dc07781310812019c31b86c9126600d40df80dd06aa14c40dd863503c21a1c04f8771016a317c18b8039029223043e989e1139224643d28360813f00ec00380f701de04c420480670c6e1b2449980df0da2037401a81bf06aa14c40dd83a302aa078404f83ff056600c402780f900ca067408483e5062629a40a48107182e0652084c03b27c227844f589dd063612745a540df806a03bc0dd803b006e1d2c06f803b028503de077803b006a00dc06e800d000e18d40df81bb02760d5428c874b076902260f0837b011205ca077c035006e0034003800b01da05fc0c38371069e) (ReplayFast.packedGroup 6 0xd40dc80151c9907560b981b703a6017c32c810703aa006c3ce87990c1e20cc7ab833f233d07567888f1d01920cfc2ae91de83a705cc0db81d30032017c32c8107006a00643cc8819010e47445f49182806b215c01a41d3836e05cc00c82590cb2017c3ce860f0f261ec408381d3234e11340ed41d3a05a2a6c056810720a5073632c8106838721748ec81948383006c788408b815a022a01ac5910d4a1f3401a83f6836f19640db810703823bfc78382f11aca3c120e0c659036e006408380ad037a474454d8fe6837b18f47df41b98d4a2ae401a9258836f1964083817b0352067c0d9c63d1ed906a631e8f5283471a9401ac4570b8616440d180090069069e31e9044834716443d48d2b0eb206862f89296833b18f47824197911a217c0cad38b268619ea0c9c65902b505f600a863d1cb905ce242817282f700640b7417988ba1cb42da4037806e38320b9c6590e8605c631f863d22c905ae00c816a82df09645d8416b8c7a3d7a0b4c2cd069505765d881e907f9055e0ab815b9c1a11749ed83cf028d055e02d8e0d23ce4f6c33685b0828718f4898413f8c7a3f22099c63d1fb502e631e915e816b1d543c640a387de18ac26c408b8c7e4512043c63d228501a608080068077007c007400d801a021c01f802b0cb601a413a808b0c0e00ec05180b5017204cc040865b04ea3a846ef846f26fe399a099c105017902e6848837501722f4440c881723b22af4958922b211902d605a80811d3102d608290a28147181c05a803b8116196c13a906720be416c82c803b1bbd022e32d83030056306c35e852d0bee4eba006c08b010e00ac0069065210642bc08280811d3d0036043808b001a028c01580810c7e42048568e9d020b0d0409f40a3a0ce0ecc82c802b0102055c748400d8116028c04381a5007e050c08284c50b4200ac17b80810d4e18f40ad90a90ae20d040068c5903e604ca006c2dd26a20ddc1bc8c1d16b2321412c800c82b713148428e930a2a41e400a81518a164aea082c143010e022c0518105005602040a881598d3e040442c4105a1464244080940d26ee3ffc281840b0209050e051808b010e00fc82d905920ce050c2b8850b0c364afc5db8f848287021c015905f17b6050a051c03f010e022c0518159005618f442a90a882b309c40458087005641648338e910766055e09980131fd9028e045808702ae056c0ac80a282b7021c82f81598a4649a20abc02b261609c482f90a302a3202483e813f1d31053e0138098829b00bc3934149a4f22f9a0a1c839001d04fe00a8132805300a462286471be904de1a081339bee4e4c6784129963e0f8c68e40698a4a01a2069c01b0f3102d631e907e810f02d40438607026e006c3cc863d106641fc35b919e816b02d401f80870c0e1314a1090590c0e419c1d9812920c61acc15f91db105e1ac406941298766416434d8129089a2ae48308e911fda02ec8ca40b5810e02d409980a8810b10a4042413b84e2105c0414133816a181c09980ae826f18f47fc40b58c0e417c05a813389f60ca2098d279256104a61d9843510de47549c28c5c800f001c35d4127800e1f92092c0072481048e0039310823f001c951411b800e3382088c0070889042e00392cc8213001c8d94107800e48f207cc00718c103de00391a481eb001c8f140f1800e4ad2075c0072355037e0038bf481bb001c40e40b3800e348204fc00724d5026600391a2801f001c0074087810e023c82b4087810e02cc83240878116027c075803f01ea021c04c80dc8197006c78540998132142c0cd409981be15c431e81eb01964964271809910664e0483f40cb9d2603c48e59380810f421484882f10a16032c750925909c6021c7ff40f584e2105c07a80df1d2639ec1669381106647643318d7281eb032c75040f19d2a142c6b940efa4b221d455c40ed8a164d9a075c09f015e02a427d925901be3a4c73d82f10036110206fc22101bb18f47fc811b20fd032e110908502363ffa063c63d1d3502f631e90a8813f022c05e9067007e41642b883b3013e477c82d40bfa526474c41d9370817b022c833905920c202f431d9062817b0bc482f84fb24b23fb474880131bed02d6831863b20c102ce31e90a68117022c05680af8c7e064a056c00726b902a631e909c814718fc84f408b81164192022cc750089022e045803e814307ac993409fa0b20bc461586110a064b747c2408f8c7a41c2022d3950089022e12e9060811304d46d9813a807f202c375803e808f1c1434d802f24d2022420d822f0a4e08d4023861d04a9022601792b910a219e4949404785f20b9459993a8807f011c01f880b0482022201fce970116011c84d803f1fea004c405869b0d260b0c027907a8117001c41b803e811300fc40581fd0586360c0fd869b05b206b4382907b055e1944172840b082e1dd484383490dde140c17491b907f502163b8814f0d69020e003869b0e0a20741398651063e0d7201fc083010a00fc836909920f601fc1389086810f0b346334085a0ba020c01f909924b209c427190870cf622343ce801b1fe9020e84c8083101501fe97e807e81073a5c0419097007a421c7fa8661007d020e83d906d007e020c10d88451006217403f803d210d020e836803f03fa0b0c9c0882d233a01fc843841727e204b203fcb3726864e2a03ec2f11a6d))))) (q (q (q (ReplayFast.packedGroup 6 0x98c0ea829484c7052c0458035062a0a520a5c08b0202052c0434209957249643d6841e83230404897417b80360d420a5c14b015a05ec04581910c7e2ef20c8c573113e006c31f81510c0e453a0a5c0ad011607740a5417b806a06440bd87df0c0e45ca0bdc19104c602b4045803504120034081817a8413365c8e8882d232207b44224191815a00d40c88208852b03fc00642098c0e0f820fac101119d064601a808b04c607d411482cd032107d60ee8292831b01740c64121844200543cc87f9100620644198209041607d40f782b7049d022e09080eb0115080e3cc88191006088412c80cb0406093a0fad1c503e9080e15b820a819709643cc93270ff2173c10181f48117022c00d80190196048414a86a5006613ec003863f1e350a5600a801b00320a540038e5a852b03dc78b408b8fbe022a149c63d22ad022e0658035001a0c5404542838e16457a065c035001a032c0ea8282852300940074283819600d418a800c831b007400740cb806a003409080cb0032005414181a9000e15f2065c035001a032c0c6857302a2181c4d4418d815a181c0c640cb806a04840068291015a032c0a542918e1644b2141cf4f01ee3b1a136c01900363c5a0e0c01903810486136828300360482146c63d1ce50a2e3038e76850706cc136427f8c0e3b6a136c15d04da181c05689e884db028413642799a164c12139c6071d9d09a631e826884db18f4056826884d7086c1fe42698c7e4522131c03503390986226933f07ed093631e90348487181c775422b83723f02114c1cf2701087e7ea863b1fa502863c7919105e2028442241d78a0650320eac1f103e60d2a0dcc63b1f7d06de382834923361bba0dac6071dc5049e00a8126836707c40f691ac83532ae4197925883471e740cfc85f10e6234a0cec63d2275063689f913d0c5a40920c0c57317c505be31e816e82f718fc8b8416f8c7e46020abc63d0c7e3f82011c023001d049e31e8ede819719f45ae403581f200d2052c6a50b22196400487cd024e112a051c1d71e6100d601a80a3036e109470640a3832600d605280350196028c075905e814700d4052865901463cdc083900921d2005c8e840cb814a00d479b8f9f0146032c755801101a2055c0e690e882af09f401a80a523a24c1482f8803176a1ee410f40d5a1ce18ec87240cb806a02940cf905f0153018412340a3806a02948624035806a23ec06540358196017c32c80a3006a029405440a38b221a943e6844b2662122c3eb80a28197064c05280cb176a2fb42cb80d5026602940658597176a2fb406a817b0e61032e01a80cb03aa3be2065c03503aa032a093c1a308b60fbc1eb84d881ab040c2e540a5814a02c632c8156814f0f3c70640a5814a03ac0b780b11e4206cc058816f014a017c0c086590f3a2ad428581a8814b06040b780b10cb2029477d8f2104fa2ed42338f31031a0932052c18102de19640ce8bb508ce02941218cb50a1608a2052c19d176a119c0308597030205bc058865904fa049c00881b9031a08ac12f8b8b047a204c3cf82ef233a1ed455a83f9014a029c284850501aa06d420888610fdd08ae32c826121dd06e61238ea4824f09f43cc881917164354093419d82de02c40ce81b3802e3fb20cec0b102de3e1413e819c8353041c832419d8f3220645c59060830305bc05881810f8603ac82d418182de06042428acd03a62ec20c0c6591f4218ec3a18fa2824f09f467893a5024d05be0b780eb033a05bc05881810cb2041c02f80190f3a18f455a850b214d06760b780b10f86066a0b7c1b902de08ac5da846703521964083819d04fa06340d9426181ba0eda115c16f01623be4065c0cb04fa1e6440c84911e5105be0dc822b176a119c00c8cb50a1605bc31e8fe3015a0eda115c0b103ab00640b780ad0c7e3e420dcc485016207540b5822b03722b345d88f00845708ac0dccbed03722ed2123c0ff007508ae0b7813e83ab00f4793817b1f1506e6241841d0e81049e13e87b6816313140cf81b9098a02c40cf805f006a19640ea822b024e017c32c8025001e098400b82471e79098632c8247201d08ae0ea84c50162067c02f8035067e47443ce8799103220cc16082e90456093c12f86071e7909360838f3c848f1a849b541d5806a13140cf81d50f86074a0eac0b1006a47440ea419f8326067a116d3611f41067e1168035033e3bec121c0171ee5067e058819f045a00d40e682359e7a005c807422d816200d43cc881923a208b43038fa4845b4cac058422b8cb22ad455290ee8453041c7d2422580061c9a10fc467014908463cc88192655078e2428f9a83ab121430390d6816319640aa81e301620752107c63b219107e639c8e5100263c320f4c10721ad079e30390e883c7064c0eac1d5006a19648628f31020e432c0f0c1970f3a075e00b900283ab00d424290c083a73ccc00b9004837319640aa80b0836f016c32c81b7088e112c2c58624836f016c245847b0c4a0f0a01bcfbd0f3209f440c8491228500d601a865902aa02c401a805b0cb2055401b41278c1e20d46cb40b180b611749ed866d028e049c0588756806f11749ed866d028e0f0c407803701f708dc3a680fa806f196422e81470b16016c1e1803682e71e743074035836e074c0ea817300be196408381b900361e6401a88331ea2365c7b441b99e2e) (ReplayFast.packedGroup 6 0x40ec8118d4b1a8e50a497d87dd10e247640b181651a26320c95885b70bc6126c29988da82530e5489b82cd069609640c64067a0620a04896404da47e069c1a9831b004e013481d9023068204140948e82809b009c026821904ea05b42e7806682db009c10b821b043209d400d9137059a05b40c6c14f1ec105b612c87f702d9013617483d907d60134033c14f004e3d34082818d1cad0136013804d0c7e44cc033818d1d89019e9a091d500ce4ac21f5c01b088244da1ecd15d225a01341ec4353834e0d4c1f3d03321a2458c89782cd0682144c12c814f1eb90df631e916886a7069c91f837d001a3624174831b004e0dd41a9902320620a64474805704b23c4a1ecc14f1eb50d4e1a9923f034e0c6c1be800d02ce0e561f08281029e3d321bec18d06f90d4e0d3903b247e0c6c89b82cd029e02047b0825906960df4848431ba1b2433c2b88d8905d2430405dc34124c620cc4178871086a02ec86941a7a6fe069a140c0d32851069e91f83a70502003418d8359034e009c04d801b0f3220641a987aa86b3412c00d87992852451a18dd23f074e417ca1090eb068a4024013800f00ae206c79b4281a47e0e9c14083d8851f15cc174850b1a861ae461f8c4d1616119c2368885110e31d440a86df0dba18fc3b1877d072a151418d86890e060ffc46c88e506b223fc9728769051e1eaa140c287001a34746c482e907ce15cc131829b0502454c81683e1029e3d5a1f3c127099e15940a8913e87b30e9c91f9421050e34741ec42c7804e0a6402b92fb0a160b1a1ecc027013205f40a882c687af430c87190e10a1629ba1bec1bb247e009c1eb837d029e0f621f1c63d23090f8612c87a687bb0b342d64357868a0e22033c4e300cd061e16d86cc82ff061c1ab817e87b716741d8c05f0c32122c9cc437d8762166430b837c87b306ec02e92bd0e4a05fa1ebc6150c3e14bc22843d39f4a09747d043d18176221a1e7d2cf21a500be01790da879b3ccc56687a684ab4c5491d82550ebd091e02e82468797433c803827100263aa21e4d00500263a9a153c2a719490f1e1a090d307123cca130c4fb04c24d8a1e2d2291d510eae080829080671a8c081803309e60eac90885890eca0f062308888875714741d58824877b438c8788e131e7d0eee319883311de0b045838722877322b41dac4e30f350ec62f385990c3e14ba117c10f236d019e11780668523017c14843af868204a21d6d38919890a8e25d82a30f890eae21087588753004c1a843a7804e017400743a3a81a437a1cfd1eb21bd0e7611c88188737438c30890e08733009c078439781d606a4006438b87163aca1c9c44f002e4c8a1c8d3a1251a4c8a1c6d30904890e2e009901087134f345e4438780be11ec9114385802203b21c0c25f06824eec5d9437f868615d48f04379a19218ec863437390be0fda1b8c1030b261ea21b7d25f236d0db6877863b21e50dae31d8f3a86d3403c832881b1e790d861a2886486bf005c31642c7a01e43dc8328f3d058e0d762ba881a869f005c79d42cb82fa1e62163d0f7068a4192153d3970f89088e9a990b8841b4ac4101c57109c61b6a096c12d09c64da4226879d250621cc281843308ce48320f6c2590a2502861ae8eaa808f07b4050402f817e09c40238eab054e3cdc0088dad005e1e743c7879510e6235c8c891bd082e201c6cf8aad21d24024233850305e203f442282c70596384c36f820d1832088c45587e8805f02fc02390b7005e4ae423382711d560a9c79b80112646113c8724047829a09c405f82a706be0d3c00a82210c7e080c3c78f672322011c4228f68869f02fc1a78e5b068209644748513100e2a02153c0df054d0d7e05f835b8c7a4462153c42f04e202fc006814d054e3aac85b835b017e0d76009900886b702fc10891d11f3e310c874434f9d76022c77642a7885e00340a6834f04e202fc75d808b1dda0a9c438942886a7096c36980991fb50d3e3869428868f0bc4615433d8686219219cc63d22250cde31e90b48663397431d8e5e865f15dc1a2881a865b15dc1a287ea8623096c3d542cf859e0b34188432ba2fa18ec8bc4329802e4002192c0a51a550c8e31d913a86430ba49d9431f80360c7616688fc862f3eb40458f9c86270c4c00980171ca90c4e74080111e210a6e14d8e81002a400a14dc01b053507e678780111cfd05f60fc873902f90c4616890ba859f4004167901c861f09f4125430785e20c1c11e430d91d20c1e12991ce85f709f41a0824a85f30be4734801b1cc90be600a80131ee50bde76180111e950bce1768e61002e3a32176c01100263c720f6c2f103da07cc62d884485cf3a8c009900085cb403431d900a85bf0d0c2bb8bb885bb0bc48e742d99efe18ec7be42d581fa4e3c42242bb9762161c1fe42ab83fa4eac0ff40bfa616100405f812d05561a5c15d42ab817e1a5c15542d3906620641a092f28593119c68942c589e6110a15ec69b0d2504ee25a853e808f011c09d42bb89e6146a15ac5c90f750ace2c9880c8563116c1f8408b83ca022a0e8c1d116710ab61748343191e344a155d20d26d2123c3eb812c855318f489242a7a696320a152c63d20350a8609b8fa6853f18f487f429d8c0e432a14dc0131d490a662b9833f05da36dc41f8bb8852f00541a8426383aa0c520a5c2590695022e0a5808b006a)) (q (ReplayFast.packedGroup 6 0x20404340af89ee164419281a10589021e07180c7037a02e40b8812f015e05bc05c8171025e031c056808708de18f46ac914c82e304bc06380af02e20dc40ce4171825e031c0b8811f033905c6063819d010e02e406380af00c2195c31e8173229504be13480c7825e031c31e8fe5087e066a063c0ad018d05be081860a825f031c09780af0206219a097c0b9034602e406380af025e18f40cd8341230a4c748b7412f8f3a18f40cd8341015a45ec030811f0cae183c8c540c782ae18fc05c80c7034604ba0adc46f1ab1031e05780c70c7e0a1439f863d23123dac15c834103d9031e0ab816f017202bc063815b0c7e1e64419863d23120d048cf904c82b71e74030865917da183c22681f70c7e2fb422e83b71ee1031e31f8170815f02bc14d80af018e02e40068747017a1e74446885f20fa047c0ca9082818f02bc063815b0f2620540568fc506223efa0adc0c7015e02e40ad81d90f3a217c9bb840b098a0fec23a8be503ad07660ad80bd018d056e05c80c7015e056c3cc8819015a15a45f191410f56096c0ee415b818e02bc05c81d9263a18f408f86572296056c0f7834502ee3d4a0f7d147070a3d620ecc799103207643d580ad1da1077689d81812285076612d8eca818f09a4057c1d9015e005406341d983aa02ba07dc0fb162e08da05ec657024902be18a80af0f3202f416680ad1ffe0d0408240bd8f2a46f415f8341015a02f2057c315015d00e6053803882e318f4777414d88de344a071c01b002a038a044c219011215e40a986170a9a13e205cc0b903ba05340b890c1075e43620b8c02b0172053486081dd21b20f2409b41438cae056a05cc14d0286053409f80810171041640c8833057e07bc12740b9820a02e40a681dd0c7a45a481a863d1dae005418e800d0206219c0b8416da3b2325c62e41058102053405c81dd020a076412c90330c7a18fc74180150ae21e643ce8d4d25762064446887308d64ac421a85330b5e13c4449887702da115212cc1dd029a041481d41d9a2ba3b4c00a81a78682066e3cc8fcb10660bf2082c05306f902e608281a7017213ec8f340b9810204140a681dd06fa02e481a8e830682096c0ec40b988ba0fc41be80b909c60b34533819b04b200ac085425988ba0fc405c84e306fa0b345338258850b11742c982b30ec21db43e7410581020a140a6834102ee395c0158104850b05340ee837c816700ac05941dd815a07740a683ce842f006c00a8e8283bb02b40d3c14d02e1063630383d2829f05f409640a780124f6c22e80a7089103a69628c1905a213a428182e901d2045a095c4e90b29034e2bb83e0804f00a43ef80290202034c013802910ce09a2069c02701a610bc86390cd029e0e9c798800d076615dc3f540998c7e18f48c4402780520404069812b085e003419f8d8905d20b0441982871a3a009c04c82ca82570e6401440d381a6013431f91ea81a7034c09590df025f18f48bb412b8052040491f40d381a61f7c01440d38052040406940f38fea1d92069c0d3009a0674069804d005218f48bd814f0f520e9c1a0903f1ec6157440d800c81a701346c482e92186438c1a0802921ba0b044178815179201a479a404d831a48fa014c0290099017600d80151d0d013602e80d301e601348d8816e81e70134303818d21b643a412e90e481a7017402680d30c0e46c40c68269004e03cc86140d380ba01340698027031a46c46c482e902e20024867829925cd034e095818d01a504ae026860723623624174818d06da073c160833f0529034e131829480bb017491f804d01a6009c05682690c0e03ce86382072195034e861863f0c7a02b48bb405da47e01741d3826300190176026923f050e34746c482e9004e053c303805d001a0cfc160883301a64eec79a8f3d040e3ce2069cea9264a081c75640bb8b160e1a026c04d03ba02ec0268217034e003409780d3225e44e46c490270256006c07984670721034e02680bb042e069c006812f050a034ca14428f8aee320c226839481a721c46c4812b01e6119c68980d2850b085c0d380bb001a0d6409740d381a640f2097c0bb009a43ac86290db1b120ba493182df106606ac43882c901e502ee05d81dd009904765ec84348177069c08e8d8905d202ec0268009004e04bc1428299052d0a168ae831b225904be1498e491b120ba497483410ae223a40f782c6823b362405d81a7009a0a540aa85a1034a098c2b483d1068a0f5c6fa8d89050e0c0c142812f023a0a3c4d443d7860604bc89f850b18f50f460aa85a11bea3624143804d22820c0c142812f023a0a3c8a94297852e0f4218dc31b2852138c43883f1089a320c14943d181023b12163c2bf23b620cc27188710db5059e040829a825318f45b140b7803602da05dc1a7009a362417483d1025243048678571017504a602681a71b120ba41e8829502aa0ecc0d385751b120ba4013830302520b1c0b390ca87a3002401390cd21c60a64667439580120d143d588df02c50d4e8db87fb0f550c6e720942884b318f496a421781fe013210ac63d1edd069e026818d804e0a1c6c4848d0256100a0b6c34119f5059e2858c3f244e0f4497d90c682530f5c867402f805e4312033d1fd21c501760dd805d004e121c0618aa10429013601e81a707ce48fc0d3802706a60c6c368804d001a059c1ba80670252) (q (ReplayFast.packedGroup 6 0x904042413b8c76456209bd17f22ea457403f91408257004407040ef8c7644ca074d16d060e44da06ac5872679031e0ff81fd04a6077a05ec627054502e60ab822c8133026491740b582d6074a053c179014d009e01490b68043009c010406d89ee0ac201cc1e5004100a60148020805f02e40178fa700723e7c036869f017e3e6c27d925905f23e641a0926d0f3a15741b94039804200bc7cb8039006a063418b4039804200bc7cb80391f363e9c03680b51f3a195c08f8fa51f32142c17888c906ce4eca05ac02f00da00e47cd802f1f4e3dcc2b88fa1013a39a417c932125760384446850b1df64ac405a8fa4807300e405cc0ad00db00bc1164039805e3e9c1f981e301123e72017c039017201b48688485005d02e60368021017242cc05e827105cd02f68598485025a42d205cc06d017202f405690d9018e433c32b90c10c22037486b40c784fa15c486083410c222f4486b8819102e1a6c0b640bd817202b403680bd090a438c86183cb188102f601c8485017a508400680c704e20e2c6c0879f005a2fca063c79d111a21cc95240bd84e2037c0a740b980da00f41e740a3a64222345f3409d8ae203ba044c57110fa4da2036c039004201b404480ad216e4314875809d21b608e440c827d17a1027608f861121d10226010808900da02e4051865501ba027205cc08900da008405190bf0c3642f423790b920020e4c4568f2f016b138c12a40a38042022403680a3217a42d4285865700422324797832901d9028e08f90b4811301b404480ad014605bc23783b921ed028e34d846f01ba08e4401827d24ee06dc10d866f0359022604480ad00d9022603680a3016a01b4051839b028602240e188032609022613e8088816b430c865814303c23cc2051c0dd023e430c13e90e30d360d04063818305d2086c0d687050cde1bba036c03901aa00840368222813b05bc85e406d80da02740b78172813b01b401a839e80db00e406a806d0042088c1bc8143013a43d479d8c41002e403204ec3790c7648bc6208f39002e0b92036c39f013a48ba01cc021007201b405684fb189e02fc85980a3017e436430890d6814702fc860406d807202fc1e740398042028c32b8039006a164485c80b526a500e60518657024a00e4351806c80730084111836d01d200e4051c021014602f430380bd0172437431d852502020e8a05cc12b04fa02e4917839d17a104ae85c80b926a502f63ef80bd073602e41b680e98c2248ba05ed0b90202219c9a940b989f61e6a051c0210fbe42c4861827d08de43348638dbf001a040c433820e810f113417f40678c7a18fc8264021810e019c05180b91f3200840b390c308de4c8c226936306f1028e0438067004200e605e83788043021c0338f99218a02e401090c308de00e41dc90cc807302e404380671f32008486190c502de0a72010c06701d200e4010829a807303a403380870cae00e405140e98056019c04380e90172195c01c812b218a1e6440c879d1e624334863865707122e2c1d9827500c208643078303219503a6043806701d104ae0408ea481d3431c056820e80cf0204074806705f103a6015808700ce03a47cf87df054103a6040808700ce02e473481371f4e02b47d186071f4a19847b940c79c7e438a059d2030a16119c39b40678102019a04ec46f0771022679e90ef1afe403a033c0c701d202740338087017200ac08080b310ce0034095839f08de00ac043838b055a0222095c1a30325031e01580e9013a02e4043817d0f2621b409b8f3f21c6031c87840e980ce02e41f9865701d2117455b93db028e1efc23840e98cae019c08080e900c2164c45b93df266212241a6845b25820d52074c17d00ce0404043802b017a1e64419808905d24c9c160833f0d1d02763ef8067810e04ac0508171025603a403280b9010e0604059800d0b420694a10833f031e11bc905879718ee21bc09d87db237a4754558816305820afc266809d021e16cc1848067157a20820c7c12b0302021c1e2416f88de05ba0c0c14301d105c60958087014202e40748171016600340438607015a0e7c237857323e20db2095c0e90256050c05c8087031d04ae0748181028602e4043802b016604ac0c9c13721c506060748087017206040c9818f8346436a0c0c0b9010e03b405681738c0e0db20b8c45d00b62adc5f683c301f503a60be80e882df142c1da818e81d3021c074816f02e63cdc05c80870f2621b40b84173817211bc043879310da10bc6ac83bc82df02e407480870f2621b40b78f3702e3031c872416f817203a43c7919d010e11bc33f860702de3cf44318eb082df021c30390ee8257060400640e9810e03a409590e3005604da095c0870f32206409590eb06821b4c127412b8172021c32b80ed0f3200ac095412f870243ba095c833103204dc79f90f721e240449238b8b21ea09d49838c1881d302e404380ad01d2436c79a900721be0d7c30390e081d3021c05687990f2620cc3d880e91d56439c79b90091652417c5f6844d0da6212a074c0b9010e00ac3ce8655015a03a47868e7d02563fb4030860f076e403a095c33f0712402a074c799106602b4095879523aa1f243ce812f27d2306496282e90a061e8469780e8825f195483180610c1e0edc879412b867e2ca47578f3b071243b2071c2d10255031e2378e12810f) (ReplayFast.packedGroup 6 0x31600b81930ae2044c2664077802e068202ac055008101c644e92f11f95015606d82e118a901060208055062601c415d870b1cd901c6020805506263b1403880770fbe3b2203bc0ed04e501c602080550626395476880711d9205640a740719d020aec73680eb1d260d141ae405580aa1f7c02a804100e2396c03b803d1cad01de03f86071cc101c603880171d0e005c0eb803d1d0501c601e807100ee3a0c03f86071d1901de038807700fe1e6441980f1018a0cfc44e8b29058604f40fe826b051504f63cc80ad045503c610080eb051609f41fe8d7f04360634778407780ee3a548e8827e80ef055415d8076818b181c74f40779d2a03ac73740719d0e50ac8c882d504850156020805500e20404433833080e301dc00b8e8f06820b4c18787dd10e2399401280f1075639ec742857700e2320a03bc10110ce070a02ac04100aa031409e80171cc6396c1a082d3061e476403b8e4a827b3a1c747834105a60c3c8ec80771cc90496739863b1ce9031624282bb034202967768ee51cf203ac9b68ea080ef121496e85031ae638dc0a3405580aa01dc00b8e631cb60d04169830f049621c48ec8e4b04ea03ac34c8e4f266e396203bce871d1e0d04169830f049621c48ec8e6504ea03ac34c8e7b266e3a1202ac79d0f32223440182d505a63a3c7768ef500ee015477940778f3220cc00087c705a2306427492c517ce06dc44e811702320ba4281855d01fe0ccc0a08189077e061202ac11f018a074a020c03d024a01dc0208313014a015432c810701de1e740f680af0c7640a48a5835f2285029603b87df00820c4c03b8125014a083c09e82bb02d904f63688258814b01041898077024a181c0529023204e03b481640a58f3a223405280af01d618ec0f740afa29e065c8a240a5a26603ac0fb4041824a01dc13b822d0082015635280a5015e0cea020c1cd0082015409e82f105ba01fc129823d1ef504f617982bb1f0101567bc8307207101060e680130f32200c41982d50306093c168889d00822ca415d8f9280830ccc32c8bb517da165c233848908b61d049d08dd7081604f4325821b0cea01546e9873d04920102115c0eb045509de116812500ee09dc14380111e2a3bdc06a8f12850f07643cc880305aa096213bc22d024a01dc009826f8f32200c16a824f04b30aec31d86071fc5093e15d82398c0e3f9a116c12500ee08b400980111e26181c176807f0fbe3c5a116c22d0f32200c07582d50f324d9411bc6071ff908b60758799100620cc16a822b165218ec30390a684574d9430390aa8447077c81b4219a04603547bb420fa27a44cc06a8fc083c718ec81f41df8c7640d20ecd0411efe035481b41b981d63fea03bc12503b20c4c0ef81e300ee0aec0dc4077862618ec7a99029091a02f4148807720fd078e18991511eaa0aec8a48fc106ae03ac84041df824a076418982bb045604940ec81e30c7640a40ec863b229a04940ec80eb0c76055c7a9907f0d6e077a0fbd12f225a135483c41e3a2a244f47aa902b01d60cbc84041df8aee206a05ec48d03b6032405e82a683b304940e1801300223c6c31d8f188387074c3cc82bb05a64d9431d90ad01d63fa2092c03d0249042e07f810a825722bc3204125815a070c09583130576195c08f812502da017c06481d9283a17b401283b082db3ee47de80ed1f8504ae0e181e302b20c4c3ce8873057607b40ef812b02da07bc227843503ee15c42b480ed037507b67a68f5101da3d5a0f1c1e309f64d8c15a923a83c7070c189879d10e6223410081ed03c63d447a793371e49078e189879d03de077c0fb93670a064df415e870506920b6c0f18775081e07ea0fbc389228e0d5c40441ef90e622348a1913b266e41fa0f6c1c306260aec0f680eb1dfd07b60e18313057604ae0f080eb1f8a3ef40958fba83c74984215826e83c303ac7df41dfa26e44bc898812b2259070e05681c283af01fc30382f2838705640e181d70026004478f8341061e092c77b81dd84ea1a620ecc6570ade115c064858d00971d0430e804a83af0aec3cc807d05a64d9408f81ba83871a9c0eb80c50026004478f8f171e2a0b4c06b857110e24cba062c2bb0f3201f4401881903860b4c9b281bb1792058434d80c50e0a31949b38a71264d075e0e9801300223c620e9c2bb0f320b4c9b28fe501d642a20e1c83310324bd415d82d31e5a03ac78441bba15e03ac7f540c58f32033c06241619fbe03ac85140cf8f320d4416982bb212203ac7e740c585a6457203bc18b0f261ec43ca87db0012001415d86570896111c2ae844d1036058403b83450356033c0628fc4836f3a840d6c33f113906961d0813883431e543c98341237a205497940d78ae20d041278513193a206440b91d911da13346b987210b5e14cc332836501ae1d420cac4e3193d064e2b88341057e144c419882f10e22054475830b086e2f44390849b04ee21e20c7c26503f504d60dd8025026906360fe81fb04de17fc15783e881870a240e280c28177185405d4183a2d618ec8b340bb8c2e02ea0c0c659154505e619f830c81ab067c8e4879f01aa49da0b9d1710c7645ba0b8d0a700fe42720b7cfd100fe3f5a0b6d1391d8e3d3c1c2913e82cf0cfc187821e827704ec8ab40ef81de44c20abc3232279053e766863b1d95051e075803e82873b9c31d8ee8810b)))) (q (q (ReplayFast.packedGroup 6 0x22c00d8217013a40ea06ac0cf013e00cc80180d5006a15fc8668f31218e005c12f85a316d5035601990c52186035401990c3200643340c68b6b03523a92074c0910312058c10e87db04a621bc08e40cf813e033c0778111011603a2077c63d227618f4003808b01d63d4c814914d01a641fa067c09f0066033c01a811101d315fc06340cf8066027c86290c3019e035630390cb04ba431a067c0332186400c8608d991b3a43340038f31002e04c46ac80e109ce1394274846d08d204aa066c0330019031e01280bc818b15dc1a28d130f460594233827503561702061c34f2019027e0ac826900660de204ac7290df901069be80a500b6479c40f83c109fe30c49e5861d08f6072c55581a50b8100ce02086e10065012602d845d1c1a012404a408d80b611748f38e0d0826136c27f809f0c3a211c07d407f868615d48ea836e80fb15d43ee91d9045e058a025c457009500ce01e8033008201f40469031204a043c81e807f20861c1434d80a5015a1dd415e825506921bbc16184e30461023601e8041011a01f40878033018640cc0568065018a40ea061c033018602b4032936d01aa03147ff80eb1f05031601986a703ca064c97880d6818700cc05280d51ef602b402b828920960b4c4388007004a07145e382c90199023601e808d00fa408c06190270a16408c10c935b01d63fc2061c033098a2f7c433408d80fa0314816407d807a01f4046912d018a456c02080330186090462a925908524fc2061ced3002609e48e880c6811b01f406280cf021e023417882dd04a608f40bc803f01d605ba046c07d018a043c067804100664df4056813705f63f5c061808d1dc5033e03e80c5008244fc0679139032e4c840788ec6819f131403e803317ca219a063cfc725be001a062c03300821a6c05287050eea0c0437740a5a6fa09940c781ff04761c5203ec033015a0104078807d008202940638033019e00cc1e080c51dba3f3c00980e90f321a6c3828255057a20cc1c6861c818b079416981a123b2004c0628ed4819f1a7c433936309f6040c15a83ef0d8e0dd43668649058607ec1298512814b01f4063804100664df406180a501de458c76e8013019d03be019937d018602940d08013022d02961e0937d0d3e4d8c27d80f3056a0fbc36381870c86053c306407d80fa03c4020407d818e010408780a500260aec03e408d8026026c03ec0330f1e46440388c65264e0ba43cc936500fa06841e081bb0d361c140468254814b04640f280d5014a0b4c73880ef0341046604d80a50342045e16991d910e21f741a081e501d603147738e990aee320c0b18669021a0d2a063c117018e44dc08c809d225d0466063803310ce13140c84117818e3b1489b810f031a44ba087c1590065030e06d826500ae039c00e80c2818f010406380f19572036c1208429003f007c63840c7818e03c408782bb1f7a39b40c68fc4821f031c078879910061e74439805700660f049be839108ce03ac00386ab086a11341f683f108164f2c30e8cb3038e140c2e08b57027103c60098ed11d963b2406a85711cda03ac7498345021e4ce433385a6818f00cc1e0937d0d3e4d8c27d811b089a0ad41f7818701e61b1c205860d0c861e440a78e6d264221cc42f80330d3e0982046c2450c390146214824101b62ae400f808d00a100ce01986e10081028e1e08ab901f501a60808055804a30ca019c0550066021202ac0a300aa087c0e9818280ab00cc08b80a3030605cc385813b00fe026c075803f26ca31bc3cc87dd002603c40da80a48067045c05180550ec201a40b3803f043e040c02c87f5078200cc063827d06aa0cac16188d5037e16249de406980d2015208bc1570147080404280a281df476406240af81ea3e52051c0af014603bc08b803d03be076208bc0af014603bc08b801304de070a08bc03d0c2503be06a82d9024a004c0e1807d04b208e2051c055040202bc077814101461c2c11140a380ca004c99081c300e200043cc807d111a0cfc19a87c704560b4431d828309d2028c9628119022e159c2af853903321a4428841418e16184a077c055040202bc0a080ef002605b40db800701d6050c9b6807f046d05b603281e50682001c0a1936d0ae2064c35981b882872f3431d90468283080405781c300e21e6403e833f045618ec075814081df050c9b680eb02da3a72057c201015e021410180ef0c763b2c0eb8fbe81df3b340eb8fc0815f080402a80af003a0822057c20101d6083c10180ef0c0e07bc057420f8406083c0f7c63b1d964c840f740ef8e1603ba057cecd264202ba107d1451d9a06348a842018402015408dc0db1572007c080811a84031f7c02a8201041e02fc034822301aa0b62107c20f0026070a107c0bf041e0354309420f841e18ec0348e74841f01a47394203a05218ec8154201817e03bc05f805501aa080431d8069041d08060348fbe83ef004c00b8e568127024c02483ec83db15cc0b240bd8cae02f406481db0d3216f430283da83c73a0c0088f12821f0d4c087821c83a7074c0ebc0130575074e770863b1dbd06de82a863b20a106360099321026221cc101418383c641020b8c2ab06ee089a0b6c63b1d35053e14484950eee1a22020c041028f007c09e41418c0e05c209ec24101b610a46c18bf900a103c61a081e5018a00fc64f857517ad) (q (ReplayFast.packedGroup 6 0x3fc834901321fe01cc882857500fe138c8f381891e8101fe1a28575099a21944438f410fb2205422e839480e701bc07290ff01fe41a48098009030219647a0818f0add01a6077806f01ca03fc00f807f016641a4809806907523ad2034c0e501fe03bc03780b320d2007c0398069013a02b4882407381ca03fc03790690ae6404c27484d50a424ce43fe888708de20643ec886d00e6441430391030cc206a475a40b381de01bc072801f01ca01bc9b680ff02564bdc00286071c8e081c838407f80de039400f91972162400419f8573058e0b3c05680bd06a101be0808033006e03e419f812900de02cc03f91b10c0e035c87990e105a215cc16340d7839e47a203fc0332492477c05e835102921e5487190e100fe437a05ec0bd021a044c0b19245099902f615f82c7106601f487140b3820200cc094802f006e0cfc07f8005006a032432b86990afe157413a80bd23be05d409d80dd046901be01980f9025201bc059900680df03e40988033025200bc01b833f000a00242b983510532477c17582ef201e181c80881870d660d8c06b82d700de182412b900a816700cc07c8129006a195c80880670166047c8074131806604a40178037067e040411482bf201e20cc417860710e2476440a933704a20774803412984c600da07cc03301f204a45c240f9806603fc08080f9001a00bc01a86990afe435413a8d7f1e4103e601b80ff011618f444580b7006d03be0ca803301f2064c07280c1026240140779030826300cc14090cf006600bc19f813121ae181c86c90d3031a0cb475380571e65065607c80e50182064c19f9107202a15cc9b682c7059a42ca07cc0e50182064c19f800901f200cc9b290150f661f7488581951e86097c1bf91e123ca443c2ae844d18fd065601980c1001206048f38195221d03e607280850326039406080f9006a0a0401790d90afe15d41e6419381ca03fc8358033040901fe34d807e80e715cc00481870f56031414780731dfd039608080e4828b051418a406780ce0b920c8c44d224a38cc7a54187868a061c0b1418f889a38ca0c4c18b04be08720c3c7d90fb6221c437933681cb0394014418386a2007a07dc15901f505e605680fa808b142c1788044829b05340fc417383ee078a0b7c159012d055e036863b2035053600980171ca5046e0ac9232821f00dc00f40f9849a4012074c01b002a39fa060c03721f1025e31d806c810b4d34885406d81d242ec03680851d7e1f7c894901d157e4402042c06d01d242ec08d80e9028e42ea036c0e92176021475f806d2252448404b8f490702440204bc06d2252446c07490bb0dc2030400f406da2364484303912700da3afc04b910d090a007c0168206812f181c893809701d901b60748085217501a607490bb00d2007c24286e100da44347a48157223603e48948011010a3afa07cc575043a062c80e406981d242ec034911b26724d948804069a24203a485d87df22520cb47a4901d00d221cc3ce801302363afa034c0e9217644843ef9129065a3d2405f910d029a01a406a40119e92004407c87df223503e630380ed224d03060959100812f004c80e406d81f201b4894912101823d2402d845d050a41cc1a2810f1f96094c12d8097217635b494d40c1a24244a480e801704be03047e541579e92097c890410fa03a004c00b8ebf18623d22081c25b0c51007e0ab9113066e43ec00f8eb903ca043c081401f82de10a455c91130c7a42d406d8241003d05be19c81472169055e0ab911482db03ac06a41578c76444a0a7c2412721043e0099016820742d43cc82d3015a445a06cc7050de20e941a440d59f62035408780ad02063ebc7db80d91f5a04ac7d440d9829e02e47d880d9023e3ed206cc16f02ae39ac7d58fa902063ebc0b68fb701b211741c08efc82df053c18c80b882db07347da81031f5e05b402d8efd02ae39ac00880ed044a3eaa0b6c16d03023bf20b6c16f0cb212140b6416f8022055c735416d9f56040c7d780ed020e3ed20abc1571f6e3ea40818faf24b202742718fad015230c47c38f75067a3bf205cc0b900661bac7d9416780220682081c7df1f6e05b40818fa91f0e3dd41a180b7005e068400981670d3905b6433810f821e3ec20b3c2411cd5055e0ab80ad1f65055e0a1814f8c763ec20a1c033011600ba09ac0ff026900d6019803482830114416413b8192238492c4137a2321cfc8384131806647a4419933925cd04ae08c82d2824b0d1c04f411da2d2022c869411990e2476410641179d7a18ec75f410f8c763eca07dc63f01d318f489040e78c7a442a044c5770686320c43883ba80af039c02b8577068a03a201bc09f04e2045c04f8089006e043c07d4089822e03ec0e080370116027c0ae8fc5011212147dd403781f6027c05f9027003600dc08bc70b013d043e087808b02ba18f420b8e0d1fca02247e9410f806606cc17c40fb8066027c385802e813f043c019809f01f5043e019809f037a00ba07dc0cf005d035631e802e819f06cc0ae409f813e0354067808b0afe1a640e082e32659033e07d80d5019e043c019808b022e002408c8351228104663c9886d0fb21e6440c80c50339045e14d801b204a0274817410f819e00cc14a40fb81aa022c0678009013e44e48a3902700361e643c988190fb221b4062809b20fa18f40f040ef86a2) (ReplayFast.packedGroup 6 0xcc01a8037017a02cc86c8ea70afe0f1a059c0370c7a02fc1a080b2817f05dc31e80bd000e3d7a05ec033005e18f40678fc8814300c404080bd00f60284123810f011a0034867814b059a40c205ec051005e020405e8c31052502f60178acd01ce05ac5d8813e816700cc08e401d817a001403180bd016600dc014801f072e007205ec037017a018c01480d6817b00dc3188eb4803b018c01b80b3003a3aec3188028803b01dc0a38063017a0074014911d0706007a05ec24700ee051c0318029004e003400f8f450046034c80c40b3806e01ec0268eb481433d6c03b8ed28123018c04840758b2e01d204ec0630052004c993879305d22054072404b809615ba03ac17100e9026604e801e812304ac03ec6070001018e031863d0132018c03e863f014101f60488159013201f40a1806301364622048c63f00c501f601080fb00c7026401780330042046c03187f500a21f7c01180d1029a1a7402c83c101e608fc11d851f0b1206fc0a980bd0271018e04c802f00c61d8407180330042030c00f811b0fea01441e080f30fbe147c01182d306821a74438823f23da054c0488003077e02cc2f681c900fa0c12048c021013200cc06a80bf01260244226857707aa41aa031c099005e00cc01080c30236018c01d814d01a1030e0ac8099005e0084019806d0c76008401986e101b243fa04cc0f90c7a03dc01b80f90066001c0ac8099068203fc12f8fcb0c76030a07fc03306d5026607b81590066026207cc0f70066001c07c8f39006e0564876900b002e01e41a080998fbe026207cc0f702b20ae4003803301f218fc04a40f9806e022c31f8623231103de01080f701f203ec85c40f7800e008407b815900da18ec06cc0210fbe008c7a3814701b103e6010816e81ef008408d404f809e008a010c6eb004100e601c80d4813706cc04d40ef80a20016002814681cb084c5fb8d7a81c74a6c1bd8d6c81bf0d0404c40c9819200ba06dcf4701b3059c75e40d79d4618f475e40d180661f7c0d08022818b08cc34e40b9806e42c2050c1590171025e03b8fdf186203d4050800c80af02b404b405580ae067a002c00500a902f6002817e8077001401d40b3800a114203ec005242101ee002811080ef001407b400f800a003a03ac0050309009631f863d00da056488c402380f600060008023221d000615490bf0002007c03e911f00ee035400380eb05ee0d4483b4001800a02cc761800100ea449422686e11e96003c05e92f9004a035205ec6e104be3d2a059c005000200ea03ad12500ea05bc88f407580ea44ac059855d0dc23d2c81080170292047c03640b3800206ba03ac0a70dc23d2c81080170a1649e48fd4001a24a4084030907700be03543708f4b0166005c00087af0316097c03a80d115723b0a059c6e10321029e242910e814700d409b40a1842200da04fd1d1006d026e6208036811f1a6c06c408d8066007a044c09b005d01fe090803680fb01f4138910e80fb001403b80d501ee051a003c005000d01de0d1807b223e408400b80131e963b0c07a807e804708940118485003d008e0028077017e447c011807c80ff06a483b407d85ee04b203dc15907bd01de8108005021209c47619105017e447c00980df20ee038c036808d030501ce01490b280d318ec8914057829a1e72020c1a9003d002631e8f46800b001407280ff020200240208bd521fa41bc02b802700d201be618814680d33aec0098c7280af0394080800506b6010601e809f01f201040048035000a040419f80b7028a412a020c033020200240028bdb201200bc0ed857f089a3cdc3698dda8013001407f8101008201a4019800d2012436c01780730012005c79b8057179643ac12e81e6801300cc017800502024314004879d00dd01ce019802f0202001480490c500123aac050932100df1e4c8e888730fb2205487480c50c0e43aa034c101000a010401380e5020200145ea80ff20de43f463980131d760394002810121fa03fc837833f029d010607f81e5001a010400280e517aa006c08090fd0f2a46f41ee8179223d010601e809f0116001407f810103ca003402080692096011c2bb83431aee18fc82380dd0e0a02241dd844d0f322ae402e406981160014080863d063e4612020c1f5000b00f407780e501fe01bc002808f000a03bc03780e50082007c034833f26720412034c0ef00de0394020801f000a05ec80940418082195c0534041800a03bc03780e5020618f487f816920350016077806f01ca01a4002919721624004017833f0afe032479790b90aba161491691e0800b03bc03780e501fe0024039800520e201ec83b807723ce117431d907309fe0104051407781ca03fc077806f1fde01dc791407b81de001400486590302039407f806f1fde3c8c00b810701da391a002c07300de01ec0028009030100169b2800501ca01f4129834b05a2048c036407d81ca07fc16180db029a06b2002c0e5000a00240c08f0f277604f473f407b80e64d943ee833f272231bc03780e500f640842ba8c9f1c6e406c0b284e30a0606ac1f791e70df23c3c09c825f064101ee03993650f6631bc03780e500fa449403d84e3099619ec282807f0dc23d2a03fc7dd0f960cfc00b825f031623a49dd811502be0e3c17a407b87e2479c226807b1e9501f69b2833f00fa1e62039c06f01ca))) (q (ReplayFast.packedGroup 6 0x12005c00100c601dc0994007801200040098263000e002c61880f5007d002e0008009000a18f406782630022002c0548f28801700fc1238f02800f001c0078009000200141a081770c7e18f406782631e5239747828f6b0442002c1748029026a0c9c00b400f801e0004002800d00fe3a3a007c009000a000400682cd00fe003c7314007800a0004067807f000d005e004869b06821c148cc80170dde1d14443876311d61c7a00bc69b0e0a29846fe86f0801700240058004800f001c146800080270004004801300b6005c0008005001a033c03f80071cf1005e006800100120014131801300b601dc06780ae802700240008013002e0d0431181f10335005e000800d00220852009c0010012003400882cd00260d0478f4013801200040f9819a8023003c0048001000a00640cd82b703d64efa007c009000a000400c80ca801b00140458000801300dc002c02100120002001c1e500030004001800500190006000801b001a0084008808d00660244031801b001a0084008808d0066000475a901300261e744468873041a01f2001c00f0006006c006802100220234019800101aa007400b863b00da0294047850326ad005e006802100a200cc06a800f000600440468017033d007600680330042035400780030022023402880548037018c00680330042006c00e8eba8037018c00680330042006c0788f44803b018c00680330042000487e801d0026068403e401d8076003200dc0630042003401980010c0e008c03281471d76059c87e4011801a01bc006803300020084370801100da181c011863b001a00cc01080db21fd005e006803300423af4990901a8023047c000400d805e001c031802f0042003401380010c0e42fc7978011002e031c00f401780c6008400680272002000430390bf002e038485c4011804201ec04c400d80c6000401b800d2012181c875834100963cdc00b86d31f9500360178007005e00043038011048e01ec92c800d072e138c8038f3506c2438a008c00f00060084000801b0f32200c00880dd0d361c14041840b1966140c378834905d219bc035820a8023019c01b801b002201e404a8fca8023000430380df006d003e40380018002000c008802d001d004600082250005000600880ef00010046031802f000201dc123807b001a004400e900921d23cdc00b809e803b00bc0008031003a01ec008803d048e003419f80770ae6477c1b4401180c600bc03d8247001a008402080268003018c1f980390056000400880251d563ac473e82f10a164bfc75780ad1d66049495f8ea90aba0322012c063002200040178039006a0094874809f0089009600080390056004401a803d011200bc0218dbd004a011607580cc808701143c7403d80c6436c87090070a160bc497f90df015a438c0a09262806b018c0088001005e00e401580350afe03242ae803d02a2439487583811e6d00f687b812f1e7900460108001007242f403180ed004d000603180390056008401980111d7631cc83780eb01aa068c3c981a1011a1ec400086e10cae01842b780a3010e3d12008c033004203b476080110dc2007c63981a302da41d2008c063006600840d08001015a01a4008402b80c6008401b802a8073008401e8039017100f601e802f0086001c00d404380420b9a01ec063004200cc01e8ebb00864bbc0a680230dc204ac00f40438042045a01ec0330042004c01d814d00c6004c01980210dc2007c0958001015a055a01dc0630066008480c40398066008475a8013202500ae87e80ed220500a61d68134804b00dc19f87951566369c5ae81b102ea1f6c24d85af0a66176c13d81d103d9006e019817c801300f414f8009003e006c31f806d0c7a3d1c0bb83410075006e152801b0c7e0b3403680ab009d00560f881f30a250026012802b00120a7c0018015007201dc074829f0f3200a4082403b815a008a00ac46f002a35343cc863d02b638ec2ae81050046142c19988b92245005621781e5002a006c0ea800d00b200ec73f402b853e05dc014c3410c7e008c056806c8007018c0018029010a000c059802b21b202b400180b30056436401b8043016a0f9432a80fd03d100ae03180b30006010c015804921a215c401b83410fd6434a024c0b3000602f4867404380c601240268043006e015c1a0805b016e40ca02dc3410232041202bc049009a022c81d801b02ba001c7e7404d8006012e003802e8087010c024c0630006017c01480e68087028400180bd219e049c0ae80071f8d00ae031800300523d0c01b8f3301163d841a080b71e25000e03180330006442404082331daa07f489782c3013a40ca001c003006600ac050801f1da608cc0fe912d05860274818402b8dd6030401986eb221604ac02b80228007000c024802b009641e2015c0c100070134024842f014200cc001802b1d6e41ac0098033034201c40538333016201d2015c0030056003a001c0490066000c030804320d5013621780a1009a05cc81180491fe6018403881a1066601d481d404d8066408c80a80b1018a40ea025c02b0215012602486eb0181012621780a100660794025833f02aa4e44038817300b611748f3804901261884133929a809701340258eb680bf018c039404b80be0134859910b0c7601b405f80230cb202ec02540bf809a2afc80a40bd8142) (q (ReplayFast.packedGroup 2 0x66a005c009001a000c00582471469002e003800b0012000400680031f02014c7f54007800200240238004800700040048063000e000c02e81a700020034031800707c5000e031800d00120004001800704da0c5400581a702c1002e00280cf0001000e0008005000600340318007001606cc04b80010136) (ReplayFast.packedGroup 1 0x6000403f80048007002400180070016003477a4009801e0d04004400b800a000400480470016003e0048001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39984 : (runProg 6 (evenMask 217) (s39984,get4 s39984 0) p39984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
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
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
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
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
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
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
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
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h74 h75 h85 h89 h98 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39984 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3503,(R Z7202 u74 74),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z936,Z4522,Z936,Z936⟩,⟨(R (R Z1812 u97 97) u115 115),Z5431,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2459 48),Z6570,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z277,Z3684,(R Z7441 u89 89),Z277⟩,⟨(R u119 Z1181 119),Z4776,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2013 119),Z5743,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2833 119),(R (R Z6753 u74 74) u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3881,(R Z7585 u89 89),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u75 Z1405 75),Z4986,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2185 u74 74),Z6066,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3077 u52 52),Z6892,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z667,Z4214,(R Z7824 u118 118),Z667⟩,⟨Z1570,Z5200,Z1570,Z1570⟩,⟨Z2329,(R Z6330 u118 118),Z2329,Z2329⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7051 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,(R Z7226 u74 74),(R u65 Z117 65)⟩,⟨Z992,Z4614,Z992,Z992⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5467,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u112 Z2478 112),Z6617,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z310,Z3739,Z7472,Z310⟩,⟨(R u32 Z1221 32),Z4809,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z5852,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z6792,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z543 75),Z4014,(R Z7624 u118 118),(R u75 Z543 75)⟩,⟨(R u96 Z1445 96),Z5067,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,Z6120,Z2229,Z2229⟩,⟨(R (R Z3130 u53 53) u57 57),Z6932,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4290,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1603 96),Z5230,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2346,Z6365,Z2346,Z2346⟩,⟨Z3331,(R Z7090 u118 118),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z173,Z3591,(R Z7269 u74 74),Z173⟩,⟨(R u116 Z1031 116),Z4690,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1917,Z5537,Z1917,Z1917⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),(R Z6686 u118 118),(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩⟩,⟨⟨Z346,Z3823,(R Z7513 u89 89),Z346⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4900,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z5954,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,Z6816,Z2985,Z2985⟩⟩,⟨⟨Z565,Z4082,(R Z7711 u89 89),Z565⟩,⟨(R u21 Z1484 21),Z5115,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2259 48),(R Z6182 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3156,(R Z6960 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z764,Z4354,Z764,Z764⟩,⟨(R u32 Z1639 32),Z5261,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2378 112),Z6398,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,(R Z7125 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3654,(R Z7406 u118 118),(R u65 Z238 65)⟩,⟨Z1114,Z4753,Z1114,Z1114⟩,⟨(R u98 Z1963 98),Z5658,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2749,Z6729,Z2749,Z2749⟩⟩,⟨⟨Z377,Z3862,Z7544,Z377⟩,⟨(R (R Z1356 u74 74) u89 89),Z4926,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2135 u97 97),Z6020,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3026,Z6860,Z3026,Z3026⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4150,Z7780,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5147,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,Z6294,Z2303,Z2303⟩,⟨(R Z3210 u118 118),Z7008,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4438,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1656 96),Z5305,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),Z6448,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,(R Z7164 u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3510,(R Z7208 u74 74),(R u65 Z28 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4538,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1817 u97 97) u115 115),Z5435,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u48 Z2463 48),(R Z6581 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z287,Z3703,Z7454,Z287⟩,⟨(R u119 Z1194 119),Z4780,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2017 119),Z5748,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z6759 u74 74) u118 118),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z472,Z3885,Z7598,Z472⟩,⟨(R u32 Z1414 32),Z5028,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2200,Z6076,Z2200,Z2200⟩,⟨(R u116 Z3086 116),Z6900,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z671,Z4234,(R Z7847 u118 118),Z671⟩,⟨(R u32 Z1575 32),Z5209,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,Z6344,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7071 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,(R (R (R Z7243 u74 74) u89 89) u118 118),(R u65 Z127 65)⟩,⟨(R Z1011 u52 52),Z4634,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5476,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u112 Z2482 112),(R Z6633 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z328,Z3759,(R Z7482 u118 118),Z328⟩,⟨(R u96 Z1236 96),Z4818,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z5860,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u50 Z2957 50),Z6798,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u75 Z548 75),Z4030,Z7631,(R u75 Z548 75)⟩,⟨(R u96 Z1452 96),Z5071,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2233 75),Z6138,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3134,(R Z6941 u118 118),Z3134,Z3134⟩⟩,⟨⟨(R Z723 u74 74),Z4306,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1607 96),Z5237,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),Z6369,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,(R Z7096 u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z186,Z3614,(R Z7276 u74 74),Z186⟩,⟨(R u21 Z1044 21),Z4714,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1922 u97 97),Z5557,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 Z2674 116),Z6712,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z350,Z3830,(R Z7519 u89 89),Z350⟩,⟨Z1312,Z4907,Z1312,Z1312⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z5962 u74 74),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2994 u114 114),(R Z6832 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z590 u11 11),Z4102,(R (R Z7724 u89 89) u118 118),(R Z590 u11 11)⟩,⟨Z1502,Z5122,Z1502,Z1502⟩,⟨(R u112 Z2273 112),(R Z6198 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3175,Z6968,Z3175,Z3175⟩⟩,⟨⟨(R u75 Z769 75),Z4370,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1644 96),Z5265,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z6414,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,(R Z7140 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z261,Z3661,(R Z7412 u89 89),Z261⟩,⟨(R Z1142 u85 85),Z4759,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1978,Z5704,Z1978,Z1978⟩,⟨(R u50 Z2753 50),Z6734,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z385,Z3868,Z7550,Z385⟩,⟨Z1360,Z4932,Z1360,Z1360⟩,⟨Z2146,(R Z6034 u74 74),Z2146,Z2146⟩,⟨Z3035,Z6866,Z3035,Z3035⟩⟩,⟨⟨Z647,Z4166,(R Z7790 u118 118),Z647⟩,⟨(R u32 Z1534 32),Z5164,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2307,(R Z6306 u89 89),Z2307,Z2307⟩,⟨(R Z3235 u55 55),Z7020,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u50 Z896 50),Z4454,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5309,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2429 112),(R Z6502 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3458,Z7171,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3517,(R Z7214 u74 74),(R u1 Z36 1)⟩,⟨Z968,Z4562,Z968,Z968⟩,⟨(R (R Z1844 u34 34) u52 52),Z5439,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u48 Z2469 48),Z6594,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3710,Z7460,(R Z294 u66 66)⟩,⟨(R u32 Z1206 32),Z4800,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2021,Z5800,Z2021,Z2021⟩,⟨(R Z2864 u55 55),Z6779,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z478,Z3982,Z7605,Z478⟩,⟨(R u32 Z1424 32),Z5057,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2214 u11 11),(R Z6102 u74 74),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u116 Z3098 116),(R (R Z6906 u74 74) u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z679,Z4254,Z679,Z679⟩,⟨(R u32 Z1579 32),Z5214,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z6348,Z2338,Z2338⟩,⟨Z3320,Z7079,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3559,(R Z7257 u74 74),Z141⟩,⟨Z1018,Z4654,Z1018,Z1018⟩,⟨Z1873,Z5486,Z1873,Z1873⟩,⟨(R u112 Z2487 112),Z6642,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z333,Z3763,(R Z7490 u89 89),Z333⟩,⟨(R u96 Z1244 96),Z4854,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z5870,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2963 50),Z6804,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R u75 Z557 75),Z4050,(R (R Z7700 u89 89) u118 118),(R u75 Z557 75)⟩,⟨Z1463,Z5089,Z1463,Z1463⟩,⟨Z2242,(R Z6152 u118 118),Z2242,Z2242⟩,⟨Z3141,(R Z6948 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z740,Z4322,Z740,Z740⟩,⟨(R u32 Z1629 32),Z5242,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z6375,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3375,(R Z7102 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3618,(R (R Z7286 u74 74) u118 118),(R Z190 u66 66)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4730,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1945 u34 34),Z5586,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6717,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z354,Z3854,Z7532,Z354⟩,⟨Z1317,Z4912,Z1317,Z1317⟩,⟨Z2110,Z5978,Z2110,Z2110⟩,⟨Z2999,(R Z6838 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z601 75),Z4118,(R Z7731 u89 89),(R u75 Z601 75)⟩,⟨(R Z1515 u89 89),Z5138,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2280 112),(R Z6202 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3184,(R Z6985 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4402,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5284,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨Z3434,Z7145,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z265,Z3668,(R Z7418 u118 118),Z265⟩,⟨(R (R Z1146 u85 85) u118 118),Z4766,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1998 u55 55),Z5721,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2816 119),Z6741,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z392,Z3873,(R Z7560 u118 118),Z392⟩,⟨Z1375,Z4936,Z1375,Z1375⟩,⟨(R Z2162 u34 34),Z6044,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3049 u115 115),(R Z6876 u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z652,Z4182,Z7800,Z652⟩,⟨(R u96 Z1548 96),Z5184,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z6315,Z2312,Z2312⟩,⟨(R u119 Z3252 119),Z7034,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u50 Z902 50),Z4470,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5323,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2433 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3464,(R (R Z7191 u74 74) u89 89),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3524,(R Z7220 u74 74),(R u1 Z41 1)⟩,⟨(R Z988 u115 115),Z4578,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R u98 Z1848 98),Z5454,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2474 112),Z6601,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3721,Z7466,(R Z299 u66 66)⟩,⟨(R u32 Z1215 32),Z4805,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,Z5816,Z2030,Z2030⟩,⟨(R u119 (R u116 Z2873 116) 119),Z6786,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R Z484 u9 9),Z3998,(R Z7613 u118 118),(R Z484 u9 9)⟩,⟨(R u32 Z1431 32),Z5062,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2225 75),Z6113,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3109,(R (R Z6912 u74 74) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z695,Z4274,Z695,Z695⟩,⟨(R u96 Z1599 96),Z5220,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,(R Z6357 u89 89),Z2342,Z2342⟩,⟨Z3325,(R Z7084 u89 89),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z160,Z3566,(R Z7263 u74 74),Z160⟩,⟨(R u116 Z1025 116),Z4674,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1899,Z5501,Z1899,Z1899⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),Z6649,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩⟩,⟨⟨Z340,Z3810,(R Z7496 u118 118),Z340⟩,⟨(R (R Z1275 u9 9) u17 17),Z4875,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),Z5895,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2973,Z6810,Z2973,Z2973⟩⟩,⟨⟨(R u75 Z561 75),Z4066,(R Z7705 u89 89),(R u75 Z561 75)⟩,⟨Z1479,Z5101,Z1479,Z1479⟩,⟨(R u48 Z2249 48),Z6168,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3152,(R Z6954 u118 118),Z3152,Z3152⟩⟩,⟨⟨(R Z749 u11 11),Z4338,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1634 32),Z5256,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2364 48),Z6390,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3388,(R Z7119 u89 89),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3645,(R Z7400 u89 89),(R u65 Z225 65)⟩,⟨(R u21 Z1101 21),Z4737,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1954,Z5603,Z1954,Z1954⟩,⟨(R u113 Z2724 113),Z6723,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z365,Z3858,Z7538,Z365⟩,⟨Z1348,Z4921,Z1348,Z1348⟩,⟨(R Z2130 u97 97),Z5998,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3018,Z6853,Z3018,Z3018⟩⟩,⟨⟨Z622,Z4134,Z7773,Z622⟩,⟨Z1519,Z5143,Z1519,Z1519⟩,⟨(R u112 Z2287 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3203,(R Z6991 u89 89),Z3203,Z3203⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4422,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5293,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z6438,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3445,Z7151,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3677,(R Z7435 u89 89),(R Z270 u5 5)⟩,⟨(R u21 Z1151 21),Z4770,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u119 Z2006 119),Z5733,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2823 119),Z6747,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z403,Z3877,(R Z7579 u89 89),Z403⟩,⟨Z1395,Z4971,Z1395,Z1395⟩,⟨Z2168,Z6050,Z2168,Z2168⟩,⟨Z3055,Z6886,Z3055,Z3055⟩⟩,⟨⟨Z659,Z4198,(R Z7810 u118 118),Z659⟩,⟨(R u96 Z1558 96),Z5192,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2318,Z6319,Z2318,Z2318⟩,⟨Z3260,(R Z7044 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R Z931 u114 114),Z4494,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5414,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R Z6529 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,(R (R Z7197 u74 74) u118 118),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R (R Z7204 u74 74) u89 89),(R u65 Z24 65)⟩,⟨Z941,Z4526,Z941,Z941⟩,⟨(R Z1813 u97 97),Z5432,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u48 Z2460 48),Z6572,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z281,Z3688,(R Z7442 u89 89),Z281⟩,⟨(R u119 Z1184 119),Z4777,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2014,Z5744,Z2014,Z2014⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z6755 u74 74),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R Z7586 u89 89),(R u65 Z450 65)⟩,⟨(R u75 Z1406 75),Z4992,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2189,Z6070,Z2189,Z2189⟩,⟨(R Z3078 u52 52),Z6893,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z668,Z4218,(R Z7825 u118 118),Z668⟩,⟨Z1572,Z5202,Z1572,Z1572⟩,⟨Z2331,(R Z6332 u118 118),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7052 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3533,(R (R Z7239 u74 74) u89 89),(R u65 Z118 65)⟩,⟨Z995,Z4618,Z995,Z995⟩,⟨(R u98 Z1857 98),Z5468,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2479 112),Z6618,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z320,Z3741,Z7473,Z320⟩,⟨(R u96 Z1229 96),Z4810,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z5855,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),Z6793,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 Z544 75),Z4018,(R Z7625 u118 118),(R u75 Z544 75)⟩,⟨(R u96 Z1446 96),Z5068,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2230 75),(R Z6126 u89 89),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6933,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4294,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1604 96),Z5232,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2347,Z6366,Z2347,Z2347⟩,⟨Z3333,Z7092,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z174,Z3595,(R Z7270 u74 74),Z174⟩,⟨(R u116 Z1034 116),Z4698,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1918 u97 97),Z5538,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2671 116),(R Z6688 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z347,Z3827,(R Z7514 u89 89),Z347⟩,⟨Z1307,Z4903,Z1307,Z1307⟩,⟨Z2079,Z5955,Z2079,Z2079⟩,⟨Z2988,Z6817,Z2988,Z2988⟩⟩,⟨⟨Z579,Z4090,(R (R Z7713 u89 89) u118 118),Z579⟩,⟨Z1485,Z5116,Z1485,Z1485⟩,⟨(R u48 Z2260 48),(R Z6184 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3157,Z6962,Z3157,Z3157⟩⟩,⟨⟨Z765,Z4358,Z765,Z765⟩,⟨(R u32 Z1640 32),Z5262,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2385 112),Z6400,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,(R Z7126 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3656,Z7408,(R Z244 u85 85)⟩,⟨Z1121,Z4754,Z1121,Z1121⟩,⟨(R u98 Z1968 98),Z5679,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2750,Z6730,Z2750,Z2750⟩⟩,⟨⟨Z378,Z3863,Z7545,Z378⟩,⟨(R (R Z1357 u74 74) u89 89),Z4928,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2136,Z6022,Z2136,Z2136⟩,⟨Z3028,Z6861,Z3028,Z3028⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4154,Z7781,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5152,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,Z6296,Z2304,Z2304⟩,⟨Z3211,(R Z7011 u118 118),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4442,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1657 96),Z5306,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),(R Z6498 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3454,(R Z7165 u118 118),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3512,(R (R Z7210 u74 74) u118 118),(R u65 Z29 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4542,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5436,Z1818,Z1818⟩,⟨(R u48 Z2464 48),(R Z6582 u118 118),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z288,Z3704,(R Z7456 u118 118),Z288⟩,⟨(R Z1195 u85 85),Z4781,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2018,Z5749,Z2018,Z2018⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6761 u74 74),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z475,Z3886,(R Z7600 u118 118),Z475⟩,⟨(R u32 Z1418 32),Z5042,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,(R Z6084 u118 118),Z2203,Z2203⟩,⟨(R u116 Z3092 116),(R Z6902 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z676,Z4238,(R Z7848 u118 118),Z676⟩,⟨(R u32 Z1576 32),Z5211,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2335,Z6345,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7073,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3553,(R (R Z7245 u74 74) u89 89),(R u75 (R u65 Z128 65) 75)⟩,⟨(R Z1014 u52 52),Z4638,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1863 116),Z5480,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2483 112),(R Z6634 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z329,Z3760,Z7486,Z329⟩,⟨(R u96 Z1238 96),Z4839,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z5864,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,Z6799,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z550 75),Z4034,Z7632,(R u75 Z550 75)⟩,⟨(R u96 Z1456 96),Z5072,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2234 75),Z6140,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3135,Z6944,Z3135,Z3135⟩⟩,⟨⟨Z724,Z4310,Z724,Z724⟩,⟨(R u96 Z1608 96),Z5239,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z6372,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,Z7098,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z187,Z3615,(R Z7277 u74 74),Z187⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4718,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1923 u97 97),Z5558,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6713,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z351,Z3831,(R Z7520 u89 89),Z351⟩,⟨Z1313,Z4908,Z1313,Z1313⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5963 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u114 114),(R (R Z6834 u89 89) u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z591,Z4106,(R (R Z7725 u89 89) u118 118),Z591⟩,⟨Z1508,Z5126,Z1508,Z1508⟩,⟨(R u112 Z2274 112),(R Z6199 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3176,Z6970,Z3176,Z3176⟩⟩,⟨⟨Z770,Z4378,Z770,Z770⟩,⟨(R u96 Z1645 96),Z5266,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z6417,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3418,Z7142,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z262,Z3663,Z7414,Z262⟩,⟨(R (R Z1143 u85 85) u118 118),Z4760,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1981,Z5706,Z1981,Z1981⟩,⟨Z2754,Z6735,Z2754,Z2754⟩⟩,⟨⟨Z386,Z3869,Z7551,Z386⟩,⟨Z1362,Z4933,Z1362,Z1362⟩,⟨(R Z2157 u34 34),(R Z6035 u74 74),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3044,Z6867,Z3044,Z3044⟩⟩,⟨⟨Z648,Z4170,Z7794,Z648⟩,⟨(R u32 Z1535 32),Z5167,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2309,(R Z6307 u89 89),Z2309,Z2309⟩,⟨(R Z3236 u55 55),(R Z7028 u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u50 Z898 50),Z4458,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5310,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2430 112),(R Z6504 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,Z7172,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3519,(R (R Z7216 u74 74) u89 89),(R u1 Z37 1)⟩,⟨(R Z984 u115 115),Z4566,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u98 Z1845 98),Z5440,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u48 Z2471 48),Z6596,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3712,Z7461,(R Z295 u66 66)⟩,⟨(R u32 Z1209 32),Z4802,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2022 119),Z5810,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z6782 u89 89),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z479,Z3986,(R Z7607 u118 118),Z479⟩,⟨(R u32 Z1425 32),Z5058,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,(R Z6104 u74 74),Z2217,Z2217⟩,⟨Z3101,(R Z6908 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z688,Z4262,Z688,Z688⟩,⟨(R u32 Z1580 32),Z5216,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2339,Z6349,Z2339,Z2339⟩,⟨Z3321,Z7080,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z152,Z3560,(R Z7258 u74 74),Z152⟩,⟨(R u116 Z1019 116),Z4662,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5487,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2515 113),Z6644,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3764,Z7492,Z334⟩,⟨(R u96 Z1245 96),Z4857,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z5871,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2964 50),Z6805,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u75 Z558 75),Z4054,(R Z7702 u89 89),(R u75 Z558 75)⟩,⟨Z1466,Z5091,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z6158,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3145,Z6950,Z3145,Z3145⟩⟩,⟨⟨(R Z746 u11 11),Z4326,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1630 32),Z5243,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2361 48),Z6376,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,Z7104,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3619,(R Z7290 u74 74),(R Z191 u66 66)⟩,⟨Z1095,Z4733,Z1095,Z1095⟩,⟨(R Z1946 u34 34),Z5591,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6718,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z356,Z3855,(R Z7534 u118 118),Z356⟩,⟨Z1327,Z4913,Z1327,Z1327⟩,⟨Z2115,Z5980,Z2115,Z2115⟩,⟨Z3005,Z6848,Z3005,Z3005⟩⟩,⟨⟨(R Z617 u74 74),Z4122,(R Z7732 u89 89),(R Z617 u74 74)⟩,⟨(R Z1516 u85 85),Z5139,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2281 112),(R Z6206 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3190,(R (R Z6987 u89 89) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4410,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5287,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z6424,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3436,(R Z7147 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z267,Z3670,Z7420,Z267⟩,⟨(R Z1147 u118 118),Z4767,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2001 u55 55),Z5723,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2817 119),(R Z6743 u118 118),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z395,Z3874,Z7564,Z395⟩,⟨(R Z1383 u11 11),Z4953,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u98 Z2164 98),Z6045,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3050 u115 115),Z6882,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z653,Z4186,Z7801,Z653⟩,⟨(R u96 Z1549 96),Z5185,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,Z6316,Z2313,Z2313⟩,⟨(R u119 Z3254 119),(R Z7039 u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u50 Z903 50),Z4474,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1765,Z5353,Z1765,Z1765⟩,⟨(R u112 Z2434 112),(R Z6522 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,(R Z7193 u74 74),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3525,(R (R Z7222 u74 74) u118 118),(R u1 Z43 1)⟩,⟨Z989,Z4582,Z989,Z989⟩,⟨(R u116 Z1850 116),Z5455,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2475 112),Z6602,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z300,Z3724,Z7467,Z300⟩,⟨(R u32 Z1216 32),Z4806,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),Z5834,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2921 113),(R Z6788 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z539 75),Z4002,Z7615,(R u75 Z539 75)⟩,⟨(R u32 Z1432 32),Z5063,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,Z6114,Z2226,Z2226⟩,⟨Z3115,(R Z6914 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z697,Z4278,Z697,Z697⟩,⟨(R u96 Z1600 96),Z5222,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,(R Z6358 u89 89),Z2343,Z2343⟩,⟨Z3326,Z7086,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3572,(R Z7264 u74 74),Z161⟩,⟨(R u116 Z1028 116),Z4678,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1901,Z5503,Z1901,Z1901⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6652,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z341,Z3813,Z7498,Z341⟩,⟨(R (R Z1276 u17 17) u57 57),Z4878,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z5903,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,Z6811,Z2978,Z2978⟩⟩,⟨⟨(R u75 Z562 75),Z4070,(R (R Z7707 u89 89) u118 118),(R u75 Z562 75)⟩,⟨(R u21 Z1480 21),Z5104,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2253 48),(R Z6174 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3153,Z6956,Z3153,Z3153⟩⟩,⟨⟨(R u75 Z761 75),Z4342,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1636 32),Z5258,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),Z6392,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,(R Z7120 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3647,Z7402,(R u65 Z227 65)⟩,⟨(R u21 Z1102 21),Z4740,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u98 Z1955 98),Z5624,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u50 Z2745 50),Z6724,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z366,Z3859,Z7539,Z366⟩,⟨Z1351,Z4922,Z1351,Z1351⟩,⟨(R Z2131 u97 97),Z6002,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6854,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z628,Z4138,Z7774,Z628⟩,⟨(R u32 Z1520 32),Z5144,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2292,(R Z6224 u74 74),Z2292,Z2292⟩,⟨(R Z3205 u118 118),Z7001,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4426,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5298,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),Z6440,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3446,(R Z7153 u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3680,(R Z7436 u89 89),(R Z272 u5 5)⟩,⟨(R u21 Z1159 21),Z4771,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2007,Z5738,Z2007,Z2007⟩,⟨(R u119 Z2827 119),(R Z6749 u74 74),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z404,Z3878,(R Z7580 u89 89),Z404⟩,⟨(R u75 Z1396 75),Z4979,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u98 Z2170 98),Z6052,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3056,Z6887,Z3056,Z3056⟩⟩,⟨⟨Z660,Z4202,(R Z7811 u118 118),Z660⟩,⟨(R u96 Z1559 96),Z5194,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2319,Z6320,Z2319,Z2319⟩,⟨Z3264,(R Z7046 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4510,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5417,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R Z6530 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3498,(R Z7199 u74 74),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R Z7206 u74 74),(R u65 Z25 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4530,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1814 u97 97) u115 115),Z5433,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u48 Z2461 48),Z6574,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z282,Z3699,(R Z7443 u89 89),Z282⟩,⟨(R u119 Z1192 119),Z4778,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2015 119),Z5745,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6756 u74 74),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z470,Z3883,(R Z7587 u89 89),Z470⟩,⟨(R Z1408 u89 89),Z5001,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2191,Z6073,Z2191,Z2191⟩,⟨(R u116 Z3080 116),(R Z6896 u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z669,Z4222,(R Z7826 u118 118),Z669⟩,⟨(R u32 Z1573 32),Z5203,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2332,Z6338,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7068,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3534,(R (R Z7240 u74 74) u89 89),(R u75 (R u65 Z125 65) 75)⟩,⟨Z997,Z4626,Z997,Z997⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5469,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u112 Z2480 112),Z6624,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3756,(R Z7480 u118 118),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z4811,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z5856,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),(R Z6795 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 Z545 75),Z4022,(R Z7626 u118 118),(R u75 Z545 75)⟩,⟨(R u96 Z1450 96),Z5069,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2231 75),Z6134,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3132,(R Z6935 u89 89),Z3132,Z3132⟩⟩,⟨⟨(R Z720 u74 74),Z4298,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1605 96),Z5233,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z6367,Z2348,Z2348⟩,⟨Z3335,Z7093,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z184,Z3596,(R (R Z7273 u74 74) u118 118),Z184⟩,⟨(R u116 Z1035 116),Z4702,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1919 u97 97),Z5540,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u116 Z2672 116),Z6702,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z348,Z3828,(R Z7515 u89 89),Z348⟩,⟨Z1309,Z4904,Z1309,Z1309⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨Z2991,(R Z6830 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z580,Z4094,(R Z7715 u89 89),Z580⟩,⟨(R u21 Z1486 21),Z5117,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2261 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,Z6964,Z3158,Z3158⟩⟩,⟨⟨(R u75 Z767 75),Z4362,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1642 32),Z5263,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),(R Z6406 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,(R Z7127 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z247,Z3658,Z7409,Z247⟩,⟨Z1133,Z4755,Z1133,Z1133⟩,⟨(R Z1974 u118 118),Z5692,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u50 Z2751 50),(R Z6731 u74 74),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z379,Z3864,(R Z7547 u118 118),Z379⟩,⟨(R (R Z1358 u74 74) u89 89),Z4929,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2140,Z6026,Z2140,Z2140⟩,⟨Z3031,Z6862,Z3031,Z3031⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4158,(R Z7788 u118 118),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5158,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,Z6298,Z2305,Z2305⟩,⟨(R Z3233 u55 55),(R Z7017 u118 118),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z883,Z4446,Z883,Z883⟩,⟨(R u96 Z1658 96),Z5307,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),(R Z6500 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3455,(R Z7166 u118 118),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3514,(R Z7212 u74 74),(R u65 Z31 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4546,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1827,Z5437,Z1827,Z1827⟩,⟨(R u48 Z2466 48),(R Z6584 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z289,Z3706,Z7458,Z289⟩,⟨Z1201,Z4782,Z1201,Z1201⟩,⟨(R u119 Z2019 119),Z5785,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2840,(R Z6762 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z476,Z3974,Z7602,Z476⟩,⟨(R u32 Z1419 32),Z5053,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2206,Z6090,Z2206,Z2206⟩,⟨(R u116 Z3093 116),(R Z6903 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z677,Z4246,Z677,Z677⟩,⟨(R u32 Z1577 32),Z5212,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2336,Z6346,Z2336,Z2336⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3555,(R (R Z7246 u74 74) u89 89),(R u75 (R u65 Z129 65) 75)⟩,⟨(R Z1015 u52 52),Z4642,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1864 116),Z5483,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2484 112),(R Z6636 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z330,Z3761,Z7487,Z330⟩,⟨(R u96 Z1241 96),Z4848,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z5865,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z6801 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z551 75),Z4038,(R Z7697 u89 89),(R u75 Z551 75)⟩,⟨(R u96 Z1457 96),Z5077,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2235 75),(R Z6149 u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3137,Z6945,Z3137,Z3137⟩⟩,⟨⟨Z738,Z4314,Z738,Z738⟩,⟨(R u32 Z1627 32),Z5240,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),Z6373,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3351,Z7099,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3616,(R (R Z7284 u74 74) u118 118),(R Z188 u66 66)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4722,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1924,Z5572,Z1924,Z1924⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6714 u74 74),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z352,Z3832,(R Z7521 u89 89),Z352⟩,⟨Z1315,Z4910,Z1315,Z1315⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5964 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2997 u114 114),(R Z6836 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u75 Z599 75),Z4110,(R (R Z7726 u89 89) u118 118),(R u75 Z599 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5127,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R Z6200 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3181,(R Z6983 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z774,Z4390,Z774,Z774⟩,⟨(R u96 Z1646 96),Z5267,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z6418,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3432,Z7143,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z263,Z3665,Z7415,Z263⟩,⟨(R (R Z1144 u85 85) u118 118),Z4761,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1988,Z5707,Z1988,Z1988⟩,⟨(R Z2758 u53 53),(R Z6737 u89 89),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z389,Z3870,(R Z7558 u118 118),Z389⟩,⟨Z1369,Z4934,Z1369,Z1369⟩,⟨(R Z2158 u34 34),(R Z6036 u74 74),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3046 u115 115),Z6868,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z650,Z4174,Z7796,Z650⟩,⟨(R u96 Z1546 96),Z5176,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,(R Z6308 u89 89),Z2310,Z2310⟩,⟨(R u119 Z3248 119),(R Z7029 u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u50 Z899 50),Z4462,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5312,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2431 112),(R Z6508 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,(R Z7188 u74 74),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3521,(R Z7218 u74 74),(R u1 Z38 1)⟩,⟨(R Z985 u115 115),Z4570,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R u98 Z1846 98),Z5442,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2472 112),Z6598,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3716,(R Z7463 u118 118),(R Z296 u66 66)⟩,⟨(R u32 Z1210 32),Z4803,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2023 119),Z5813,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2866 u52 52),Z6784,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z481 u9 9),Z3990,Z7609,(R Z481 u9 9)⟩,⟨(R u32 Z1426 32),Z5059,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2219 75),Z6110,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3105,(R Z6909 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z692,Z4266,Z692,Z692⟩,⟨(R u32 Z1581 32),Z5217,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,Z6350,Z2340,Z2340⟩,⟨Z3323,Z7081,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z158,Z3561,(R (R Z7260 u74 74) u118 118),Z158⟩,⟨(R u116 Z1022 116),Z4666,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5490,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2517 113),Z6646,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3778,Z7493,Z335⟩,⟨(R u96 Z1247 96),Z4858,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z5872,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R Z6807 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R u75 Z559 75),Z4058,(R Z7703 u89 89),(R u75 Z559 75)⟩,⟨(R u21 Z1471 21),Z5093,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2247 48),Z6162,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3150,Z6951,Z3150,Z3150⟩⟩,⟨⟨(R Z747 u11 11),Z4330,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1631 32),Z5253,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2362 48),(R Z6381 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,Z7105,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3620,(R Z7291 u74 74),(R Z193 u66 66)⟩,⟨(R u21 Z1098 21),Z4734,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1950 u34 34),Z5597,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6720 u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z357,Z3856,Z7536,Z357⟩,⟨Z1329,Z4915,Z1329,Z1329⟩,⟨Z2116,(R Z5986 u89 89),Z2116,Z2116⟩,⟨Z3006,Z6849,Z3006,Z3006⟩⟩,⟨⟨Z618,Z4126,Z7769,Z618⟩,⟨(R (R Z1517 u85 85) u89 89),Z5140,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),(R Z6207 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3191,(R Z6989 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4414,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5289,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),(R Z6429 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,Z7149,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3672,Z7421,(R Z268 u5 5)⟩,⟨Z1148,Z4768,Z1148,Z1148⟩,⟨(R Z2002 u55 55),Z5724,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2821 119),Z6745,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z398,Z3875,Z7565,Z398⟩,⟨(R Z1385 u11 11),Z4957,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2165,Z6046,Z2165,Z2165⟩,⟨(R Z3051 u115 115),Z6883,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z654,Z4190,Z7802,Z654⟩,⟨(R u96 Z1556 96),Z5186,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,Z6317,Z2314,Z2314⟩,⟨(R u119 Z3255 119),(R Z7040 u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z904 u17 17),Z4482,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1770,Z5362,Z1770,Z1770⟩,⟨(R u112 Z2435 112),(R Z6524 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,(R Z7194 u74 74),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3527,(R Z7224 u74 74),(R u65 Z115 65)⟩,⟨Z990,Z4586,Z990,Z990⟩,⟨(R u116 Z1852 116),Z5459,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2476 112),Z6604,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z308,Z3733,(R Z7469 u118 118),Z308⟩,⟨(R u32 Z1218 32),Z4807,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z5837,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2924 113),Z6790,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z541 75),Z4006,Z7616,(R u75 Z541 75)⟩,⟨(R u96 Z1440 96),Z5065,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,Z6116,Z2227,Z2227⟩,⟨Z3121,(R Z6915 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z705,Z4282,Z705,Z705⟩,⟨(R u96 Z1601 96),Z5224,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,(R Z6359 u89 89),Z2344,Z2344⟩,⟨Z3327,Z7087,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3579,(R Z7265 u74 74),(R Z164 u3 3)⟩,⟨Z1029,Z4682,Z1029,Z1029⟩,⟨Z1905,Z5505,Z1905,Z1905⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6680 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z342,Z3816,Z7499,Z342⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4881,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),(R Z5934 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2979,(R Z6813 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u75 Z563 75),Z4074,(R Z7709 u89 89),(R u75 Z563 75)⟩,⟨(R u21 Z1481 21),Z5107,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2254 48),(R Z6175 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3154,Z6957,Z3154,Z3154⟩⟩,⟨⟨(R u75 Z762 75),Z4346,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1637 32),Z5259,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2376 112),Z6395,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,(R Z7121 u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3649,Z7403,(R u65 Z231 65)⟩,⟨(R u21 Z1104 21),Z4743,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u98 Z1957 98),Z5649,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u50 Z2746 50),(R Z6726 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z374,Z3860,(R Z7541 u118 118),Z374⟩,⟨(R (R Z1354 u74 74) u89 89),Z4923,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2133 u97 97),(R Z6012 u118 118),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6855,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z634,Z4142,Z7775,Z634⟩,⟨(R u32 Z1522 32),Z5145,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6226 u74 74),Z2295,Z2295⟩,⟨Z3207,Z7002,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4430,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5303,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),Z6444,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,Z7155,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z275,Z3682,(R Z7437 u89 89),Z275⟩,⟨(R u21 Z1160 21),Z4773,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u119 Z2009 119),Z5741,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2828 119),(R Z6750 u74 74),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z405,Z3879,(R Z7581 u89 89),Z405⟩,⟨(R u75 Z1403 75),Z4980,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u98 Z2176 98),(R Z6058 u89 89),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3073 u52 52),Z6888,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z665,Z4206,Z7815,Z665⟩,⟨(R u96 Z1560 96),Z5197,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2326,Z6322,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7048 u74 74) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4514,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5418,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R Z6532 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3500,(R Z7200 u74 74),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3509,(R Z7207 u74 74),(R u65 Z26 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4534,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1815 u97 97) u115 115),Z5434,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u48 Z2462 48),Z6576,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z283,Z3701,Z7453,Z283⟩,⟨(R u119 Z1193 119),Z4779,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2016,Z5746,Z2016,Z2016⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6757 u74 74),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z471,Z3884,Z7597,Z471⟩,⟨Z1413,Z5007,Z1413,Z1413⟩,⟨Z2197,Z6074,Z2197,Z2197⟩,⟨Z3081,Z6899,Z3081,Z3081⟩⟩,⟨⟨Z670,Z4230,Z7832,Z670⟩,⟨(R u32 Z1574 32),Z5208,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,Z6342,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7069,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R (R Z7241 u74 74) u89 89),(R u65 Z126 65)⟩,⟨Z1010,Z4630,Z1010,Z1010⟩,⟨(R u98 Z1859 98),Z5470,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u112 Z2481 112),Z6628,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3758,(R Z7481 u118 118),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z4812,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z5859,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,Z6797,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z546 75),Z4026,Z7630,(R u75 Z546 75)⟩,⟨(R u96 Z1451 96),Z5070,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,Z6137,Z2232,Z2232⟩,⟨Z3133,Z6937,Z3133,Z3133⟩⟩,⟨⟨Z721,Z4302,Z721,Z721⟩,⟨(R u96 Z1606 96),Z5236,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),Z6368,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,Z7094,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z185,Z3613,(R Z7275 u74 74),Z185⟩,⟨Z1036,Z4706,Z1036,Z1036⟩,⟨(R Z1920 u97 97),Z5541,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u116 Z2673 116),Z6708,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z349,Z3829,(R (R Z7517 u89 89) u118 118),Z349⟩,⟨Z1310,Z4906,Z1310,Z1310⟩,⟨Z2084,Z5958,Z2084,Z2084⟩,⟨(R Z2993 u114 114),(R Z6831 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z588 u11 11),Z4098,(R Z7717 u89 89),(R Z588 u11 11)⟩,⟨Z1489,Z5120,Z1489,Z1489⟩,⟨(R u112 Z2269 112),(R Z6197 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3163,(R Z6966 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R u75 Z768 75),Z4366,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1643 96),Z5264,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),(R Z6408 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3412,Z7137,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z258,Z3660,Z7410,Z258⟩,⟨Z1138,Z4757,Z1138,Z1138⟩,⟨Z1977,Z5697,Z1977,Z1977⟩,⟨(R u50 Z2752 50),Z6733,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z380,Z3866,Z7549,Z380⟩,⟨(R Z1359 u74 74),Z4930,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2143,Z6029,Z2143,Z2143⟩,⟨Z3032,(R Z6864 u118 118),Z3032,Z3032⟩⟩,⟨⟨Z646,Z4162,(R Z7789 u118 118),Z646⟩,⟨(R u32 Z1533 32),Z5163,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2306,Z6300,Z2306,Z2306⟩,⟨Z3234,Z7019,Z3234,Z3234⟩⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨(R u98 Z1749 98),Z5308,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2428 112),(R Z6501 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3456,Z7170,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3515,(R Z7213 u74 74),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z967,Z4550,Z967,Z967⟩,⟨(R Z1843 u52 52),Z5438,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2467 48),Z6590,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z293,Z3708,Z7459,Z293⟩,⟨(R u32 Z1203 32),Z4799,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2020 119),Z5788,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z6763 u74 74),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z477,Z3978,Z7604,Z477⟩,⟨(R u32 Z1420 32),Z5056,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2212 u11 11),Z6100,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3094,(R Z6904 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z678,Z4250,Z678,Z678⟩,⟨(R u32 Z1578 32),Z5213,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2337,Z6347,Z2337,Z2337⟩,⟨Z3319,Z7075,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3557,(R (R Z7247 u74 74) u89 89),(R u65 Z130 65)⟩,⟨Z1016,Z4646,Z1016,Z1016⟩,⟨Z1871,Z5484,Z1871,Z1871⟩,⟨(R u112 Z2485 112),Z6641,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z332,Z3762,Z7488,Z332⟩,⟨(R u96 Z1242 96),Z4850,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z5868,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z6803,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z554 75),Z4042,(R Z7698 u89 89),(R u75 Z554 75)⟩,⟨(R u96 Z1458 96),Z5083,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,(R Z6150 u118 118),Z2236,Z2236⟩,⟨Z3139,Z6946,Z3139,Z3139⟩⟩,⟨⟨Z739,Z4318,Z739,Z739⟩,⟨(R u32 Z1628 32),Z5241,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),Z6374,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3372,Z7100,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3617,(R (R Z7285 u74 74) u118 118),(R Z189 u66 66)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4726,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1934,Z5583,Z1934,Z1934⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6716,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z353,Z3852,Z7531,Z353⟩,⟨Z1316,Z4911,Z1316,Z1316⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5970,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2998 u114 114),(R Z6837 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u75 Z600 75),Z4114,(R Z7730 u89 89),(R u75 Z600 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5137,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R Z6201 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3182,(R Z6984 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z777,Z4398,Z777,Z777⟩,⟨(R u96 Z1647 96),Z5272,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2399,Z6420,Z2399,Z2399⟩,⟨Z3433,Z7144,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z264,Z3666,Z7416,Z264⟩,⟨(R (R Z1145 u85 85) u118 118),Z4763,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1990,Z5712,Z1990,Z1990⟩,⟨(R u119 Z2815 119),Z6739,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z391,Z3871,(R Z7559 u118 118),Z391⟩,⟨Z1371,Z4935,Z1371,Z1371⟩,⟨Z2159,Z6042,Z2159,Z2159⟩,⟨(R Z3047 u115 115),(R Z6875 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z651,Z4178,(R Z7798 u118 118),Z651⟩,⟨(R u96 Z1547 96),Z5183,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,Z6314,Z2311,Z2311⟩,⟨(R u119 Z3251 119),(R Z7030 u118 118),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u50 Z901 50),Z4466,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5314,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2432 112),(R (R Z6514 u89 89) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3463,(R Z7189 u74 74),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3522,(R Z7219 u74 74),(R u1 Z40 1)⟩,⟨(R Z986 u115 115),Z4574,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5453,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u112 Z2473 112),Z6600,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3719,Z7465,(R Z298 u66 66)⟩,⟨(R u32 Z1212 32),Z4804,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,Z5815,Z2025,Z2025⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6785,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R Z483 u9 9),Z3994,Z7611,(R Z483 u9 9)⟩,⟨(R u32 Z1430 32),Z5060,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2224 75),Z6111,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3108,(R Z6910 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z694,Z4270,Z694,Z694⟩,⟨(R u32 Z1582 32),Z5218,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,Z6352,Z2341,Z2341⟩,⟨Z3324,Z7082,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z159,Z3564,(R Z7262 u74 74),Z159⟩,⟨(R u116 Z1024 116),Z4670,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5499,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2519 113),Z6648,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z336,Z3782,Z7494,Z336⟩,⟨Z1255,Z4871,Z1255,Z1255⟩,⟨(R u112 Z2067 112),Z5883,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u50 Z2966 50),Z6809,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u75 Z560 75),Z4062,(R Z7704 u89 89),(R u75 Z560 75)⟩,⟨(R u21 Z1477 21),Z5097,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2248 48),Z6166,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3151,Z6952,Z3151,Z3151⟩⟩,⟨⟨Z748,Z4334,Z748,Z748⟩,⟨(R u32 Z1633 32),Z5254,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R Z6384 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,Z7106,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3644,Z7398,(R u65 Z221 65)⟩,⟨(R u21 Z1099 21),Z4736,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u98 Z1951 98),Z5601,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6722,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z359,Z3857,Z7537,Z359⟩,⟨Z1333,Z4916,Z1333,Z1333⟩,⟨Z2121,Z5994,Z2121,Z2121⟩,⟨Z3009,(R Z6851 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z621,Z4130,(R Z7771 u118 118),Z621⟩,⟨(R (R Z1518 u85 85) u89 89),Z5141,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z6214 u74 74) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3194,(R Z6990 u89 89),Z3194,Z3194⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4418,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5290,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),(R Z6432 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,Z7150,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3675,Z7422,(R Z269 u5 5)⟩,⟨(R u21 Z1149 21),Z4769,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2004,Z5727,Z2004,Z2004⟩,⟨(R u119 Z2822 119),Z6746,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z401,Z3876,Z7566,Z401⟩,⟨(R u75 Z1394 75),Z4959,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u98 Z2167 98),Z6048,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3052,(R Z6884 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z658,Z4194,(R Z7809 u118 118),Z658⟩,⟨(R u96 Z1557 96),Z5189,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,Z6318,Z2315,Z2315⟩,⟨(R u119 Z3257 119),(R (R Z7042 u74 74) u89 89),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z920,Z4490,Z920,Z920⟩,⟨(R (R Z1786 u33 33) u51 51),Z5368,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R Z6528 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3488,(R Z7195 u74 74),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3528,(R Z7225 u74 74),(R u75 (R u65 Z116 65) 75)⟩,⟨Z991,Z4606,Z991,Z991⟩,⟨(R u116 Z1854 116),Z5460,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2477 112),(R Z6612 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z309,Z3735,Z7471,Z309⟩,⟨(R u32 Z1219 32),Z4808,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z5849,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2927 113),Z6791,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z542 75),Z4010,Z7617,(R u75 Z542 75)⟩,⟨(R u96 Z1444 96),Z5066,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2228 75),Z6118,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6916 u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z706,Z4286,Z706,Z706⟩,⟨(R u96 Z1602 96),Z5226,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,(R Z6360 u89 89),Z2345,Z2345⟩,⟨Z3328,Z7088,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z172,Z3589,(R (R Z7267 u74 74) u118 118),Z172⟩,⟨(R u116 Z1030 116),Z4686,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1911,Z5508,Z1911,Z1911⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6684 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z344,Z3817,Z7500,Z344⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4889,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z5951,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,Z6815,Z2984,Z2984⟩⟩,⟨⟨(R u75 Z564 75),Z4078,(R Z7710 u89 89),(R u75 Z564 75)⟩,⟨(R u21 Z1483 21),Z5110,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2255 48),(R Z6178 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3155,Z6958,Z3155,Z3155⟩⟩,⟨⟨(R u75 Z763 75),Z4350,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1638 32),Z5260,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2377 112),Z6396,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,(R (R Z7123 u89 89) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3651,Z7404,(R u65 Z233 65)⟩,⟨(R u21 Z1105 21),Z4751,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1959,Z5652,Z1959,Z1959⟩,⟨Z2748,Z6728,Z2748,Z2748⟩⟩,⟨⟨Z375,Z3861,Z7543,Z375⟩,⟨(R Z1355 u89 89),Z4924,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2134 u97 97),Z6018,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6858 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4146,(R Z7777 u118 118),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5146,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,Z6293,Z2300,Z2300⟩,⟨(R Z3208 u118 118),(R Z7004 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4434,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5304,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),Z6446,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3451,Z7157,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z276,Z3683,(R (R Z7439 u89 89) u118 118),Z276⟩,⟨(R Z1173 u55 55),Z4775,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2010,Z5742,Z2010,Z2010⟩,⟨(R u119 Z2829 119),(R Z6751 u74 74),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3880,(R (R Z7583 u89 89) u118 118),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1404,Z4984,Z1404,Z1404⟩,⟨(R u98 Z2179 98),Z6065,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3075,(R Z6890 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z666,Z4210,Z7817,Z666⟩,⟨(R u96 Z1561 96),Z5198,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,Z6324,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7050 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4518,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1798,Z5423,Z1798,Z1798⟩,⟨(R u48 Z2458 48),Z6569,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3501,(R Z7201 u74 74),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39984 ok39984)
